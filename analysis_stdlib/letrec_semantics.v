(* mathcomp analysis (c) 2025 Inria and AIST. License: CeCILL-C.              *)
From Stdlib Require Import String.
From mathcomp Require Import boot order ssralg ssrnum.
From mathcomp Require Import boolp classical_sets functions.
From mathcomp Require Import reals ereal measure measurable_realfun numfun
  lebesgue_integral kernel probability.
From mathcomp Require Import prob_lang lang_syntax_util lang_syntax.

(**md**************************************************************************)
(* # Semantics of recursive blocks: schedule independence                     *)
(*                                                                            *)
(* The semantics of a block `let rec x1 := e1 and ... and xn := en in e`      *)
(* (letrec_sem in lang_syntax.v) applies n rounds to bottom, the Dirac        *)
(* measure at the empty partial environment, then runs the continuation e on  *)
(* the partial environments where every variable is defined (call-by-value: a *)
(* genuine cycle gives the zero measure, exec_cyc). An equation x = e is      *)
(* ready when x is undefined and the free variables of e are defined; a       *)
(* conditional equation x = if c then e1 else e2 when c is defined and so are *)
(* the free variables of the branch that c selects (fv_defined); an if inside *)
(* an expression, a branch or the continuation is strict. Once a valuation    *)
(* val fixes the booleans, an equation waits for fixed variables, deps_val    *)
(* eqs val, the dependencies of the abstract theory below. On the partial     *)
(* environments consistent with val, the state after n rounds is concentrated *)
(* on the variables defined by the iteration of the abstract theory under val *)
(* (block_state_pattern) and equals chain L for any schedule L valid under    *)
(* val (block_state_sched; after the continuation, execP_letrec_sched and     *)
(* letrec_chain_agnostic). chain L runs the transitions run eqs i, for i in   *)
(* L, from bottom without readiness tests: it plays the role of the let/in    *)
(* chain along L. Such a schedule, which may depend on val, exists iff the    *)
(* iteration on patterns under val (defd_iter) defines every variable         *)
(* (letrec_solutionP). If every total valuation val has a schedule L val, the *)
(* block is the sum over these val of chain (L val) restricted to val, then   *)
(* the continuation (execP_letrec_sum); if L is a schedule under every        *)
(* valuation, the block is chain L then the continuation                      *)
(* (execP_letrec_uniform). run eqs i runs the branch selected by the guard,   *)
(* with the semantics of the whole body (branch_exec). Rounds beyond n change *)
(* nothing where val extends pointval (iter_round_block_state), so "stop when *)
(* a round defines nothing" and "n rounds" coincide.                          *)
(*                                                                            *)
(* ## The sweep round, abstractly                                             *)
(* A pattern defd is the list of the positions of the defined variables, and  *)
(* E is a preorder on the states. Valid schedules of the same equations give  *)
(* E-related states (sched_agnostic). From the empty pattern, the sweep       *)
(* iteration is stationary after n rounds (iter_round_stat), and it defines   *)
(* every equation iff a valid schedule of all the equations exists            *)
(* (iter_round_fullP); its state is then E-related to the one of this         *)
(* schedule (iter_round_sched). More generally, the sweeps filtered by a      *)
(* selection sel that fires whenever an equation is ready get stuck after n   *)
(* rounds (fpat_stuck), on the same pattern up to permutation (fpat_perm),    *)
(* which contains every valid sequence of equations (valid_sub_stuck).        *)
(* ```                                                                        *)
(* ready_abs deps defd i == the dependencies deps i are all in defd           *)
(*    sready deps defd i == i is not in defd and ready_abs deps defd i        *)
(*           sched F k L == the state obtained from k by applying F along L   *)
(*     valid deps defd L == each equation of L has its dependencies in defd   *)
(*                          or before it in L                                 *)
(*  fire deps sel defd i == sel defd i and sready deps defd i                 *)
(* fround F deps n sel st == the sweep round filtered by sel on a (pattern,   *)
(*                          state) pair: the equations 0, ..., n-1, in order, *)
(*                          that fire when reached are added to the pattern   *)
(*                          and applied by F to the state                     *)
(* fnewly deps sel defd L == the equations that fire in a sweep of L from     *)
(*                          defd                                              *)
(* fround_pat deps n sel defd == the same sweep on patterns:                  *)
(*                          defd ++ fnewly deps sel defd (iota 0 n)           *)
(* round_abs F deps n st == fround with the selection of every equation:      *)
(*                          the sweep round where the equations that are      *)
(*                          undefined and ready when reached are defined      *)
(* round_pat deps n defd == fround_pat with the selection of every equation   *)
(* ```                                                                        *)
(*                                                                            *)
(* ## Partial environments and valuations                                     *)
(* The semantics of an expression only depends on its free variables          *)
(* (exec_agree), and the branch of an equation body selected by its guard has *)
(* the semantics of the body (execP_body_branch).                             *)
(* ```                                                                        *)
(*       valuation == type of partial valuations of the boolean variables,    *)
(*                    string -> option bool                                   *)
(*  setval c b val == the valuation val updated at c with b                   *)
(*   rec_deps r fv == the positions in r of the variables of fv that are in r *)
(* flags r defd rho == the defined variables of rho : mctx (lifted r) are at  *)
(*                     the positions defd: for j < size r,                    *)
(*                     dflag r j rho = (j \in defd)                           *)
(*    agree fv s s' == the environments s and s' have the same value at       *)
(*                     each variable of fv                                    *)
(*       pointval p == the valuation of the boolean variables at p: Some of   *)
(*                     the value of a defined boolean variable, None          *)
(*                     otherwise                                              *)
(* deps_val eqs val i == the positions of r that the equation i waits for     *)
(*                     under val: its guard c, and the free variables of the  *)
(*                     branch that val c selects (of both if val c = None)    *)
(*        bools r g == the names of the boolean variables of r ++ g           *)
(* consistent val p == pointval p equals val on bools r g                     *)
(*    valuations cs == the 3^|cs| valuations of the names cs, None elsewhere  *)
(*    totval cs val == the valuation val is defined on the names cs           *)
(* ```                                                                        *)
(*                                                                            *)
(* ## Schedules and the block state                                           *)
(* For a block over r in the context g, es are the bodies and e is the        *)
(* continuation.                                                              *)
(* ```                                                                        *)
(*        observe val == the transition returning p.1 if p is consistent with *)
(*                       val, the zero measure otherwise                      *)
(*         chain es L == the state from bottom after the transitions run of   *)
(*                       the equations of L, in order, without readiness      *)
(*                       tests; it plays the role of the let/in chain along L *)
(*  schedule es val L == L is a permutation of the equations, each coming     *)
(*                       after those it waits for under val                   *)
(* defd_iter es val m == the pattern after m rounds of round_pat under val    *)
(*     block_state es == the state of the block: size r rounds from bottom    *)
(*             cont e == the kernel mapping p to execP e (env p)              *)
(* ```                                                                        *)
(*                                                                            *)
(* ## The classical iterations                                                *)
(* Two classical iterations fail to give this semantics. The Kleene iteration *)
(* from the zero kernel stays at zero (kleene_zero). A Jacobi round           *)
(* evaluates, in the partial environment at the start of the round, every     *)
(* equation whose read variables are defined, even if its variable is         *)
(* defined, and writes the results in a copy of this partial environment; it  *)
(* decorrelates the variables of letrec_xy (jacobi_xy_wrong).                 *)
(* ```                                                                        *)
(*   jwrite es i == the kernel on (w, p) running equation i at p and          *)
(*                  writing its result at position i of w if the variables    *)
(*                  it reads are defined at p (fv_defined; unlike ready, x_i  *)
(*                  may be defined), returning w otherwise                    *)
(*       jrun es == the transition of a Jacobi sweep: at p, the writes of the *)
(*                  equations 0, ..., size r - 1 in a copy of p.1, all        *)
(*                  reading p                                                 *)
(*   jround es k == jrun es after the state k                                 *)
(* jacobi es e m == the Jacobi semantics of the block: m rounds from          *)
(*                  bottom, then the continuation where every equation is     *)
(*                  defined                                                   *)
(* ```                                                                        *)
(*                                                                            *)
(* ## Examples                                                                *)
(* ```                                                                        *)
(*  letrec_xy == the block x := return y and y := Sample Bernoulli (1/2),     *)
(*               returning (x, y)                                             *)
(*     let_yx == the let/in version of letrec_xy (exec_letrec_xy)             *)
(*      xy_es == the bodies of letrec_xy                                      *)
(*       xy_e == the continuation of letrec_xy                                *)
(*     cyc_es == the bodies of the cycle x := return y and y := return x      *)
(*   cyc_read == the cycle cyc_es, returning x                                *)
(* cyc_unread == the cycle cyc_es, returning the constant 1                   *)
(*   letrec_c == a block where a sampled boolean c drives the schedule        *)
(* ```                                                                        *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.

Local Open Scope classical_set_scope.

(* the sweep round, abstractly *)
Section flat_cpo_theory.
(* K: states, F k i: k updated by equation i, E: preorder on states,
   deps i: dependencies of equation i, n: number of equations,
   P defd k: k has the defined variables at the positions defd *)
Variables (K : Type) (E : K -> K -> Prop) (F : K -> nat -> K).
Variables (deps : nat -> seq nat) (n : nat) (P : seq nat -> K -> Prop).

Definition ready_abs (defd : seq nat) i := all (mem defd) (deps i).

Definition sready (defd : seq nat) i := (i \notin defd) && ready_abs defd i.

Definition sched k L := foldl F k L.

Fixpoint valid (defd L : seq nat) :=
  if L is i :: L' then ready_abs defd i && valid (i :: defd) L' else true.

Definition fire (sel : seq nat -> nat -> bool) defd i :=
  sel defd i && sready defd i.

Definition fround sel (st : seq nat * K) : seq nat * K :=
  foldl (fun st i => if fire sel st.1 i then (rcons st.1 i, F st.2 i) else st)
    st (iota 0 n).

Fixpoint fnewly sel (defd L : seq nat) :=
  if L is i :: L' then
    if fire sel defd i then i :: fnewly sel (rcons defd i) L'
    else fnewly sel defd L'
  else [::].

Definition fround_pat sel (defd : seq nat) :=
  defd ++ fnewly sel defd (iota 0 n).

Definition round_abs := fround (fun _ _ => true).

Definition round_pat := fround_pat (fun _ _ => true).

(* premises of the abstract theorems, discharged in block_state_sched *)
Hypothesis E_refl : forall k, E k k.
Hypothesis E_trans : forall k2 k1 k3, E k1 k2 -> E k2 k3 -> E k1 k3.
Hypothesis P_eq : forall defd defd' k, defd =i defd' -> P defd k -> P defd' k.
Hypothesis P_F : forall defd k i, P defd k -> P (i :: defd) (F k i).
Hypothesis F_E : forall defd k k' i, P defd k -> P defd k' -> i \notin defd ->
  E k k' -> E (F k i) (F k' i).
(* independent equations commute *)
Hypothesis comm : forall defd k i j, P defd k -> i \notin defd ->
  j \notin defd -> ready_abs defd i -> ready_abs defd j -> i != j ->
  E (F (F k i) j) (F (F k j) i).

Local Lemma ready_abs_cons j defd i :
  ready_abs defd i -> ready_abs (j :: defd) i.
Proof. by apply: sub_all => x /=; rewrite inE => ->; rewrite orbT. Qed.

Local Lemma eq_valid defd defd' L :
  defd =i defd' -> valid defd L = valid defd' L.
Proof.
elim: L => //= i L ih in defd defd' * => e.
by rewrite /ready_abs (eq_all e) (ih _ (i :: defd')) // => x; rewrite !inE e.
Qed.

Local Lemma valid_cat defd L1 L2 :
  valid defd (L1 ++ L2) = valid defd L1 && valid (catrev L1 defd) L2.
Proof. by elim: L1 => //= i L1 ih in defd *; rewrite ih andbA. Qed.

Local Lemma P_sched defd k L : P defd k -> P (catrev L defd) (sched k L).
Proof.
by elim: L defd k => //= i L ih defd k Pk; exact: (ih _ _ (P_F i Pk)).
Qed.

Local Lemma E_sched defd k k' L : P defd k -> P defd k' -> uniq L ->
  (forall i, i \in L -> i \notin defd) -> E k k' -> E (sched k L) (sched k' L).
Proof.
elim: L defd k k' => //= i L ih defd k k' Pk Pk' /andP[iL uL] LD kk'.
apply: (ih (i :: defd)); [exact: P_F|exact: P_F|exact: uL| |].
  move=> j jL; rewrite inE negb_or LD ?inE ?jL ?orbT// andbT.
  by apply: contraNneq iL => <-.
by apply: (F_E Pk Pk') => //; exact: LD _ (mem_head _ _).
Qed.

(* a ready equation of a valid schedule can be moved to the front *)
Local Lemma sched_front defd k L j : P defd k -> uniq L -> valid defd L ->
  (forall i, i \in L -> i \notin defd) -> j \in L -> ready_abs defd j ->
  E (sched k L) (sched (F k j) (rem j L)) /\ valid defd (j :: rem j L).
Proof.
elim: L => // i L ih in k defd * => Pk /= /andP[iL uL] /andP[di vL] LD.
rewrite inE; have [<- _ _|ij /= jL dj] := eqVneq i j.
  by split; [exact: E_refl | rewrite di].
have LD' i' : i' \in L -> i' \notin i :: defd.
  move=> i'L; rewrite inE negb_or LD ?inE ?i'L ?orbT // andbT.
  by apply: contraNneq iL => <-.
have [sL /andP[_ vjL]] :=
  ih (F k i) _ (P_F i Pk) uL vL LD' jL (ready_abs_cons i dj).
split; last first.
  rewrite dj ready_abs_cons //=.
  by rewrite (eq_valid (defd' := j :: i :: defd)) // => x; rewrite !inE orbCA.
apply: (E_trans sL); apply: (E_sched (defd := j :: i :: defd)).
- exact/P_F/P_F.
- by apply: (P_eq _ (P_F i (P_F j Pk))) => x; rewrite !inE orbCA.
- exact: rem_uniq.
- move=> x; rewrite (mem_rem_uniq _ uL) !inE negb_or => /andP[-> /= xL].
  by rewrite LD' ?inE ?xL ?orbT.
- exact: (comm Pk (LD _ (mem_head _ _)) (LD _ (predU1r _ _ jL)) di dj ij).
Qed.

Theorem sched_agnostic defd L L' k : P defd k -> uniq L -> perm_eq L L' ->
  valid defd L -> valid defd L' -> (forall i, i \in L -> i \notin defd) ->
  E (sched k L) (sched k L').
Proof.
elim: L' => [|j L' ih] in defd L k * => [_ _ /perm_nilP -> //|].
move=> Pk uL pLL' vL /= /andP[dj vL'] LD.
have jL : j \in L by rewrite (perm_mem pLL') mem_head.
have [sL /andP[_ vjL]] := sched_front Pk uL vL LD jL dj.
apply: (E_trans sL); apply: (ih (j :: defd)) => //; first exact: P_F.
- exact: rem_uniq.
- by rewrite -(perm_cons j) (perm_trans _ pLL')// perm_sym perm_to_rem.
- by move=> i; rewrite (mem_rem_uniq _ uL) !inE negb_or => /andP[-> /LD].
Qed.

(* sweeps filtered by a selection sel *)
Section filtered.
Variable sel : seq nat -> nat -> bool.

(* the pattern after m rounds *)
Local Notation fpat m := (iter m (fround_pat sel) [::]).

Local Lemma froundE st : fround sel st =
  (st.1 ++ fnewly sel st.1 (iota 0 n), sched st.2 (fnewly sel st.1 (iota 0 n))).
Proof.
rewrite /fround; elim: (iota 0 n) st => [|i L ih] [defd k] /=.
  by rewrite cats0.
by case: ifP => _ /=; rewrite ih //= cat_rcons.
Qed.

Local Lemma fnewly_sub defd L : {subset fnewly sel defd L <= L}.
Proof.
elim: L defd => [|i L ih] defd //=; case: ifP => _ x.
  by rewrite !inE => /orP[-> //|/ih ->]; rewrite orbT.
by move/ih => xL; rewrite inE xL orbT.
Qed.

Local Lemma fnewly_notin defd L i : i \in fnewly sel defd L -> i \notin defd.
Proof.
elim: L defd => [|j L ih] defd //=.
case: ifPn => [/andP[_ /andP[jd _]]|_ /ih//].
rewrite inE => /orP[/eqP->//|/ih].
by rewrite mem_rcons inE negb_or => /andP[].
Qed.

Local Lemma fnewly_uniq defd L : uniq (fnewly sel defd L).
Proof.
elim: L defd => [|i L ih] defd //=; case: ifPn => // _ /=; rewrite ih andbT.
by apply/negP => /fnewly_notin; rewrite mem_rcons mem_head.
Qed.

Local Lemma fnewly_valid defd L : valid defd (fnewly sel defd L).
Proof.
elim: L defd => [|i L ih] defd //=; case: ifPn => // /andP[_ /andP[_ ri]] /=.
rewrite ri /= (eq_valid (defd' := rcons defd i)) // => x.
by rewrite mem_rcons.
Qed.

(* nothing fires in a sweep from a stuck pattern *)
Local Lemma fnewly_stuck defd L :
  ~~ has (sready defd) L -> fnewly sel defd L = [::].
Proof.
elim: L => //= i L ih; rewrite negb_or => /andP[ri /ih ->].
by rewrite /fire (negbTE ri) andbF.
Qed.

Local Lemma fnewly_nil defd L :
  fnewly sel defd L = [::] -> ~~ has (fire sel defd) L.
Proof. by elim: L => //= i L ih; case: ifP => // -> /ih. Qed.

Local Lemma fround_id st :
  fnewly sel st.1 (iota 0 n) = [::] -> fround sel st = st.
Proof. by rewrite froundE => ->; rewrite cats0; case: st. Qed.

Lemma fpat_uniq m : uniq (fpat m).
Proof.
elim: m => // m ih; rewrite iterS cat_uniq ih fnewly_uniq andbT /=.
by apply/hasPn => i /fnewly_notin.
Qed.

Lemma fpat_valid m : valid [::] (fpat m).
Proof.
elim: m => // m ih; rewrite iterS valid_cat ih /= -/(rev _).
by rewrite (eq_valid _ (mem_rev _)); exact: fnewly_valid.
Qed.

Lemma fpat_sub m : {subset fpat m <= iota 0 n}.
Proof.
by elim: m => // m ih i; rewrite iterS mem_cat => /orP[/ih|/fnewly_sub].
Qed.

Section init.
Variable k0 : K.

Lemma fround_pat_iter m : (iter m (fround sel) ([::], k0)).1 = fpat m.
Proof. by elim: m => // m ih; rewrite iterS froundE /= ih. Qed.

Lemma fround_sched m : (iter m (fround sel) ([::], k0)).2 = sched k0 (fpat m).
Proof.
elim: m => // m ih; rewrite iterS froundE /= ih fround_pat_iter.
by rewrite /sched /fround_pat foldl_cat.
Qed.

End init.

(* progress: the selection fires when some undefined equation is ready *)
Hypothesis sel_progress : forall defd, {subset defd <= iota 0 n} ->
  has (sready defd) (iota 0 n) -> has (fire sel defd) (iota 0 n).

(* each round from a pattern where an equation is ready defines one *)
Local Lemma fpat_progress m : has (sready (fpat m)) (iota 0 n) ->
  m < size (fpat m.+1).
Proof.
have nnil m' : has (sready (fpat m')) (iota 0 n) ->
    0 < size (fnewly sel (fpat m') (iota 0 n)).
  move=> /(sel_progress (@fpat_sub m')); apply: contraTT.
  by rewrite lt0n negbK size_eq0 => /eqP/fnewly_nil.
elim: m => [|m ih] h; rewrite iterS size_cat; first by rewrite nnil.
rewrite -addn1 leq_add ?nnil// ih//; apply: contraTT h => st.
by rewrite iterS /fround_pat fnewly_stuck ?cats0.
Qed.

(* after n sweeps, no undefined equation is ready *)
Lemma fpat_stuck : ~~ has (sready (fpat n)) (iota 0 n).
Proof.
apply/negP => /fpat_progress; rewrite ltnNge => /negP; apply.
by have := uniq_leq_size (fpat_uniq n.+1) (@fpat_sub n.+1); rewrite size_iota.
Qed.

End filtered.

(* a stuck pattern contains every valid sequence of equations *)
Lemma valid_sub_stuck (A L D : seq nat) :
  valid A L -> {subset L <= iota 0 n} -> {subset A <= D} ->
  ~~ has (sready D) (iota 0 n) -> {subset L <= D}.
Proof.
elim: L A => // i L ih A /= /andP[ri vL] Ln AD st.
have iD : i \in D.
  apply: contraNT st => iD; apply/hasP; exists i; first exact/Ln/mem_head.
  by rewrite /sready iD; apply/allP => x /(allP ri)/AD.
move=> x; rewrite inE => /orP[/eqP-> //|]; apply: (ih (i :: A)) => //.
  by move=> y yL; apply: Ln; rewrite inE yL orbT.
by move=> y; rewrite inE => /orP[/eqP->//|/AD].
Qed.

(* the n-th patterns of two selections with progress are the same set *)
Lemma fpat_perm (sel sel' : seq nat -> nat -> bool) :
  (forall defd, {subset defd <= iota 0 n} -> has (sready defd) (iota 0 n) ->
    has (fire sel defd) (iota 0 n)) ->
  (forall defd, {subset defd <= iota 0 n} -> has (sready defd) (iota 0 n) ->
    has (fire sel' defd) (iota 0 n)) ->
  perm_eq (iter n (fround_pat sel) [::]) (iter n (fround_pat sel') [::]).
Proof.
move=> p p'; apply: uniq_perm; [exact: fpat_uniq|exact: fpat_uniq|] => i.
apply/idP/idP; apply: (valid_sub_stuck (A := [::])) => //;
  by [exact: fpat_valid | exact: fpat_sub | exact: fpat_stuck].
Qed.

(* the unfiltered sweep: round_abs and round_pat *)
Local Notation defd_iter m := (iter m round_pat [::]).

Local Lemma defd_iter_stuck : ~~ has (sready (defd_iter n)) (iota 0 n).
Proof. exact: fpat_stuck. Qed.

(* a valid schedule of all the equations is defined after n rounds *)
Local Lemma defd_iter_perm L : valid [::] L -> perm_eq L (iota 0 n) ->
  perm_eq (defd_iter n) (iota 0 n).
Proof.
move=> vL pL; apply: uniq_perm (fpat_uniq _ n) (iota_uniq _ _) _ => i.
apply/idP/idP => [/fpat_sub//|]; rewrite -(perm_mem pL).
apply: (valid_sub_stuck vL _ _ defd_iter_stuck) => // j.
by rewrite (perm_mem pL).
Qed.

Lemma iter_round_fullP :
  reflect (exists2 L, valid [::] L & perm_eq L (iota 0 n))
    (perm_eq (defd_iter n) (iota 0 n)).
Proof.
apply: (iffP idP) => [full|[L vL pL]]; last exact: defd_iter_perm vL pL.
by exists (defd_iter n) => //; exact: fpat_valid.
Qed.

Variable k0 : K.

Lemma iter_round_stat m : n <= m ->
  iter m round_abs ([::], k0) = iter n round_abs ([::], k0).
Proof.
move=> nm; rewrite -(subnK nm) iterD iter_fix//; apply: fround_id.
by rewrite fround_pat_iter fnewly_stuck//; exact: defd_iter_stuck.
Qed.

Lemma iter_round_sched L : P [::] k0 -> valid [::] L -> perm_eq L (iota 0 n) ->
  E (iter n round_abs ([::], k0)).2 (sched k0 L).
Proof.
move=> Pk0 vL pL; rewrite fround_sched.
apply: (sched_agnostic Pk0 (fpat_uniq _ n) _ (fpat_valid _ n) vL) => //.
by apply: perm_trans (defd_iter_perm vL pL) _; rewrite perm_sym.
Qed.

End flat_cpo_theory.

(* valuations of the boolean variables and dependencies *)
Definition valuation := string -> option bool.

Definition setval (c : string) (b : option bool) (val : valuation)
    (c' : string) : option bool :=
  if c' == c then b else val c'.

Definition rec_deps (r : ctx) (fv : seq string) : seq nat :=
  [seq index v (dom r) | v <- fv & v \in dom r].

(* partial environments, agreement and valuations *)
Section environments.
Context {R : realType}.
Implicit Types (r g : ctx) (fv : seq string) (c : string).

Local Lemma dom_cat r g : dom (r ++ g) = dom r ++ dom g.
Proof. exact: map_cat. Qed.

Local Lemma size_dom r : size (dom r) = size r.
Proof. exact: size_map. Qed.

(* out-of-range positions have type Unit: any two values are equal *)
Local Lemma acc_typ_default (s : seq typ) i
    (rho rho' : projT2 (@measurable_of_seq R s)) :
  size s <= i -> acc_typ s i rho = acc_typ s i rho'.
Proof. by elim: s i rho rho' => [|a s ih] [|i] //= rho rho'; exact: ih. Qed.

(* dflag and updl on lifted environments *)
Local Lemma dflag_default r i (rho : @mctx R (lifted r)) :
  size r <= i -> dflag r i rho = false.
Proof. by elim: r i rho => [|a r ih] [|i] //= rho; exact: ih. Qed.

Local Lemma updl_default r i v (rho : @mctx R (lifted r)) :
  size r <= i -> updl r i v rho = rho.
Proof.
by elim: r i v rho => [|a r ih] [|i] //= v [a0 rho] ri; rewrite ih.
Qed.

Local Lemma dflag_updl r i j v (rho : @mctx R (lifted r)) :
  dflag r j (updl r i v rho) = ((j == i) && (i < size r)) || dflag r j rho.
Proof.
elim: r i j v rho => [|a r ih] [|i] [|j] //= v rho; rewrite ?andbF//.
by rewrite /dflag /= -!/(dflag _ _ _) ih ltnS.
Qed.

Local Lemma updl_updl r i j v w (rho : @mctx R (lifted r)) : i != j ->
  updl r i v (updl r j w rho) = updl r j w (updl r i v rho).
Proof.
by elim: r i j v w rho => [|a r ih] [|i] [|j] //= v w rho ij; rewrite ih.
Qed.

Definition flags r (defd : seq nat) (rho : @mctx R (lifted r)) :=
  forall j, j < size r -> dflag r j rho = (j \in defd).

Local Lemma eq_flags r defd defd' (rho : @mctx R (lifted r)) :
  defd =i defd' -> flags defd rho -> flags defd' rho.
Proof. by move=> e fl j jr; rewrite -e; exact: fl. Qed.

Local Lemma flags_dflagN r defd i (rho : @mctx R (lifted r)) :
  flags defd rho -> i \notin defd -> ~~ dflag r i rho.
Proof.
move=> fl iNd; have [ir|ri] := ltnP i (size r); last by rewrite dflag_default.
by rewrite (fl _ ir).
Qed.

Local Lemma flags_updl r defd i v (rho : @mctx R (lifted r)) :
  flags defd rho -> flags (i :: defd) (updl r i v rho).
Proof.
move=> fl j jr; rewrite dflag_updl fl// inE.
by have [<-|_] := eqVneq j i; rewrite ?eqxx ?jr.
Qed.

Local Lemma measurable_flags r defd : measurable [set rho | @flags r defd rho].
Proof.
apply: bigcap_measurableType => j _; rewrite -[X in measurable X]setTI.
exact: (measurable_dflag r j measurableT [set j \in defd]).
Qed.

(* reading the environment of the bodies *)
Local Lemma acc_env_l r g k (rho : @mctx R (lifted r)) (s s' : @mctx R g) :
  k < size r ->
  acc_typ (map snd (r ++ g)) k (env (rho, s)) =
  acc_typ (map snd (r ++ g)) k (env (rho, s')).
Proof. by rewrite /env; elim: r k rho => [|a r ih] [|k] //= rho; exact: ih. Qed.

Local Lemma acc_env_r r g k (rho rho' : @mctx R (lifted r)) (s : @mctx R g) :
  size r <= k ->
  acc_typ (map snd (r ++ g)) k (env (rho, s)) =
  acc_typ (map snd (r ++ g)) k (env (rho', s)).
Proof.
by rewrite /env; elim: r k rho rho' => [|a r ih] [|k] //= rho rho'; exact: ih.
Qed.

Local Lemma acc_env_g r g m (rho : @mctx R (lifted r)) (s s' : @mctx R g) :
  acc_typ (map snd g) m s = acc_typ (map snd g) m s' ->
  acc_typ (map snd (r ++ g)) (size r + m) (env (rho, s)) =
  acc_typ (map snd (r ++ g)) (size r + m) (env (rho, s')).
Proof.
by rewrite /env; elim: r rho => [|a r ih] /= rho ss'; [rewrite add0n|exact: ih].
Qed.

Local Lemma acc_env_updl r g i k v (rho : @mctx R (lifted r)) (s : @mctx R g) :
  k != i ->
  acc_typ (map snd (r ++ g)) k (env (updl r i v rho, s)) =
  acc_typ (map snd (r ++ g)) k (env (rho, s)).
Proof.
rewrite /env.
by elim: r i k v rho => [|a r ih] [|i] [|k] //= v rho ki; exact: ih.
Qed.

Definition agree g fv (s s' : @mctx R g) :=
  forall x, x \in fv ->
    acc_typ (map snd g) (index x (dom g)) s =
    acc_typ (map snd g) (index x (dom g)) s'.

Local Lemma sub_agree g fv1 fv2 (s s' : @mctx R g) :
  {subset fv1 <= fv2} -> agree fv2 s s' -> agree fv1 s s'.
Proof. by move=> sub ss' x /sub /ss'. Qed.

Local Lemma agree_catl g fv1 fv2 (s s' : @mctx R g) :
  agree (fv1 ++ fv2) s s' -> agree fv1 s s'.
Proof. by apply: sub_agree => v; rewrite mem_cat => ->. Qed.

Local Lemma agree_catr g fv1 fv2 (s s' : @mctx R g) :
  agree (fv1 ++ fv2) s s' -> agree fv2 s s'.
Proof. by apply: sub_agree => v; rewrite mem_cat => ->; rewrite orbT. Qed.

Local Lemma agree_cons g (x : string) t fv (y : @mtyp R t) (s s' : @mctx R g) :
  agree [seq v <- fv | v != x] s s' ->
  agree fv ((y, s) : @mctx R ((x, t) :: g)) (y, s').
Proof.
move=> ss' v vfv /=; have [//|xv] := eqVneq x v; apply: ss'.
by rewrite mem_filter vfv andbT eq_sym.
Qed.

(* reading a variable v != x.1 through mctx_strong is reading it directly *)
Local Lemma acc_mctx_strong g h (x : string * typ) (v : string)
    (s s' : @mctx R (g ++ x :: h)) : v != x.1 ->
  acc_typ (map snd (g ++ x :: h)) (index v (dom (g ++ x :: h))) s =
  acc_typ (map snd (g ++ x :: h)) (index v (dom (g ++ x :: h))) s' ->
  acc_typ (map snd (g ++ h)) (index v (dom (g ++ h))) (mctx_strong s) =
  acc_typ (map snd (g ++ h)) (index v (dom (g ++ h))) (mctx_strong s').
Proof.
move=> vx; elim: g s s' => [|a g ih] /= [a0 rho] [a0' rho'] /=.
  by rewrite eq_sym (negbTE vx).
by case: (a.1 == v) => //= /ih.
Qed.

Local Lemma agree_strong g h (x : string * typ) fv
    (s s' : @mctx R (g ++ x :: h)) :
  x.1 \notin dom (g ++ h) -> agree [seq v <- fv | v != x.1] s s' ->
  agree fv (mctx_strong s) (mctx_strong s').
Proof.
move=> xgh ss' v vfv; have [->|vx] := eqVneq v x.1.
  by rewrite (memNindex xgh) size_dom -(size_map snd); exact: acc_typ_default.
by apply: acc_mctx_strong => //; apply: ss'; rewrite mem_filter vx vfv.
Qed.

(* agreement of the environments seen by the bodies *)
Local Lemma agree_env_updl r g fv i v (rho : @mctx R (lifted r))
    (s : @mctx R g) :
  i \notin rec_deps r fv -> agree fv (env (updl r i v rho, s)) (env (rho, s)).
Proof.
move=> ifv x xfv; rewrite dom_cat index_cat.
case: ifPn => [xr|_]; last by apply: acc_env_r; rewrite size_dom leq_addr.
apply: acc_env_updl; apply: contraNneq ifv => <-.
by apply: (map_f (fun v => index v (dom r))); rewrite mem_filter xfv andbT.
Qed.

Local Lemma agree_env r g fv (rho : @mctx R (lifted r)) (s s' : @mctx R g) :
  agree [seq v <- fv | v \notin dom r] s s' ->
  agree fv (env (rho, s)) (env (rho, s')).
Proof.
move=> ss' x xfv; rewrite dom_cat index_cat; case: ifPn => xr.
  by apply: acc_env_l; rewrite -size_dom index_mem.
by rewrite size_dom; apply/acc_env_g/ss'; rewrite mem_filter xr xfv.
Qed.

(* defining an undefined position does not change a defined boolean *)
Local Lemma bval_env_updl r g c i v (rho : @mctx R (lifted r)) (s : @mctx R g) :
  defined r c rho -> ~~ dflag r i rho ->
  bval (r ++ g) c (env (updl r i v rho, s)) = bval (r ++ g) c (env (rho, s)).
Proof.
move=> dc di; have [ri|ri] := leqP (size r) i; first by rewrite updl_default.
rewrite /bval dom_cat index_cat; case: ifPn => cr.
  rewrite acc_env_updl//; apply: contraNneq di => <-.
  by move: dc; rewrite /defined cr.
rewrite size_dom acc_env_updl//.
by rewrite neq_ltn (leq_trans ri (leq_addr _ _)) orbT.
Qed.

Definition pointval r g (p : @mctx R (lifted r) * @mctx R g) : valuation :=
  fun c => if (lookup Unit (r ++ g) c == Bool) && defined r c p.1
           then Some (bval (r ++ g) c (env p)) else None.

Let pointvalE r g (p : @mctx R (lifted r) * @mctx R g) :
  pointval p =
    foldr (fun c => setval c (pointval p c)) (fun=> None) (dom (r ++ g)).
Proof.
apply/funext => c.
have : c \notin dom (r ++ g) -> pointval p c = None.
  rewrite /pointval /lookup => cg.
  by rewrite memNindex// nth_default ?size_map//; case: eqP.
elim: (dom (r ++ g)) => [|c' L ih] /= cL; first by rewrite cL.
rewrite /setval; case: eqP => [->//|cc']; apply: ih => cL'.
by apply: cL; rewrite inE negb_or cL' andbT; exact/eqP.
Qed.

(* pointval takes finitely many values, determined by the flags and the
   boolean values at the names of r ++ g *)
Lemma measurable_pointval r g
    (P : valuation -> @mctx R (lifted r) * @mctx R g -> bool) :
  (forall val, measurable_fun setT (P val)) ->
  measurable_fun setT (fun p => P (pointval p) p).
Proof.
move=> mP; apply: (eq_measurable_fun (fun p => P (foldr
    (fun c => setval c (pointval p c)) (fun=> None) (dom (r ++ g))) p)).
  by move=> p _ /=; rewrite -pointvalE.
elim: (dom (r ++ g)) P mP => [|c L ih] P mP /=; first exact: mP.
apply: (ih (fun val p => P (setval c (pointval p c) val) p)) => val.
rewrite /pointval; case: (_ == Bool) => /=; last exact: mP.
apply: (eq_measurable_fun _ _ (measurable_fun_ifT
  (measurableT_comp (@measurable_defined R r c) measurable_fst)
  (measurable_fun_ifT
     (measurableT_comp (@measurable_bval R (r ++ g) c) (@measurable_env R r g))
     (mP (setval c (Some true) val)) (mP (setval c (Some false) val)))
  (mP (setval c None val)))) => p _.
by rewrite /comp; case: ifP => _ //; case: (bval _ _).
Qed.

(* the valuation at p grows when an undefined position is defined *)
Local Lemma pointval_updl_def r g c i v (rho : @mctx R (lifted r))
    (s : @mctx R g) b :
  ~~ dflag r i rho -> pointval (rho, s) c = Some b ->
  pointval (updl r i v rho, s) c = Some b.
Proof.
move=> di; rewrite /pointval /=; case: ifP => // /andP[cB dc] [<-].
rewrite cB (bval_env_updl _ _ dc di) /defined dflag_updl.
by move: dc; rewrite /defined => /orP[]->; rewrite ?orbT.
Qed.

Definition bools r g : seq string :=
  [seq c <- undup (dom (r ++ g)) | lookup Unit (r ++ g) c == Bool].

Local Lemma mem_bools r g c :
  (c \in bools r g) = (lookup Unit (r ++ g) c == Bool).
Proof.
rewrite mem_filter mem_undup andb_idr// => /eqP cB.
have [//|cg] := boolP (c \in dom (r ++ g)).
by move: cB; rewrite /lookup (memNindex cg) nth_default// /dom !size_map.
Qed.

Definition consistent r g val (p : @mctx R (lifted r) * @mctx R g) : bool :=
  all (fun c => val c == pointval p c) (bools r g).

(* val extends the valuation at p *)
Local Definition extends r g val (p : @mctx R (lifted r) * @mctx R g) : bool :=
  all (fun c => (pointval p c == None) || (val c == pointval p c)) (bools r g).

Local Lemma measurable_consistent r g val :
  measurable_fun setT (@consistent r g val).
Proof.
apply: (@measurable_pointval r g (fun val' _ =>
  all (fun c => val c == val' c) (bools r g))) => val'.
exact: measurable_cst.
Qed.

Local Lemma measurable_extends r g val : measurable_fun setT (@extends r g val).
Proof.
apply: (@measurable_pointval r g (fun val' _ =>
  all (fun c => (val' c == None) || (val c == val' c)) (bools r g))) => val'.
exact: measurable_cst.
Qed.

Local Lemma extendsP r g val (p : @mctx R (lifted r) * @mctx R g) :
  reflect (forall c b, pointval p c = Some b -> val c = Some b)
    (extends val p).
Proof.
apply: (iffP allP) => [ex c b pc|ex c cb].
  have cb : c \in bools r g.
    rewrite mem_bools; move: pc; rewrite /pointval.
    by case: ifP => // /andP[->].
  by have := ex _ cb; rewrite pc /= => /eqP.
by case pc: (pointval p c) => [b|] //; rewrite (ex _ _ pc) eqxx orbT.
Qed.

(* if val extends the valuation after an undefined position is defined, it
   extends it before *)
Local Lemma extends_updl r g val i v (rho : @mctx R (lifted r))
    (s : @mctx R g) :
  ~~ dflag r i rho -> extends val (updl r i v rho, s) -> extends val (rho, s).
Proof.
move=> di /extendsP ex; apply/extendsP => c b pc.
by apply: ex; exact: pointval_updl_def.
Qed.

Fixpoint valuations (cs : seq string) : seq valuation :=
  if cs is c :: cs' then
    [seq setval c b val | b <- [:: None; Some true; Some false],
                          val <- valuations cs']
  else [:: fun=> None].

Definition totval (cs : seq string) (val : valuation) :=
  all (fun c => isSome (val c)) cs.

(* the positions of r that equation i waits for under val: those of its guard
   and of the free variables of the branch that val selects, of both branches
   if val does not give a value to the guard *)
Definition deps_val r g
    (eqs : forall i, @eqn R (r ++ g) (nth Unit (map snd r) i))
    (val : valuation) i : seq nat :=
  rec_deps r (if eqn_guard (eqs i) is Some c then
                c :: if val c is Some b then eqn_fv (eqs i) b
                     else eqn_fv (eqs i) true ++ eqn_fv (eqs i) false
              else eqn_fv (eqs i) true).

(* in a partial environment with defined variables at the positions defd,
   the variables of fv are defined iff their positions in r are in defd *)
Local Lemma all_defined_rec_deps r defd fv (rho : @mctx R (lifted r)) :
  flags defd rho -> all (defined r ^~ rho) fv = all (mem defd) (rec_deps r fv).
Proof.
move=> fl; rewrite /rec_deps all_map all_filter; apply: eq_all => c /=.
rewrite /defined; case: (boolP (c \in dom r)) => //= cr.
by rewrite fl // -size_dom index_mem.
Qed.

(* the position i of a variable undefined at rho is not a dependency of the
   variables of fv defined at rho *)
Local Lemma notin_rec_deps r fv i (rho : @mctx R (lifted r)) :
  all (defined r ^~ rho) fv -> ~~ dflag r i rho -> i \notin rec_deps r fv.
Proof.
move=> /allP fvd di; apply/mapP => -[c]; rewrite mem_filter => /andP[cr cfv] ic.
by move: (fvd _ cfv); rewrite /defined cr /= -ic (negbTE di).
Qed.

End environments.
Arguments flags {R} r defd rho.
Arguments pointval {R r g}.
Arguments measurable_pointval {R r g}.
Arguments deps_val {R r g} eqs val i.
Arguments consistent {R r g} val p.
Arguments extends {R r g} val p.
Arguments measurable_consistent {R r g} val.
Arguments measurable_extends {R r g} val.

Local Open Scope ring_scope.
Local Open Scope ereal_scope.

(* kernel lemmas: letin', observe, run and step *)
Section steps.
Context {R : realType}.

Lemma integral_letin' d1 d2 d3 (X : measurableType d1)
    (Y : measurableType d2) (Z : measurableType d3)
    (l : R.-sfker X ~> Y) (k : R.-sfker Y * X ~> Z) x
    (f : Z -> \bar R) : (forall z, 0 <= f z) -> measurable_fun setT f ->
  \int[letin' l k x]_z f z = \int[l x]_y \int[k (y, x)]_z f z.
Proof. by move=> f0 mf; rewrite letin'_letin/= integral_kcomp. Qed.

Local Lemma integral_letin'_retk d1 d2 d3 (X : measurableType d1)
    (Y : pmeasurableType d2) (Z : measurableType d3) (f : X -> Y)
    (mf : measurable_fun setT f) (k : R.-sfker Y * X ~> Z) x (g : Z -> \bar R) :
  \int[letin' (ret mf) k x]_z g z = \int[k (f x, x)]_z g z.
Proof. by apply: eq_measure_integral => A mA _; rewrite letin'_retk. Qed.

(* a letin' at x only depends on l x and on k at the pairs (y, x) *)
Local Lemma letin'_eq_at d1 d2 d3 (X : measurableType d1)
    (Y : measurableType d2) (Z : measurableType d3)
    (l : R.-sfker X ~> Y) (k : R.-sfker Y * X ~> Z)
    x x' : l x = l x' -> (forall y, k (y, x) = k (y, x')) ->
  letin' l k x = letin' l k x'.
Proof.
move=> lx kx; apply/eq_measure/funext => U.
by rewrite !letin'E lx; apply: eq_integral => y _; rewrite kx.
Qed.

Lemma measurable_kernel1 d1 d2 d3 (X : measurableType d1)
    (Y : measurableType d2) (Z : measurableType d3) (k : R.-sfker X * Y ~> Z)
    y U : measurable U -> measurable_fun setT (fun x => k (x, y) U).
Proof.
by move=> mU; exact: measurable_fun_pair1 (measurable_kernel _ _ mU).
Qed.

Lemma measurable_int_kernel d1 d2 d3 (X : measurableType d1)
    (Y : measurableType d2) (Z : measurableType d3) (k : R.-sfker Y * X ~> Z)
    x (h : Z -> \bar R) : (forall z, 0 <= h z) -> measurable_fun setT h ->
  measurable_fun setT (fun y => \int[k (y, x)]_z h z).
Proof.
move=> h0 mh; apply: measurable_fun_integral_kernel => // V mV.
exact: measurable_kernel1.
Qed.

Variables (g r : ctx).
Local Notation pt := (@mctx R (lifted r) * @mctx R g)%type.

Definition observe val : ptrans R g r :=
  ite (measurable_consistent val) (ret measurable_fst) fail'.

Lemma integral_observe val (p : pt) (f : @mctx R (lifted r) -> \bar R) :
  measurable_fun setT f ->
  \int[observe val p]_u f u = if consistent val p then f p.1 else 0.
Proof.
move=> mf; rewrite /observe iteE; case: ifP => _.
  by rewrite retE integral_dirac// diracT mul1e.
rewrite (eq_measure_integral mzero) ?integral_measure_zero// => A mA _.
by rewrite fail'E.
Qed.

Variables (eqs : forall i, @eqn R (r ++ g) (nth Unit (map snd r) i)).

Lemma branchE i (p : pt) :
  branch eqs i p = eqn_ker (eqs i) (gval eqs i p) (env p).
Proof.
apply/eq_measure/funext => U; rewrite /branch kprecompE /sel iteE /gsel /gval.
by case: (eqn_guard _) => [c|] //; case: bval.
Qed.

Local Lemma runE i (p : pt) V : measurable V ->
  run eqs i p V = branch eqs i p ((fun v => updl r i v p.1) @^-1` V).
Proof. by move=> mV; rewrite /run letin'_kret. Qed.

Local Lemma run_dirac i (p : pt) V :
  run eqs i p V = \int[branch eqs i p]_v \d_(updl r i v p.1) V.
Proof. by rewrite /run letin'E; apply: eq_integral => v _; rewrite retE. Qed.

Lemma integral_run i (p : pt) (f : @mctx R (lifted r) -> \bar R) :
  (forall z, 0 <= f z) -> measurable_fun setT f ->
  \int[run eqs i p]_z f z = \int[branch eqs i p]_v f (updl r i v p.1).
Proof.
move=> f0 mf; rewrite /run integral_letin'//.
by apply: eq_integral => v _; rewrite integral_dirac// diracT mul1e.
Qed.

Local Lemma stepE i (p : pt) :
  step eqs i p = if ready eqs i p then run eqs i p else \d_p.1.
Proof. by rewrite /step iteE; case: ifP. Qed.

Local Lemma bottomE (s : @mctx R g) : bottom g r s = \d_point :> (_ -> \bar R).
Proof. by []. Qed.

End steps.
Arguments observe {R g r} val.

(* irrelevance of the variables an expression does not read *)
Section irrelevance.
Context {R : realType}.

Local Lemma execD_var_tobool g (c : string) t (tE : t = lookup Unit g c)
    (s : @mctx R g) :
  tobool (projT1 (execD (exp_var c tE)) s) = bval g c s.
Proof. by subst t; rewrite execD_var_erefl. Qed.

(* a guard variable c is a boolean variable, the only free variable of the
   condition, which evaluates to the value of c; stated for any z and t, to
   case on e *)
Let guard_varP z g t (e : @exp R z g t) :
  (match z as z0 return exp z0 g t -> Prop with
  | D => match t as t0 return exp D g t0 -> Prop with
         | Bool => fun e => forall c, guard_var e = Some c ->
             [/\ lookup Unit g c = Bool, free_vars e = [:: c] &
               forall s : mctx g, projT1 (execD e) s = bval g c s]
         | _ => fun=> True
         end
  | P => fun=> True
  end) e.
Proof.
case: e => {z g t}.
(* the cases left are the constructors whose type is Bool only for some
   arguments: exp_bin, exp_proj1, exp_proj2, exp_var, exp_if, exp_weak *)
all: try by [].
- by case.
- by move=> g; case.
- by move=> g t1; case.
- move=> g x t tE; case: t tE => // tE c [<-].
  by split=> [|//|s]; [exact: esym | rewrite -(execD_var_tobool tE)].
- by case=> // g; case.
- by case=> // g h; case.
Qed.

Local Lemma guard_varE g (e : @exp R D g Bool) c : guard_var e = Some c ->
  [/\ lookup Unit g c = Bool, free_vars e = [:: c] &
    forall s : mctx g, projT1 (execD e) s = bval g c s].
Proof. exact: (guard_varP e). Qed.

(* an equation body is plain or a conditional on a variable *)
Local Lemma body_guardP z g t (e : @exp R z g t) :
  (body_guard e = None /\ forall b, body_branch e b = e) \/
  exists c e1 e2 e3, e = exp_if e1 e2 e3 /\ guard_var e1 = Some c.
Proof.
case: e => {z g t}; try by left.
move=> z g t e1 e2 e3; case E: (guard_var e1) => [c|].
  by right; exists c, e1, e2, e3.
by left; rewrite /= E.
Qed.

Local Lemma body_guard_bool z g t (e : @exp R z g t) c :
  body_guard e = Some c -> lookup Unit g c = Bool.
Proof.
have [[->//]|[c' [e1 [e2 [e3 [-> E]]]]]] := body_guardP e.
by rewrite /= E => -[<-]; have [] := guard_varE E.
Qed.

(* the guard of a body is a free variable of the body *)
Local Lemma body_guard_fv z g t (e : @exp R z g t) c :
  body_guard e = Some c -> c \in free_vars e.
Proof.
have [[->//]|[c' [e1 [e2 [e3 [-> E]]]]]] := body_guardP e.
by have [_ fvc _] := guard_varE E; rewrite /= E fvc => -[<-]; exact: mem_head.
Qed.

(* the branch of a body selected by its guard has the semantics of the body *)
Lemma execP_body_branch g t (e : @exp R P g t) x :
  execP (body_branch e (if body_guard e is Some c then bval g c x else true))
    x = execP e x.
Proof.
have [[-> ->//]|[c [e1 [e2 [e3 [-> E]]]]]] := body_guardP e.
have [_ _ e1E] := guard_varE E.
by rewrite /= E execP_if iteE e1E; case: bval.
Qed.

Lemma branch_exec g r
    (es : forall n, @exp R P (r ++ g) (nth Unit (map snd r) n)) i p :
  branch (fun n => exec_eqn (es n)) i p = execP (es i) (env p).
Proof. by rewrite branchE; exact: execP_body_branch. Qed.

(* the block semantics at s and s' agree when the readiness tests, the
   branches and the continuation agree in every partial environment *)
Local Lemma letrec_sem_agree g r t
    (eqs : forall i, @eqn R (r ++ g) (nth Unit (map snd r) i))
    (ke : pval R (r ++ g) t) (s s' : @mctx R g) :
  (forall i, (i < size r)%N -> forall rho : @mctx R (lifted r),
    ready eqs i (rho, s) = ready eqs i (rho, s')) ->
  (forall i, (i < size r)%N -> forall rho : @mctx R (lifted r),
    branch eqs i (rho, s) = branch eqs i (rho, s')) ->
  (forall rho : @mctx R (lifted r), ke (env (rho, s)) = ke (env (rho, s'))) ->
  letrec_sem eqs ke s = letrec_sem eqs ke s'.
Proof.
move=> hready hks hke.
have hF L (k : pstate R g r) :
    all (gtn (size r)) L -> k s = k s' ->
  foldl (fun k i => letin' k (step eqs i)) k L s =
  foldl (fun k i => letin' k (step eqs i)) k L s'.
  elim: L k => //= i L ih k /andP[ir hL] hk; apply: ih => //.
  apply: letin'_eq_at => // rho; rewrite !stepE hready//.
  by case: ifP => // _; apply: letin'_eq_at => //; exact: hks.
have hI m (k : pstate R g r) : k s = k s' ->
  iter m (round eqs) k s = iter m (round eqs) k s'.
  elim: m k => // m ih k hk; rewrite iterSr; apply/ih/hF => //.
  by apply/allP => i; rewrite mem_iota.
rewrite /letrec_sem; apply: letin'_eq_at => [|rho]; first exact: hI.
rewrite !iteE /cready /=; case: ifP => _; first exact: hke.
by apply/eq_measure/funext => U; rewrite !fail'E.
Qed.

(* irrelevance for a block follows from irrelevance for its bodies and its
   continuation; the guards are free variables of the bodies *)
Local Lemma execP_letrec_agree g r t
    (es : forall n, @exp R P (r ++ g) (nth Unit (map snd r) n))
    (e : @exp R P (r ++ g) t) (s s' : @mctx R g) :
  (forall i (x x' : @mctx R (r ++ g)),
    agree (free_vars (es i)) x x' -> execP (es i) x = execP (es i) x') ->
  (forall x x' : @mctx R (r ++ g),
    agree (free_vars e) x x' -> execP e x = execP e x') ->
  agree (free_vars (exp_letrec es e)) s s' ->
  execP (exp_letrec es e) s = execP (exp_letrec es e) s'.
Proof.
move=> ihs ihe ss'; rewrite execP_letrec.
pose bfv := flatten [seq free_vars (es i) | i <- iota 0 (size r)] ++
  free_vars e.
have henv rho : agree bfv (env (rho, s)) (env (rho, s')) := agree_env rho ss'.
have hsub i : (i < size r)%N -> {subset free_vars (es i) <= bfv}.
  move=> ir v vi; rewrite mem_cat; apply/orP; left.
  by apply/flatten_mapP; exists i; rewrite ?mem_iota.
have hsube : {subset free_vars e <= bfv}.
  by move=> v vi; rewrite mem_cat vi orbT.
apply: letrec_sem_agree => [i ir rho|i ir rho|rho].
- rewrite /ready /fv_defined /=; case G: (body_guard (es i)) => [c|] //.
  by rewrite /bval (henv _ _ (hsub _ ir _ (body_guard_fv G))).
- by rewrite !branch_exec; apply: ihs; exact: sub_agree (hsub _ ir) (henv _).
- by apply: ihe; exact: sub_agree hsube (henv _).
Qed.

(* e has the same semantics in two environments that agree on its free
   variables *)
Lemma exec_agree z g t (e : @exp R z g t) :
  (match z with
  | D => fun e => forall s s', agree (free_vars e) s s' ->
                  projT1 (execD e) s = projT1 (execD e) s'
  | P => fun e => forall s s', agree (free_vars e) s s' ->
                  execP e s = execP e s'
  end) e.
Proof.
elim: e => {z g t}.
- by move=> *; rewrite execD_unit.
- by move=> *; rewrite execD_bool.
- by move=> *; rewrite execD_nat.
- by move=> *; rewrite execD_real.
- by move=> g e ih n s s' /ih es; rewrite execD_pow/= es.
- by move=> g x e ih s s' /ih es; rewrite execD_pow_real/= es.
- by case=> g e1 ih1 e2 ih2 s s' ss'; rewrite execD_bin/=
    (ih1 _ _ (agree_catl ss')) (ih2 _ _ (agree_catr ss')).
- by case=> g e1 ih1 e2 ih2 s s' ss'; rewrite execD_rel/=
    (ih1 _ _ (agree_catl ss')) (ih2 _ _ (agree_catr ss')).
- by case=> g e1 ih1 e2 ih2 s s' ss'; rewrite execD_rel_real/=
    (ih1 _ _ (agree_catl ss')) (ih2 _ _ (agree_catr ss')).
- by move=> g t1 t2 e1 ih1 e2 ih2 s s' ss'; rewrite execD_pair/=
    (ih1 _ _ (agree_catl ss')) (ih2 _ _ (agree_catr ss')).
- by move=> g t1 t2 e ih s s' /ih es; rewrite execD_proj1/= es.
- by move=> g t1 t2 e ih s s' /ih es; rewrite execD_proj2/= es.
- move=> g x t tE; subst t => s s' ss'.
  by rewrite execD_var_erefl/=; apply/ss'/mem_head.
- by move=> g e ih s s' /ih es; rewrite execD_bernoulli/= es.
- by move=> g n e ih s s' /ih es; rewrite execD_binomial/= es.
- by move=> *; rewrite execD_uniform.
- by move=> *; rewrite execD_beta.
- by move=> g n e ih s s' /ih es; rewrite execD_poisson/= es.
- by move=> g e ih sg sg0 s s' /ih es; rewrite execD_normal/= es.
- move=> g t e ih s s' /ih es; rewrite execD_normalize_pt/=.
  by apply: eq_probability => U; rewrite /normalize_pt !normalizeE es.
- move=> g t1 t2 x e1 ih1 e2 ih2 s s' ss'.
  rewrite execP_letin; apply: letin'_eq_at => [|y].
    exact: (ih1 _ _ (agree_catl ss')).
  exact: (ih2 _ _ (agree_cons y (agree_catr ss'))).
- by move=> g t e ih s s' /ih es; rewrite execP_sample/= !sampleE es.
- move=> g e ih s s' /ih es; rewrite execP_score.
  by apply/eq_measure/funext => U; rewrite /score/= !mscoreE es.
- move=> g t e ih s s' /ih es; rewrite execP_return.
  by apply/eq_measure/funext => U; rewrite !retE es.
- case=> g t e1 ih1 e2 ih2 e3 ih3 s s' /[dup] /agree_catl/ih1 e1s
    /agree_catr ss'.
    by rewrite execD_if/= e1s (ih2 _ _ (agree_catl ss'))
      (ih3 _ _ (agree_catr ss')).
  by rewrite execP_if/= !iteE e1s (ih2 _ _ (agree_catl ss'))
    (ih3 _ _ (agree_catr ss')).
- case=> g h t x e ih xgh s s' /(agree_strong xgh)/ih es.
    by rewrite execD_weak/= /weak/= es.
  by rewrite execP_weak; exact: es.
- move=> g r t es ihs e ihe s s'.
  exact: execP_letrec_agree.
Qed.

End irrelevance.

(* a block: instance of the abstract theory, decomposition, main results *)
Section block.
Context {R : realType}.
Variables (g r : ctx) (t : typ).
Variables (es : forall n, @exp R P (r ++ g) (nth Unit (map snd r) n))
          (e : @exp R P (r ++ g) t).
Variable s : @mctx R g.

(* the equations, as in execP_letrec, and their dependencies *)
Local Notation eqs := (fun i => exec_eqn (es i)).
Local Notation deps := (deps_val eqs).
Local Notation K := (pstate R g r).
Local Notation pt := (@mctx R (lifted r) * @mctx R g)%type.
Implicit Types (rho : @mctx R (lifted r)) (k : K).

(* C val: the partial environments consistent with val; Cx val, the trace of
   val: the partial environments whose valuation val extends *)
Local Notation C val :=
  [set rho : @mctx R (lifted r) | consistent val (rho, s)].
Local Notation Cx val :=
  [set rho : @mctx R (lifted r) | extends val (rho, s)].

Let measurable_at (b : pt -> bool) :
  measurable_fun setT b -> measurable [set rho | b (rho, s)].
Proof.
move=> mb; rewrite -[X in measurable X]setTI.
exact: (measurable_fun_pair1 s mb measurableT (Y := [set true])).
Qed.

Local Lemma measurable_C val : measurable (C val).
Proof. exact: measurable_at (measurable_consistent val). Qed.

Local Lemma measurable_Cx val : measurable (Cx val).
Proof. exact: measurable_at (measurable_extends val). Qed.

Local Lemma C_sub_Cx val : C val `<=` Cx val.
Proof. by move=> rho; apply: sub_all => c /eqP ->; rewrite eqxx orbT. Qed.

(* exactly one element of valuations cs agrees with v on cs, if cs is uniq *)
Local Lemma count_valuations (cs : seq string) (v : valuation) : uniq cs ->
  count (fun val => all (fun c => val c == v c) cs) (valuations cs) = 1%N.
Proof.
elim: cs => [|c cs ih] //= /andP[ccs ucs].
rewrite !count_cat !count_map /=.
have cnt b : count (fun val => (setval c b val c == v c) &&
    all (fun c' => setval c b val c' == v c') cs) (valuations cs) = (b == v c).
  rewrite (eq_count (a2 := fun val => (b == v c) &&
      all (fun c' => val c' == v c') cs)).
    move=> val /=; rewrite /setval eqxx /=; congr (_ && _).
    apply: eq_in_all => c' c'cs /=; rewrite ifN//.
    by apply: contraNneq ccs => <-.
  by case: (b == v c) => /=; [exact: ih | exact: count_pred0].
by rewrite !cnt; case: (v c) => [[]|].
Qed.

(* every partial environment is in the trace of a total valuation of the
   booleans in scope *)
Local Lemma Cx_total rho :
  exists2 val, val \in valuations (bools r g) &
    totval (bools r g) val /\ Cx val rho.
Proof.
pose v c := Some (odflt true (pointval (rho, s) c)).
have /hasP[val vals /allP vv] :
    has (fun val => all (fun c => val c == v c) (bools r g))
      (valuations (bools r g)).
  by rewrite has_count count_valuations//; exact/filter_uniq/undup_uniq.
exists val => //; split; apply/allP => c /vv/eqP ->//.
by rewrite /v; case: (pointval (rho, s) c) => [[]|].
Qed.

(* the sets C val, for val in valuations (bools r g), partition the partial
   environments *)
Local Lemma integral_partition (mu : {measure set @mctx R (lifted r) -> \bar R})
    (f : @mctx R (lifted r) -> \bar R) :
  measurable_fun setT f -> (forall rho, 0 <= f rho) ->
  \sum_(val <- valuations (bools r g)) \int[mu]_(rho in C val) f rho =
  \int[mu]_rho f rho.
Proof.
move=> mf f0; under eq_bigr do rewrite integral_mkcond.
rewrite -ge0_integral_sum//.
- move=> val; apply/(measurable_restrictT _ (measurable_C val)).
  exact: measurable_funTS.
- by move=> val x _; rewrite patchE; case: ifP.
- apply: eq_integral => rho _; under eq_bigr do rewrite patchE.
  rewrite -big_mkcond big_const_seq (eq_count (a2 := consistent^~ (rho, s))).
    by move=> val; apply/idP/idP => [/set_mem//|cv]; exact: mem_set.
  by rewrite count_valuations ?filter_uniq ?undup_uniq//= adde0.
Qed.

Local Lemma letin'_observe_letin' d (Z : measurableType d) k val
    (k' : R.-sfker pt ~> Z) U : measurable U ->
  letin' (letin' k (observe val)) k' s U =
  \int[k s]_(rho in C val) k' (rho, s) U.
Proof.
move=> mU; have mk := measurable_kernel1 k' s mU.
rewrite letin'E integral_letin'// [RHS]integral_mkcond.
apply: eq_integral => rho _.
by rewrite integral_observe// patchE [_ \in _]asboolb.
Qed.

Local Lemma observe_partition d (Z : measurableType d) k
    (k' : R.-sfker pt ~> Z) U : measurable U ->
  \sum_(val <- valuations (bools r g)) letin' (letin' k (observe val)) k' s U =
  letin' k k' s U.
Proof.
move=> mU; under eq_bigr do rewrite letin'_observe_letin'//.
rewrite integral_partition ?letin'E//.
exact: measurable_kernel1.
Qed.

(* the transition run eqs i after the state k, without readiness test *)
Let F k i : K := letin' k (run eqs i).

Definition chain L : K := sched F (bottom g r) L.

Definition schedule val L :=
  valid (deps val) [::] L && perm_eq L (iota 0 (size r)).

Local Lemma FE k i V : F k i s V = \int[k s]_rho run eqs i (rho, s) V.
Proof. by rewrite /F letin'E. Qed.

(* for a fixed val, the abstract theory is instantiated with E := eqon val,
   equality on the trace of val, and P := conc, concentration on the partial
   environments with defined variables at the positions defd;
   concx is conc within the trace of val *)
Local Definition eqon val k k' :=
  forall V, measurable V -> k s (V `&` Cx val) = k' s (V `&` Cx val).

Local Definition conc defd k := k s (~` [set rho | flags r defd rho]) = 0.

Local Definition concx val defd k :=
  k s (~` [set rho | flags r defd rho] `&` Cx val) = 0.

Local Lemma eqon_refl val k : eqon val k k.
Proof. by []. Qed.

Local Lemma eqon_trans val k2 k1 k3 :
  eqon val k1 k2 -> eqon val k2 k3 -> eqon val k1 k3.
Proof. by move=> k12 k23 V mV; rewrite k12// k23. Qed.

Local Lemma conc_eq defd defd' k : defd =i defd' -> conc defd k -> conc defd' k.
Proof.
move=> dd'; rewrite /conc.
suff -> : [set rho : @mctx R (lifted r) | flags r defd' rho] =
    [set rho | flags r defd rho] by [].
by apply/seteqP; split => rho; apply: eq_flags => i; rewrite dd'.
Qed.

(* running an undefined equation from a partial environment outside the
   trace of val does not enter the trace *)
Local Lemma run_notin_Cx val i rho V : measurable V ->
  ~ Cx val rho -> ~~ dflag r i rho -> run eqs i (rho, s) (V `&` Cx val) = 0.
Proof.
move=> mV rhoC di; rewrite runE.
  exact: measurableI mV (measurable_Cx val).
rewrite (_ : _ @^-1` _ = set0) ?measure0//.
by apply/seteqP; split=> // v [_ /= Cv]; exact: rhoC (extends_updl di Cv).
Qed.

(* a kernel concentrated on flags r defd only sees its integrand there *)
Let eq_integral_conc defd k (f h : @mctx R (lifted r) -> \bar R) :
  conc defd k -> measurable_fun setT f -> measurable_fun setT h ->
  (forall rho, flags r defd rho -> f rho = h rho) ->
  \int[k s]_rho f rho = \int[k s]_rho h rho.
Proof.
move=> ck mf mh fh; apply: ae_eq_integral => //.
exists (~` [set rho | flags r defd rho]); split => //.
  exact/measurableC/measurable_flags.
by move=> rho /= nfh fl; apply: nfh => _; exact: fh.
Qed.

Local Lemma conc_F defd k i : conc defd k -> conc (i :: defd) (F k i).
Proof.
move=> ck; rewrite /conc FE.
rewrite (eq_integral_conc (h := fun=> 0) ck) ?integral0_eq//.
  by apply: measurable_kernel1; exact/measurableC/measurable_flags.
move=> rho fl; rewrite runE; first exact/measurableC/measurable_flags.
rewrite (_ : _ @^-1` _ = set0) ?measure0//.
by apply/seteqP; split=> // v /= nfl; exact: nfl (flags_updl v fl).
Qed.

(* an integral can be restricted to D if the integrand vanishes outside D,
   up to a null set N *)
Local Lemma integral_null_out d (T : measurableType d)
    (mu : {measure set T -> \bar R}) (D N : set T) (f : T -> \bar R) :
  measurable D -> measurable N -> mu N = 0 -> measurable_fun setT f ->
  (forall x, ~ D x -> ~ N x -> f x = 0) ->
  \int[mu]_x f x = \int[mu]_(x in D) f x.
Proof.
move=> mD mN N0 mf fDN; rewrite [in RHS]integral_mkcond.
apply: ae_eq_integral => //.
  exact/(measurable_restrictT _ mD).1/measurable_funTS.
exists N; split => // x /= nfx; apply: contrapT => Nx; apply: nfx => _.
rewrite patchE; have [Dx|Dx] := pselect (D x).
  by rewrite (mem_set Dx).
by rewrite (memNset Dx) (fDN _ Dx Nx).
Qed.

(* against a kernel concentrated on defd, an integral can be restricted to the
   trace of val and defd if the integrand vanishes on defd outside the trace *)
Local Lemma conc_integral val defd k f : conc defd k -> measurable_fun setT f ->
  (forall rho, ~ Cx val rho -> flags r defd rho -> f rho = 0) ->
  \int[k s]_rho f rho =
  \int[k s]_(rho in Cx val `&` [set rho | flags r defd rho]) f rho.
Proof.
move=> ck mf f0; apply: (integral_null_out _ _ ck mf) => [||rho nD /contrapT].
- exact: measurableI (measurable_Cx val) (measurable_flags r defd).
- exact/measurableC/measurable_flags.
- by move=> fl; apply: f0 => // Crho; exact: nD.
Qed.

(* kernels equal on the trace of val have the same integrals over its subsets *)
Local Lemma eqon_integral val k k' D : eqon val k k' -> D `<=` Cx val ->
  forall h, \int[k s]_(rho in D) h rho = \int[k' s]_(rho in D) h rho.
Proof.
move=> kk' DC h; apply: eq_measure_integral => A mA AD.
have AC : A `&` Cx val = A by apply/setIidPl => x /AD; exact: DC.
by rewrite -AC kk'.
Qed.

Local Lemma F_eqon val defd k k' i : conc defd k -> conc defd k' ->
  i \notin defd -> eqon val k k' -> eqon val (F k i) (F k' i).
Proof.
move=> ck ck' iNd kk' V mV; have mW := measurableI _ _ mV (measurable_Cx val).
have f0 rho : ~ Cx val rho -> flags r defd rho ->
    run eqs i (rho, s) (V `&` Cx val) = 0.
  by move=> Crho fl; apply: run_notin_Cx => //; exact: flags_dflagN fl iNd.
rewrite !FE (conc_integral ck (measurable_kernel1 (run eqs i) s mW) f0).
rewrite (conc_integral ck' (measurable_kernel1 (run eqs i) s mW) f0).
exact: (eqon_integral kk' (@subIsetl _ (Cx val) _)).
Qed.

(* two undefined equations ready under the dependencies dv commute on the
   trace of val, if a ready body does not see the update of an undefined
   position (branch_updl): Fubini on the two branch measures (fubini_updl) *)
Section commutation.
Variables (val : valuation) (dv : nat -> seq nat).
Hypothesis branch_updl : forall defd i j v rho, Cx val rho ->
  flags r defd rho -> i \notin defd -> ready_abs dv defd j ->
  branch eqs j (updl r i v rho, s) = branch eqs j (rho, s).

(* running equation i then equation j, as a kernel *)
Let run2 i j : ptrans R g r :=
  letin' (run eqs i) (kprecomp (measurable_fun_pair measurable_fst
    (measurableT_comp measurable_snd measurable_snd)) (run eqs j)).

Let run2E i j rho W : measurable W ->
  run2 i j (rho, s) W =
  \int[branch eqs i (rho, s)]_v run eqs j (updl r i v rho, s) W.
Proof.
by move=> mW; rewrite /run2 letin'E integral_run//; exact: measurable_kernel1.
Qed.

Let F2E k i j W : measurable W ->
  F (F k i) j s W = \int[k s]_rho run2 i j (rho, s) W.
Proof.
move=> mW; have mj := measurable_kernel1 (run eqs j) s mW.
rewrite FE /F integral_letin'//.
by apply: eq_integral => rho _; rewrite run2E// integral_run.
Qed.

Let fubini_updl i j rho W : measurable W -> i != j ->
  \int[branch eqs i (rho, s)]_v \int[branch eqs j (rho, s)]_w
    \d_(updl r j w (updl r i v rho)) W =
  \int[branch eqs j (rho, s)]_w \int[branch eqs i (rho, s)]_v
    \d_(updl r i v (updl r j w rho)) W.
Proof.
move=> mW ij; have mu : measurable_fun setT
    (fun p : @mtyp R (nth Unit (map snd r) i) *
             @mtyp R (nth Unit (map snd r) j) =>
     updl r j p.2 (updl r i p.1 rho)).
  exact: (measurableT_comp (measurable_updl r j) (measurable_fun_pair
    measurable_snd (measurableT_comp (measurable_updl r i)
    (measurable_fun_pair measurable_fst (measurable_cst rho))))).
rewrite (sfinite_Fubini (T' (branch eqs i) (rho, s))
  (T' (branch eqs j) (rho, s))
  (fun p => \d_(updl r j p.2 (updl r i p.1 rho)) W) (fun=> measure_ge0 _ _)
  (measurableT_comp (measurable_fun_dirac mW) mu)) /=.
apply: eq_integral => w _; apply: eq_integral => v _.
by rewrite (updl_updl _ _ _ ij).
Qed.

(* from outside the trace of val, running j after the update of i, for
   distinct undefined i and j, does not enter the trace *)
Let run_updl_notin_Cx i j v rho V : measurable V ->
  i != j -> ~ Cx val rho -> ~~ dflag r i rho -> ~~ dflag r j rho ->
  run eqs j (updl r i v rho, s) (V `&` Cx val) = 0.
Proof.
move=> mV ij Crho di dj; apply: run_notin_Cx => //.
  by move=> C'; apply: Crho; exact: extends_updl di C'.
by rewrite dflag_updl eq_sym (negbTE ij).
Qed.

Local Lemma F_comm defd k i j : conc defd k -> i \notin defd ->
  j \notin defd -> ready_abs dv defd i -> ready_abs dv defd j ->
  i != j -> eqon val (F (F k i) j) (F (F k j) i).
Proof.
move=> ck idefd jdefd ri rj ij V mV.
have mW := measurableI _ _ mV (measurable_Cx val); rewrite !F2E//.
apply: (eq_integral_conc ck (measurable_kernel1 _ _ mW)
  (measurable_kernel1 _ _ mW)).
move=> rho fl; have di := flags_dflagN fl idefd.
have dj := flags_dflagN fl jdefd.
rewrite !run2E//; have [Crho|Crho] := pselect (Cx val rho); last first.
  rewrite !integral0_eq// => [v _|w _]; first by rewrite run_updl_notin_Cx.
  by rewrite run_updl_notin_Cx// eq_sym.
under eq_integral => v _ do
  rewrite run_dirac (branch_updl _ Crho fl idefd rj).
under [RHS]eq_integral => w _ do
  rewrite run_dirac (branch_updl _ Crho fl jdefd ri).
exact: fubini_updl.
Qed.

End commutation.

(* in a partial environment extended by val, with defined variables at the
   positions defd, the dependencies of equation j under val are in defd iff
   the variables it reads are defined *)
Local Lemma deps_extends val defd j rho :
  extends val (rho, s) -> flags r defd rho ->
  ready_abs (deps val) defd j = fv_defined eqs j (rho, s).
Proof.
move=> /extendsP ex fl.
rewrite /ready_abs /deps_val -(all_defined_rec_deps _ fl) /fv_defined /=.
case G: (body_guard (es j)) => [c|//] /=; case dc: (defined r c rho) => //=.
have /ex -> // : pointval (rho, s) c = Some (bval (r ++ g) c (env (rho, s))).
by rewrite /pointval (body_guard_bool G) eqxx dc.
Qed.

(* in a partial environment extended by val, with defined variables at the
   positions defd, a branch ready under val does not see the update of an
   undefined position *)
Local Lemma branch_updl val defd i j v rho :
  extends val (rho, s) -> flags r defd rho -> i \notin defd ->
  ready_abs (deps val) defd j ->
  branch eqs j (updl r i v rho, s) = branch eqs j (rho, s).
Proof.
move=> ex fl iNd; have di := flags_dflagN fl iNd.
rewrite (deps_extends _ ex fl) !branchE /fv_defined /gval /=.
case: (body_guard (es j)) => [c /andP[dc fvd]|fvd];
  first rewrite bval_env_updl//; exact: (exec_agree (body_branch (es j) _) _ _
  (agree_env_updl v rho s (notin_rec_deps fvd di))).
Qed.

(* in a partial environment extended by val, with defined variables at the
   positions defd, readiness is the abstract one *)
Local Lemma ready_extends val defd i rho : (i < size r)%N ->
  extends val (rho, s) -> flags r defd rho ->
  ready eqs i (rho, s) = fire (deps val) (fun _ _ => true) defd i.
Proof.
move=> ir ex fl.
by rewrite /ready /fire /sready (fl _ ir) (deps_extends _ ex fl).
Qed.

(* the continuation runs when every equation is defined *)
Local Lemma cready_full rho :
  flags r (iota 0 (size r)) rho -> cready (rho, s).
Proof.
by move=> fl; apply/allP => j jr; rewrite fl//; move: jr; rewrite mem_iota.
Qed.

Definition defd_iter val m := iter m (round_pat (deps val) (size r)) [::].

Local Lemma conc_bottom : conc [::] (bottom g r).
Proof.
rewrite /conc bottomE diracE memNset// => /= fl.
by apply: fl => j _; rewrite dflag_point.
Qed.

Local Lemma conc_concx val defd k : conc defd k -> concx val defd k.
Proof.
move=> ck; rewrite /concx; apply: subset_measure0 ck; last exact: subIsetl.
  exact: measurableI (measurableC (measurable_flags r defd)) (measurable_Cx _).
exact/measurableC/measurable_flags.
Qed.

(* conc_integral for a kernel concentrated on defd within the trace of val and
   an integrand vanishing outside the trace *)
Local Lemma concx_integral val defd k f :
  concx val defd k -> measurable_fun setT f ->
  (forall rho, ~ Cx val rho -> f rho = 0) ->
  \int[k s]_rho f rho =
  \int[k s]_(rho in Cx val `&` [set rho | flags r defd rho]) f rho.
Proof.
move=> ck mf f0; apply: (integral_null_out _ _ ck mf) => [||rho nD nN].
- exact: measurableI (measurable_Cx val) (measurable_flags r defd).
- exact: measurableI (measurableC (measurable_flags r defd)) (measurable_Cx _).
- by apply: f0 => Crho; apply: nN; split => // fl; exact: nD.
Qed.

(* the decomposition of a filtered sweep on the trace of val: the step st i
   runs equation i at the pairs p where b i p holds, which, on the trace of
   val, are those where i fires under the dependencies dv and the selection
   sel; then the iteration of the kernels equals, on the trace of val, the
   abstract iteration fround and is concentrated on its pattern *)
Section sweep.
Variables (val : valuation) (dv : nat -> seq nat).
Variables (sel : seq nat -> nat -> bool) (b : nat -> pt -> bool).
Variable mb : forall i, measurable_fun setT (b i).
Hypothesis bE : forall defd i rho, (i < size r)%N -> Cx val rho ->
  flags r defd rho -> b i (rho, s) = fire dv sel defd i.
Hypothesis b_undef : forall i p, b i p -> ~~ dflag r i p.1.

Local Notation st i := (ite (mb i) (run eqs i) (ret measurable_fst)).
Local Notation steps := (foldl (fun k i => letin' k (st i))).
Local Notation sweep := (fun (q : seq nat * K) i =>
  if fire dv sel q.1 i then (rcons q.1 i, F q.2 i) else q).

Let stE i p : st i p = if b i p then run eqs i p else \d_p.1.
Proof. by rewrite iteE; case: ifP. Qed.

(* a step from outside the trace of val does not enter it *)
Let st_notin_Cx i V : measurable V ->
  forall rho, ~ Cx val rho -> st i (rho, s) (V `&` Cx val) = 0.
Proof.
move=> mV rho rhoC; rewrite stE; case: ifPn => [/b_undef|_].
  exact: run_notin_Cx.
by rewrite /= diracE memNset// => -[_ /rhoC].
Qed.

Let st_fire defd i rho : (i < size r)%N -> Cx val rho -> flags r defd rho ->
  st i (rho, s) = if fire dv sel defd i then run eqs i (rho, s) else \d_rho.
Proof. by move=> ir Crho fl; rewrite stE (bE ir Crho fl). Qed.

Let st_eqon defd k k' i : (i < size r)%N -> eqon val k k' ->
  concx val defd k -> conc defd k' ->
  eqon val (letin' k (st i)) (sweep (defd, k') i).2.
Proof.
move=> ir kk' ck ck' V mV /=; have mW := measurableI _ _ mV (measurable_Cx val).
rewrite letin'E.
rewrite (concx_integral ck (measurable_kernel1 _ _ mW) (st_notin_Cx i mV)).
case: ifPn => [fi|nfi] /=.
  have /andP[_ /andP[idefd _]] := fi.
  rewrite FE (conc_integral (val := val) ck' (measurable_kernel1 _ s mW)).
    by move=> rho Crho fl; apply: run_notin_Cx => //; rewrite (fl _ ir).
  rewrite (eqon_integral kk' (@subIsetl _ (Cx val) _)).
  apply: eq_integral => rho /set_mem[Crho fl].
  by rewrite (st_fire ir Crho fl) fi.
rewrite -kk'// -[X in k s X]setIT -(integral_indic _ measurableT mW).
rewrite (concx_integral ck ((measurable_EFinP _ _).2 (measurable_indic mW))).
  by move=> rho Crho /=; rewrite indicE memNset// => -[_ /Crho].
apply: eq_integral => rho /set_mem[Crho fl].
by rewrite (st_fire ir Crho fl) (negbTE nfi) /= diracE.
Qed.

Let st_concx defd k k' i : (i < size r)%N -> concx val defd k ->
  concx val (sweep (defd, k') i).1 (letin' k (st i)).
Proof.
move=> ir ck /=; set D := (if _ then _ else _).1.
have mV := measurableC (@measurable_flags R r D).
have mW := measurableI _ _ mV (measurable_Cx val).
rewrite /concx letin'E.
rewrite (concx_integral ck (measurable_kernel1 _ _ mW) (st_notin_Cx i mV)).
apply: integral0_eq => rho [Crho fl]; rewrite (st_fire ir Crho fl).
case: ifPn => [fi|nfi] /=.
  rewrite runE// (_ : _ @^-1` _ = set0) ?measure0//.
  apply/seteqP; split => // v [/= nfl _]; apply: nfl; rewrite /D fi /=.
  by apply: (eq_flags _ (flags_updl v fl)) => j; rewrite mem_rcons.
by rewrite diracE memNset// /D (negbTE nfi) => -[].
Qed.

Let sweep_decomp L k (q : seq nat * K) : {subset L <= iota 0 (size r)} ->
  eqon val k q.2 -> concx val q.1 k -> conc q.1 q.2 ->
  [/\ eqon val (steps k L) (foldl sweep q L).2,
      concx val (foldl sweep q L).1 (steps k L) &
      conc (foldl sweep q L).1 (foldl sweep q L).2].
Proof.
elim: L k q => [|i L ih] k [defd k'] /= sub kk' ck ck'; first by split.
have ir : (i < size r)%N by have := sub i (mem_head _ _); rewrite mem_iota.
have {}sub j (jL : j \in L) := sub j (predU1r _ _ jL).
apply: ih => //; [exact: st_eqon | exact: st_concx |].
case: ifPn => _ //=.
by apply: (conc_eq _ (conc_F i ck')) => j; rewrite mem_rcons.
Qed.

Local Lemma iter_sweep_decomp m :
  let ki := iter m (fun k => steps k (iota 0 (size r))) (bottom g r) in
  let q := iter m (fround F dv (size r) sel) ([::], bottom g r) in
  [/\ eqon val ki q.2, concx val q.1 ki & conc q.1 q.2].
Proof.
elim: m => [|m [kk' ck ck']] /=; last exact: sweep_decomp.
by have cb := conc_bottom; split => //; exact: conc_concx.
Qed.

End sweep.

Let ready_undef i (p : pt) : ready eqs i p -> ~~ dflag r i p.1.
Proof. by case/andP. Qed.

(* the decomposition of the block state: on the trace of val, the rounds
   equal the abstract iteration for val and are concentrated on its pattern *)
Local Lemma iter_round_decomp val m :
  eqon val (iter m (round eqs) (bottom g r))
    (iter m (round_abs F (deps val) (size r)) ([::], bottom g r)).2 /\
  concx val (defd_iter val m) (iter m (round eqs) (bottom g r)).
Proof.
have [kk' ck _] := iter_sweep_decomp (val := val) (sel := fun _ _ => true)
  (measurable_ready eqs) (fun _ _ _ ir => ready_extends ir)
  ready_undef m.
by rewrite /= fround_pat_iter in ck.
Qed.

(* main results *)
Definition block_state : K := iter (size r) (round eqs) (bottom g r).

Definition cont : R.-sfker pt ~> @mtyp R t :=
  kprecomp (measurable_env r g) (execP e).

(* schedule independence: on the partial environments consistent with val,
   the block state is the chain along any schedule L valid under val *)
Theorem block_state_sched val L V : measurable V -> schedule val L ->
  block_state s (V `&` C val) = chain L s (V `&` C val).
Proof.
move=> mV /andP[vL pL]; have [eq1 _] := iter_round_decomp val (size r).
have VC : V `&` C val `<=` Cx val by move=> rho [_ /C_sub_Cx].
rewrite -(setIidl VC); apply: (eqon_trans eq1).
  exact: (iter_round_sched (eqon_refl val) (@eqon_trans val) conc_eq conc_F
    (@F_eqon val) (F_comm (@branch_updl val)) conc_bottom vL pL).
exact: measurableI mV (measurable_C val).
Qed.

(* "stop when a round defines nothing" and "size r rounds" coincide: on the
   trace of val, further rounds do not change the block state, since the
   pattern is stationary after size r rounds (iter_round_stat) *)
Theorem iter_round_block_state val m V : measurable V -> (size r <= m)%N ->
  iter m (round eqs) (bottom g r) s (V `&` Cx val) =
  block_state s (V `&` Cx val).
Proof.
move=> mV nm; have [e1 _] := iter_round_decomp val m.
have [e2 _] := iter_round_decomp val (size r).
by rewrite (e1 V mV) (e2 V mV) (iter_round_stat _ _ _ nm).
Qed.

(* the same after observing val and running the continuation *)
Theorem execP_letrec_sched val L U : measurable U -> schedule val L ->
  letin' (letin' block_state (observe val)) cont s U =
  letin' (letin' (chain L) (observe val)) cont s U.
Proof.
move=> mU sL; rewrite !letin'_observe_letin'//.
apply: eq_measure_integral => A mA AC.
by rewrite -(setIidl AC) (block_state_sched mA sL).
Qed.

(* two schedules valid under val give the same block conditioned on val *)
Corollary letrec_chain_agnostic val L L' U : measurable U ->
  schedule val L -> schedule val L' ->
  letin' (letin' (chain L) (observe val)) cont s U =
  letin' (letin' (chain L') (observe val)) cont s U.
Proof.
move=> mU sL sL'.
by rewrite -(execP_letrec_sched mU sL) (execP_letrec_sched mU sL').
Qed.

(* under the valuation val, the iteration on patterns defines every equation
   iff a schedule valid under val exists; the schedule may depend on val *)
Theorem letrec_solutionP val :
  reflect (exists L, schedule val L)
          (perm_eq (defd_iter val (size r)) (iota 0 (size r))).
Proof.
apply: (iffP (iter_round_fullP (deps val) (size r))) => [[L vL pL]|[L]].
  by exists L; rewrite /schedule vL.
by case/andP; exists L.
Qed.

(* on the partial environments consistent with val, the block state is
   concentrated on the pattern defd_iter val (size r) *)
Lemma block_state_pattern val :
  block_state s (~` [set rho | flags r (defd_iter val (size r)) rho] `&` C val)
  = 0.
Proof.
have [_ cc] := iter_round_decomp val (size r).
apply: (subset_measure0 _ _ _ cc); last by apply: setIS; exact: C_sub_Cx.
  exact: measurableI (measurableC (measurable_flags r _)) (measurable_C val).
exact: measurableI (measurableC (measurable_flags r _)) (measurable_Cx val).
Qed.

(* a partial environment consistent with a valuation that is not total has an
   undefined boolean variable of the block: its pattern is not full *)
Local Lemma C_notfull val : ~~ totval (bools r g) val ->
  C val `<=` ~` [set rho | flags r (iota 0 (size r)) rho].
Proof.
case/allPn => c cb /= vc rho /allP/(_ c cb)/eqP + fl; move: vc.
have /eqP cB : lookup Unit (r ++ g) c == Bool by rewrite -mem_bools.
rewrite /pointval cB eqxx /defined /=; case: (val c) => // _.
case: ifP => // /negbT; rewrite negb_or negbK => /andP[cr].
have ci : (index c (dom r) < size r)%N by rewrite -size_dom index_mem.
by rewrite /= fl// mem_iota ci.
Qed.

(* if every total valuation has a schedule valid under it, the block state is
   concentrated on the full pattern: each partial environment is in the trace
   of a total valuation (Cx_total), where every variable is defined
   (iter_round_decomp) *)
Local Lemma conc_block_state (L : valuation -> seq nat) :
  (forall val, totval (bools r g) val -> schedule val (L val)) ->
  conc (iota 0 (size r)) block_state.
Proof.
move=> hL; rewrite /conc; set N := ~` _.
have mN : measurable N by exact/measurableC/measurable_flags.
have NCx : N `<=` \big[setU/set0]_(val <- valuations (bools r g) |
    totval (bools r g) val) (N `&` Cx val).
  move=> rho Nrho; rewrite -bigcup_seq_cond.
  have [val vv [tv Cxv]] := Cx_total rho.
  by exists val => //=; rewrite vv.
apply/(negligibleP _ mN)/(negligibleS NCx).
apply: big_ind => [|A B|val tv]; [exact: negligible_set0|exact: negligibleU|].
have /andP[vL pL] := hL val tv.
have eD : defd_iter val (size r) =i iota 0 (size r) :=
  perm_mem (defd_iter_perm vL pL).
have [_ cD] := iter_round_decomp val (size r).
apply/negligibleP; first exact: measurableI mN (measurable_Cx val).
rewrite -cD /N; congr (_ (~` _ `&` _)).
by apply/seteqP; split => rho; apply: eq_flags => i; rewrite eD.
Qed.

(* a kernel concentrated on the full pattern gives no mass to the partial
   environments consistent with a valuation that is not total *)
Local Lemma letin'_observe_partial d (Z : measurableType d) k val
    (k' : R.-sfker pt ~> Z) U : measurable U ->
  conc (iota 0 (size r)) k -> ~~ totval (bools r g) val ->
  letin' (letin' k (observe val)) k' s U = 0.
Proof.
move=> mU ck ntv; rewrite letin'_observe_letin'//.
apply: null_set_integral; first exact: measurable_C.
  exact: measurable_funTS (measurable_kernel1 _ _ mU).
apply: (subset_measure0 (measurable_C val) _ (C_notfull ntv) ck).
exact/measurableC/measurable_flags.
Qed.

(* if each total valuation val has a schedule L val, the block is the sum of
   the chains along L val conditioned on val, followed by the continuation;
   the other valuations have no mass (letin'_observe_partial) *)
Theorem execP_letrec_sum (L : valuation -> seq nat) U : measurable U ->
  (forall val, totval (bools r g) val -> schedule val (L val)) ->
  execP (exp_letrec es e) s U =
  \sum_(val <- valuations (bools r g) | totval (bools r g) val)
    letin' (letin' (chain (L val)) (observe val)) cont s U.
Proof.
move=> mU hL; have full := conc_block_state hL.
rewrite execP_letrec -(observe_partition _ _ mU) [RHS]big_mkcond /=.
apply: eq_bigr => val _; case: ifPn => [tv|ntv]; last first.
  exact: letin'_observe_partial.
rewrite -(execP_letrec_sched mU (hL val tv)) !letin'_observe_letin'//.
have mk (k' : R.-sfker pt ~> @mtyp R t) :
    measurable_fun (C val) (fun rho => k' (rho, s) U).
  exact: measurable_funTS (measurable_kernel1 _ _ mU).
apply: ae_eq_integral => //; first exact: measurable_C.
exists (~` [set rho | flags r (iota 0 (size r)) rho]); split => //.
  exact/measurableC/measurable_flags.
by apply: subsetC => rho /= fl _; rewrite iteE cready_full.
Qed.

(* if a schedule L is valid under every valuation, the block is the chain
   along L followed by the continuation *)
Corollary execP_letrec_uniform L U : measurable U ->
  (forall val, schedule val L) ->
  execP (exp_letrec es e) s U = letin' (chain L) cont s U.
Proof.
move=> mU sL; have /andP[_ pL] := sL (fun=> None).
rewrite (execP_letrec_sum mU (fun val _ => sL val)).
rewrite -[RHS](observe_partition _ _ mU) [LHS]big_mkcond /=.
apply: eq_bigr => val _; case: ifPn => // ntv.
rewrite letin'_observe_partial//.
apply: (conc_eq _ (P_sched conc_F L conc_bottom)) => i.
by rewrite -/(rev _) mem_rev (perm_mem pL).
Qed.

End block.

(* the classical iterations: Kleene and Jacobi *)
Section classical.
Context {R : realType}.

(* the Kleene iteration from the zero kernel, the bottom of the measure order,
   stays at zero whatever the body *)
Lemma kleene_zero d1 d2 (X : measurableType d1) (Y : measurableType d2)
    (k : R.-sfker Y * X ~> Y) m x V :
  iter m (fun l => letin' l k) (kzero Y R : R.-sfker X ~> Y) x V = 0.
Proof.
elim: m V => [|m ih] V //=; rewrite letin'E.
by rewrite (eq_measure_integral mzero) ?integral_measure_zero// => A mA _;
  rewrite ih.
Qed.

Variables (g r : ctx) (t : typ).
Variables (es : forall n, @exp R P (r ++ g) (nth Unit (map snd r) n))
          (e : @exp R P (r ++ g) t).
Local Notation eqs := (fun i => exec_eqn (es i)).
Local Notation pt := (@mctx R (lifted r) * @mctx R g)%type.

(* a Jacobi round: the equations read the partial environment at the start of
   the round and write in a copy of it; an equation runs when the variables
   it reads are defined (fv_defined), even if its variable is defined *)
Definition jwrite i :
    R.-sfker (@mctx R (lifted r) * pt) ~> @mctx R (lifted r) :=
  ite (measurableT_comp (measurable_fv_defined eqs i) measurable_snd)
    (letin' (kprecomp measurable_snd (branch eqs i))
       (ret (measurable_updl' r i)))
    (ret measurable_fst).

Definition jrun : ptrans R g r :=
  foldl (fun k i => letin' k (jwrite i)) (ret measurable_fst) (iota 0 (size r)).

Definition jround (k : pstate R g r) :=
  letin' k jrun.

(* in jwrite i (w, p), p is the pair at the start of the round and w the
   copy *)
Local Lemma integral_jwrite_ready i (w : @mctx R (lifted r)) (p : pt)
    (h : @mctx R (lifted r) -> \bar R) :
  fv_defined eqs i p -> (forall z, 0 <= h z) -> measurable_fun setT h ->
  \int[jwrite i (w, p)]_z h z = \int[execP (es i) (env p)]_v h (updl r i v w).
Proof.
move=> ip h0 mh; rewrite /jwrite iteE /= ip integral_letin'// -branch_exec.
by apply: eq_integral => v _; rewrite retE integral_dirac// diracT mul1e.
Qed.

Local Lemma integral_jwrite_idle i (w : @mctx R (lifted r)) (p : pt)
    (h : @mctx R (lifted r) -> \bar R) :
  ~~ fv_defined eqs i p -> measurable_fun setT h ->
  \int[jwrite i (w, p)]_z h z = h w.
Proof.
move=> ip mh; rewrite /jwrite iteE /= (negbTE ip).
by rewrite retE integral_dirac// diracT mul1e.
Qed.

Local Lemma integral_jrun2 (p : pt) (h : @mctx R (lifted r) -> \bar R) :
  size r = 2%N -> (forall z, 0 <= h z) -> measurable_fun setT h ->
  \int[jrun p]_z h z = \int[jwrite 0 (p.1, p)]_w \int[jwrite 1 (w, p)]_z h z.
Proof.
by move=> r2 h0 mh; rewrite /jrun r2 /= integral_letin'// integral_letin'_retk.
Qed.

(* letrec_sem with m Jacobi rounds instead of size r rounds *)
Definition jacobi m : pval R g t :=
  letin' (iter m jround (bottom g r))
    (ite measurable_cready (cont e) fail').

End classical.

(* tools for the examples: mixtures *)
Section mixtures.
Context {R : realType}.
Implicit Types (g r : ctx).

(* letin' distributes over a mixture a * \d_y + b * \d_z, in integral form *)
Local Lemma integral_letin'_mix d d' d3 (X : measurableType d)
    (Y : measurableType d') (Z : measurableType d3) (k : R.-sfker X ~> Y)
    (l : R.-sfker Y * X ~> Z) x (a b : R) y z :
  (forall h, (forall u, 0 <= h u) -> measurable_fun setT h ->
    \int[k x]_u h u = a%:E * h y + b%:E * h z) ->
  forall h, (forall u, 0 <= h u) -> measurable_fun setT h ->
    \int[letin' k l x]_u h u =
    a%:E * \int[l (y, x)]_u h u + b%:E * \int[l (z, x)]_u h u.
Proof.
move=> kE h h0 mh; rewrite integral_letin'// kE//.
  by move=> u; exact: integral_ge0.
exact: measurable_int_kernel.
Qed.

(* run updates both partial environments of a mixture where the body is a
   Dirac measure *)
Local Lemma integral_run_mix g r
    (es : forall n, @exp R P (r ++ g) (nth Unit (map snd r) n))
    (k : pstate R g r) s i (a b : R) y z v w :
  (forall h, (forall u, 0 <= h u) -> measurable_fun setT h ->
    \int[k s]_u h u = a%:E * h y + b%:E * h z) ->
  execP (es i) (env (y, s)) = \d_v :> (_ -> \bar R) ->
  execP (es i) (env (z, s)) = \d_w :> (_ -> \bar R) ->
  forall h, (forall u, 0 <= h u) -> measurable_fun setT h ->
    \int[letin' k (run (fun j => exec_eqn (es j)) i) s]_u h u =
    a%:E * h (updl r i v y) + b%:E * h (updl r i w z).
Proof.
move=> kE yv zw h h0 mh; rewrite (integral_letin'_mix _ kE)//.
have rE p u : execP (es i) (env p) = \d_u :> (_ -> \bar R) ->
    \int[run (fun j => exec_eqn (es j)) i p]_x h x = h (updl r i u p.1).
  move=> pu; rewrite (eq_measure_integral \d_(updl r i u p.1)) => [A mA _|].
    by rewrite runE// branch_exec pu.
  by rewrite integral_dirac// diracT mul1e.
by rewrite (rE _ _ yv) (rE _ _ zw).
Qed.

End mixtures.

(* examples: correlated variables, cycles, a sampled boolean, Jacobi *)
Section example.
Context {R : realType}.
Local Open Scope string_scope.
Local Open Scope lang_scope.

(* side condition of integral_bernoulli_prob, closed by done *)
Let half01 : (0 <= (1 / 2 : R) <= 1)%R.
Proof. by rewrite div1r invr_ge0 invf_le1// ler0n ler1n. Qed.

Definition letrec_xy : @exp R P [::] _ :=
  [let rec "x" := return #{"y"} and "y" := Sample Bernoulli {1 / 2}:R in
   return (#{"x"}, #{"y"})].

Definition let_yx : @exp R P [::] _ :=
  [let "y" := Sample Bernoulli {1 / 2}:R in
   let "x" := return #{"y"} in
   return (#{"x"}, #{"y"})].

(* the bodies and the continuation of letrec_xy *)
Definition xy_es : forall n,
    @exp R P ([:: ("x", Bool); ("y", Bool)] ++ [::])%SEQ
      (nth Unit (map snd [:: ("x", Bool); ("y", Bool)]) n) :=
  eqs_cons "x" Bool (eqs_cons "y" Bool eqs_nil [Sample Bernoulli {1 / 2}:R])
    [return #{"y"}].

Definition xy_e : @exp R P ([:: ("x", Bool); ("y", Bool)] ++ [::])%SEQ _ :=
  [return (#{"x"}, #{"y"})].

Local Lemma letrec_xyE : letrec_xy = exp_letrec xy_es xy_e.
Proof. by []. Qed.

Lemma exec_letrec_xy U : measurable U ->
  execP letrec_xy tt U = execP let_yx tt U.
Proof.
(* y then x is a schedule valid under every valuation *)
move=> mU; rewrite letrec_xyE (execP_letrec_uniform _ _ (L := [:: 1; 0]%N))//.
rewrite /cont /xy_e execP_return kprecomp_ret; set mh := measurableT_comp _ _.
rewrite letin'_kret//.
have := measurableT_comp mh (pair2_measurable tt) measurableT mU.
rewrite setTI; set V := _ @^-1` U => mV.
rewrite /chain /sched letin'E integral_letin'_retk integral_run//.
  exact: measurable_kernel1.
rewrite branch_exec /let_yx execP_letin letin'E /= !execP_sample.
rewrite !execD_bernoulli !execD_real /=; apply: eq_integral => v _.
rewrite (runE _ _ _ mV) branch_exec /= execP_letin !execP_return letin'_retk//.
by rewrite /V !retE !diracE execD_pair !exp_var'E (execD_var_erefl "x")
  !(execD_var_erefl "y").
Qed.

Lemma exec_letrec_xyE U : measurable U -> execP letrec_xy tt U =
  (1 / 2)%:E * \d_(true, true) U + (1 / 2)%:E * \d_(false, false) U.
Proof.
move=> mU; rewrite exec_letrec_xy//.
rewrite /let_yx !execP_letin !execP_sample !execD_bernoulli !execP_return /=.
rewrite execD_pair !exp_var'E (execD_var_erefl "x") !(execD_var_erefl "y") /=.
rewrite !execD_real /= letin'E/= integral_bernoulli_prob//=.
by rewrite !letin'_retk//= onem1S.
Qed.

(* a cycle defines nothing: by call-by-value, the block is the zero measure,
   whether the continuation reads the variables of the cycle or not *)
Definition cyc_es : forall n,
    @exp R P ([:: ("x", Real); ("y", Real)] ++ [::])%SEQ
      (nth Unit (map snd [:: ("x", Real); ("y", Real)]) n) :=
  eqs_cons "x" Real (eqs_cons "y" Real eqs_nil [return #{"x"}])
    [return #{"y"}].

Definition cyc_read : @exp R P [::] _ :=
  [let rec "x" : Real := return #{"y"}
       and "y" : Real := return #{"x"} in
   return #{"x"}].

Definition cyc_unread : @exp R P [::] _ :=
  [let rec "x" : Real := return #{"y"}
       and "y" : Real := return #{"x"} in
   return {1}:R].

Lemma exec_cyc t (e : @exp R P ([:: ("x", Real); ("y", Real)] ++ [::])%SEQ t)
  U : execP (exp_letrec cyc_es e) tt U = 0.
Proof.
(* the block state is concentrated on the empty pattern, where the
   continuation does not run *)
pose N := ~` [set rho | @flags R [:: ("x", Real); ("y", Real)] [::] rho].
have N0 : block_state cyc_es tt N = 0.
  rewrite -(block_state_pattern cyc_es tt (fun=> None)); congr (_ _).
  have -> : defd_iter cyc_es (fun=> None) 2 = [::] by [].
  apply/seteqP; split => [rho Nr|rho []//]; split => //.
  by rewrite /consistent /bools /lookup /=; case: eqP.
rewrite execP_letrec /letrec_sem letin'E; set S := iter _ _ _.
set f := (fun y => ite _ _ _ (y, tt) U).
have -> : \int[S tt]_y f y = \int[S tt]_(y in N) f y.
  rewrite [RHS]integral_mkcond; apply: eq_integral => y _.
  rewrite patchE; case: ifPn => // /negP; rewrite inE => /contrapT fl.
  by rewrite /f iteE /cready /= (fl 0%N) // fail'E.
rewrite (eq_measure_integral mzero) ?integral_measure_zero// => B mB BN.
apply: (subset_measure0 mB _ BN N0).
exact/measurableC/measurable_flags.
Qed.

Lemma exec_cyc_read U : execP cyc_read tt U = 0.
Proof. exact: exec_cyc. Qed.

Lemma exec_cyc_unread U : execP cyc_unread tt U = 0.
Proof. exact: exec_cyc. Qed.

(* a boolean sampled in the block drives the schedule: y then x if c, x then
   y otherwise *)
Definition letrec_c : @exp R P [::] _ :=
  [let rec "c" := Sample Bernoulli {1 / 2}:R
       and "x" := if #{"c"} then return #{"y"} else return {1}:N
       and "y" := if #{"c"} then return {2}:N else return #{"x"} in
   return (#{"x"}, #{"y"})].

(* the same block as equation trees: c is sampled, then x and y are defined by
   conditionals on c, as in the paper (desugared to the per-variable bodies
   above) *)
Local Notation rc := [:: ("c", Bool); ("x", Nat); ("y", Nat)].

Definition letrec_c_eqs : @eqtree R rc [::] :=
  [eqs "c" := Sample Bernoulli {1 / 2}:R
   and if "c" then ("x" := return #{"y"} and "y" := return {2}:N)
       else ("x" := return {1}:N and "y" := return #{"x"})].

Lemma letrec_c_eqs_wf : eq_wf letrec_c_eqs.
Proof. by []. Qed.

Lemma letrec_c_eqs_desugar : letrec_c =
  [let rec {letrec_c_eqs} in return (#{"x"}, #{"y"})].
Proof.
rewrite /letrec_c; congr (exp_letrec _ _).
apply: functional_extensionality_dep => n; case: n => [|[|[|n]]]; try by [].
- by rewrite /eqs_cons /desugar /=; congr (@exp_if R P rc Nat _ _ _);
    exact: exp_var'E.
- by rewrite /eqs_cons /desugar /=; congr (@exp_if R P rc Nat _ _ _);
    exact: exp_var'E.
- by rewrite /eqs_cons /desugar /=; case: n.
Qed.

Lemma exec_letrec_cE U : measurable U -> execP letrec_c tt U =
  (1 / 2)%:E * \d_(2%N, 2%N) U + (1 / 2)%:E * \d_(1%N, 1%N) U.
Proof.
move=> mU.
have bE : bools [:: ("c", Bool); ("x", Nat); ("y", Nat)] [::] = [:: "c"].
  by rewrite /bools /lookup /= eqxx; case: eqP.
pose L (val : valuation) :=
  if val "c" == Some true then [:: 0; 2; 1]%N else [:: 0; 1; 2]%N.
rewrite (execP_letrec_sum _ _ mU (L := L)) => [val|]; rewrite bE /L.
  rewrite /totval /= andbT.
  by case vc: (val "c") => [[]|] // _;
    rewrite /schedule /= /ready_abs /deps_val /= vc.
rewrite !big_cons big_nil /= adde0 /chain /sched /foldl.
set es := eqs_cons "c" Bool _ _.
set r := [:: ("c", Bool); ("x", Nat); ("y", Nat)].
set K1 := letin' (bottom _ _) (run _ 0).
(* sampling c gives the mixture of the partial environments with c true and
   with c false *)
have K1E f : (forall rho, 0 <= f rho) -> measurable_fun setT f ->
    \int[K1 tt]_rho f rho =
    (1 / 2)%:E * f (updl r 0 true point) +
    (1 / 2)%:E * f (updl r 0 false point).
  move=> f0 mf; rewrite /K1 /bottom integral_letin'_retk integral_run//.
  rewrite branch_exec /es /= execP_sample execD_bernoulli execD_real /=.
  by rewrite integral_bernoulli_prob ?onem1S.
(* the bodies of x and y are Dirac measures; rho.1.2, rho.2.1.2 and
   rho.2.2.1.2 are the values of c, x and y at rho *)
have c1E (rho : @mctx R (lifted r)) :
    execP (es 1%N) (env (g := [::]) (rho, tt)) =
    \d_(if rho.1.2 then (rho.2.2.1.2 : nat) else 1%N) :> (_ -> \bar R).
  rewrite /es /= execP_if iteE !exp_var'E !execP_return.
  rewrite (execD_var_erefl "c") (execD_var_erefl "y") execD_nat /=.
  by case: (rho.1.2); rewrite retE.
have c2E (rho : @mctx R (lifted r)) :
    execP (es 2%N) (env (g := [::]) (rho, tt)) =
    \d_(if rho.1.2 then 2%N else rho.2.1.2) :> (_ -> \bar R).
  rewrite /es /= execP_if iteE !exp_var'E !execP_return.
  rewrite (execD_var_erefl "c") (execD_var_erefl "x") execD_nat /=.
  by case: (rho.1.2); rewrite retE.
(* the chains: y then x if c is true, x then y otherwise *)
have schedTE := integral_run_mix (integral_run_mix K1E (c2E _) (c2E _))
  (c1E _) (c1E _).
have schedFE := integral_run_mix (integral_run_mix K1E (c1E _) (c1E _))
  (c2E _) (c2E _).
set ct := cont _.
have mct := measurable_kernel1 ct tt mU.
rewrite !letin'E (integral_letin'_mix _ schedTE)//.
rewrite (integral_letin'_mix _ schedFE)//.
(* observe keeps the partial environment of each mixture where c agrees with
   the valuation *)
rewrite !(integral_observe _ _ mct) /consistent bE /pointval /= eqxx /=.
rewrite !mule0 adde0 add0e !kprecompE execP_return retE /= execD_pair.
by rewrite !exp_var'E (execD_var_erefl "x") (execD_var_erefl "y").
Qed.

(* the Jacobi iteration decorrelates x and y: after two rounds the pair is
   the product of two fair coins *)
Lemma jacobi_xy U : measurable U -> jacobi xy_es xy_e 2 tt U =
  (1 / 4)%:E * \d_(true, true) U + (1 / 4)%:E * \d_(true, false) U +
  (1 / 4)%:E * \d_(false, true) U + (1 / 4)%:E * \d_(false, false) U.
Proof.
move=> mU; rewrite /jacobi letin'E.
set f := (fun z => ite _ _ _ (z, tt) U).
have mf : measurable_fun setT f by exact: measurable_kernel1.
have fE (b1 b2 : bool) : f (true, b1, (true, b2, point)) = \d_(b1, b2) U.
  rewrite /f iteE /= kprecompE execP_return retE execD_pair !exp_var'E.
  by rewrite (execD_var_erefl "x") (execD_var_erefl "y").
rewrite [iter _ _ _]/= /jround integral_letin'//.
rewrite integral_letin'_retk; set G := (fun z => \int[jrun _ _]_y f y).
have G0 z : 0 <= G z by exact: integral_ge0.
have mG : measurable_fun setT G by exact: measurable_int_kernel.
(* second round (G), from y defined as b: x copies b, y is sampled again *)
have GE b : G (updl _ 1 b point) =
    (1 / 2)%:E * \d_(b, true) U + (1 / 2)%:E * \d_(b, false) U.
  rewrite /G integral_jrun2//; set H := (fun w => \int[jwrite _ 1 _]_z f z).
  have H0 w : 0 <= H w by exact: integral_ge0.
  have mH : measurable_fun setT H by exact: measurable_int_kernel.
  rewrite integral_jwrite_ready// [xy_es 0]/= execP_return retE.
  rewrite integral_dirac// diracT mul1e integral_jwrite_ready// [xy_es 1]/=.
  rewrite execP_sample execD_bernoulli execD_real /= integral_bernoulli_prob//.
  by rewrite exp_var'E (execD_var_erefl "y") /= !fE onem1S.
(* first round, from bottom: only y is ready *)
rewrite integral_jrun2//; set H := (fun w => \int[jwrite _ 1 _]_z G z).
have mH : measurable_fun setT H by exact: measurable_int_kernel.
rewrite integral_jwrite_idle// integral_jwrite_ready// [xy_es 1]/=.
rewrite execP_sample execD_bernoulli execD_real /= integral_bernoulli_prob//.
by rewrite !GE !muleDr// !muleA -!EFinM onem1S addeA mulf_div mulr1 -natrM.
Qed.

Lemma jacobi_xy_wrong :
  jacobi xy_es xy_e 2 tt [set (true, false)] !=
  execP letrec_xy tt [set (true, false)].
Proof.
have m1 : measurable ([set (true, false)] : set (@mtyp R (Pair Bool Bool))).
  rewrite (_ : [set _] = [set true] `*` [set false]); last exact: measurableX.
  by apply/seteqP; split => -[a b] /= [-> ->].
rewrite jacobi_xy// exec_letrec_xyE// !diracE !in_set1 /= !mule0 mule1.
by rewrite !(adde0, add0e) gt_eqF// lte_fin divr_gt0.
Qed.

End example.
