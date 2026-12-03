(* mathcomp analysis (c) 2025 Inria and AIST. License: CeCILL-C.              *)
From Stdlib Require Import String.
From mathcomp Require Import boot order ssralg ssrnum.
From mathcomp Require Import boolp classical_sets functions.
From mathcomp Require Import reals ereal measure measurable_realfun numfun
  lebesgue_integral kernel probability.
From mathcomp Require Import prob_lang lang_syntax_util lang_syntax.
From mathcomp Require Import letrec_semantics.

(**md**************************************************************************)
(* # Recursive blocks: confluence over evaluation strategies                  *)
(*                                                                            *)
(* A round of the block (round in lang_syntax.v) runs the equations 0, ...,   *)
(* size r - 1 in order, each one where it is ready. A strategy S selects,     *)
(* from the positions of the defined variables and the valuation of the       *)
(* booleans (pointval), the equations to run. A strategy round runs, in       *)
(* order, each equation that is selected by S and ready; with a singleton     *)
(* selection, the run follows any adaptive order of evaluation, one ready     *)
(* equation after the other. If S selects a ready equation whenever one is    *)
(* ready (progress), size r strategy rounds give the state of the block       *)
(* (strategy_block_state): every strategy defines the same variables, with    *)
(* the same distribution. The proof works on the trace of each valuation val, *)
(* where the strategy rounds follow the abstract sweeps filtered by the       *)
(* selection Ssel val of S (iter_sweep_decomp in letrec_semantics.v); the     *)
(* defined variables reached by two selections with progress are the same     *)
(* (fpat_perm), and the states then agree by sched_agnostic. Under val,       *)
(* readiness only depends on the valuation of the defined variables           *)
(* (deps_restr).                                                              *)
(* ```                                                                        *)
(* restr r g val defd == val on the booleans of g and on those of r at the    *)
(*                       positions in defd, None elsewhere                    *)
(*   flag_pattern rho == the positions of the defined variables of rho, in    *)
(*                       increasing order                                     *)
(* selected eqs S i p == equation i is ready at p and in S (flag_pattern p.1) *)
(*                       (pointval p)                                         *)
(*      sstep eqs S i == run eqs i at the pairs p where selected eqs S i p    *)
(*                       holds, the identity elsewhere                        *)
(*     sround eqs S k == the strategy round after the state k                 *)
(*     strategy eqs S == size r strategy rounds from bottom                   *)
(* ```                                                                        *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.

Local Open Scope classical_set_scope.

(* the valuation of a partial environment extended by val, with defined
   variables at the positions defd (pointval_restr) *)
Definition restr (r g : ctx) (val : valuation) (defd : seq nat) : valuation :=
  fun c => if (lookup Unit (r ++ g) c == Bool) &&
              ((c \notin dom r) || (index c (dom r) \in defd))
           then val c else None.

Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section strategy.
Context {R : realType}.
Variables (g r : ctx).
Variables (eqs : forall i, @eqn R (r ++ g) (nth Unit (map snd r) i)).
Variable S : seq nat -> valuation -> seq nat.
Local Notation pt := (@mctx R (lifted r) * @mctx R g)%type.

Definition flag_pattern (rho : @mctx R (lifted r)) : seq nat :=
  [seq j <- iota 0 (size r) | dflag r j rho].

Lemma measurable_flag_pattern (f : seq nat -> bool) :
  measurable_fun setT
    (fun rho : @mctx R (lifted r) => f (flag_pattern rho)).
Proof.
rewrite /flag_pattern; elim: (iota 0 (size r)) f => [|j L ih] f /=.
  exact: measurable_cst.
apply: (eq_measurable_fun (fun rho => if dflag r j rho
  then f (j :: [seq i <- L | dflag r i rho])
  else f [seq i <- L | dflag r i rho])); first by move=> rho _; case: ifP.
exact: measurable_fun_ifT (measurable_dflag r j) (ih (fun l => f (j :: l)))
  (ih f).
Qed.

Definition selected i (p : pt) : bool :=
  (i \in S (flag_pattern p.1) (pointval p)) && ready eqs i p.

Lemma measurable_selected i : measurable_fun setT (selected i).
Proof.
apply: measurable_and; last exact: measurable_ready.
apply: (@measurable_pointval R r g
  (fun val (p : pt) => i \in S (flag_pattern p.1) val)) => val.
exact: measurableT_comp (measurable_flag_pattern (fun l => i \in S l val))
  measurable_fst.
Qed.

Definition sstep i : ptrans R g r :=
  ite (measurable_selected i) (run eqs i) (ret measurable_fst).

Definition sround (k : pstate R g r) :=
  foldl (fun k i => letin' k (sstep i)) k (iota 0 (size r)).

Definition strategy : pstate R g r :=
  iter (size r) sround (bottom g r).

End strategy.

Section confluence.
Context {R : realType}.
Variables (g r : ctx).
Variables (es : forall n, @exp R P (r ++ g) (nth Unit (map snd r) n)).
Variable S : seq nat -> valuation -> seq nat.
Variable s : @mctx R g.

Local Notation eqs := (fun i => exec_eqn (es i)).
Local Notation deps := (deps_val eqs).
Local Notation n := (size r).
Local Notation K := (pstate R g r).
Local Notation pt := (@mctx R (lifted r) * @mctx R g)%type.
Local Notation extends := letrec_semantics.extends.
Local Notation C val :=
  [set rho : @mctx R (lifted r) | consistent val (rho, s)].
Local Notation eqon := (@letrec_semantics.eqon R g r s).
Local Notation conc := (@letrec_semantics.conc R g r s).
Implicit Types (rho : @mctx R (lifted r)) (k : K).

Let F k i : K := letin' k (run eqs i).

Let pat (defd : seq nat) := [seq j <- iota 0 n | j \in defd].

Local Lemma pointval_restr val defd rho :
  extends val (rho, s) -> flags r defd rho ->
  pointval (rho, s) = restr r g val defd.
Proof.
move=> /letrec_semantics.extendsP ex fl; apply/funext => c.
have dE : defined r c rho = (c \notin dom r) || (index c (dom r) \in defd).
  rewrite /defined; case: (boolP (c \in dom r)) => //= cr.
  by rewrite fl // -letrec_semantics.size_dom index_mem.
rewrite /restr -dE /pointval /=; case: ifPn => // cd.
by apply/esym/ex; rewrite /pointval cd.
Qed.

(* readiness at defd only depends on the valuation of the variables that defd
   defines *)
Local Lemma deps_restr val defd i :
  ready_abs (deps (restr r g val defd)) defd i = ready_abs (deps val) defd i.
Proof.
rewrite /ready_abs /deps_val /=; case G: (body_guard (es i)) => [c|//].
rewrite /rec_deps /= /restr (letrec_semantics.body_guard_bool G) eqxx /=.
by case: (c \in dom r) => //=; case: (index c _ \in defd).
Qed.

(* in a partial environment extended by val, with defined variables at the
   positions defd, the selection of S is the abstract one Ssel val *)
Local Definition Ssel val defd i := i \in S (pat defd) (restr r g val defd).

Local Lemma selected_fire val defd rho i : (i < n)%N ->
  extends val (rho, s) -> flags r defd rho ->
  selected eqs S i (rho, s) = fire (deps val) (Ssel val) defd i.
Proof.
move=> ir ex fl; rewrite /selected (letrec_semantics.ready_extends es ir ex fl).
rewrite (pointval_restr ex fl).
suff -> : flag_pattern rho = pat defd by [].
by apply: eq_in_filter => j; rewrite mem_iota => /fl.
Qed.

(* the strategy selects some ready equation whenever one is ready *)
Hypothesis S_progress : forall defd val,
  has (sready (deps val) defd) (iota 0 n) ->
  has (fun i => (i \in S defd val) && sready (deps val) defd i) (iota 0 n).

Local Lemma Ssel_progress val defd : {subset defd <= iota 0 n} ->
  has (sready (deps val) defd) (iota 0 n) ->
  has (fire (deps val) (Ssel val) defd) (iota 0 n).
Proof.
move=> sub h; have pE : pat defd =i defd.
  by move=> j; rewrite mem_filter andb_idr// => /sub.
have rE i : sready (deps (restr r g val defd)) (pat defd) i =
    sready (deps val) defd i.
  rewrite /sready pE; congr (_ && _).
  by rewrite /ready_abs (eq_all pE); exact: deps_restr.
have := S_progress (defd := pat defd) (val := restr r g val defd).
by rewrite (eq_has rE) h => /(_ isT); apply: sub_has => i; rewrite rE.
Qed.

Let ready_undef i (p : pt) : ready eqs i p -> ~~ dflag r i p.1.
Proof. by case/andP. Qed.

Let selected_undef i (p : pt) : selected eqs S i p -> ~~ dflag r i p.1.
Proof. by case/andP => _ /andP[]. Qed.

(* on the trace of val, the strategy state and the block state are the
   chains along the defined variables of their sweeps, which are
   permutations of each other *)
Local Lemma strategy_eqon val : eqon val (strategy eqs S) (block_state es).
Proof.
have [es1 _ _] := letrec_semantics.iter_sweep_decomp es (s := s) (val := val)
  (sel := Ssel val) (measurable_selected eqs S)
  (fun _ _ _ ir => selected_fire ir) selected_undef n.
have [eb1 _ _] := letrec_semantics.iter_sweep_decomp es (s := s) (val := val)
  (sel := fun _ _ => true) (measurable_ready eqs)
  (fun _ _ _ ir => letrec_semantics.ready_extends es ir) ready_undef n.
rewrite /= !fround_sched in es1 eb1.
apply: (letrec_semantics.eqon_trans es1).
apply: (letrec_semantics.eqon_trans _ (fun V mV => esym (eb1 V mV))).
apply: (sched_agnostic (E := eqon val) (P := conc) (F := F) (deps := deps val)
  (fun k V _ => erefl) (@letrec_semantics.eqon_trans R g r s val)
  (@letrec_semantics.conc_eq R g r s) (letrec_semantics.conc_F es (s := s))
  (letrec_semantics.F_eqon es (s := s) (val := val))
  (letrec_semantics.F_comm (@letrec_semantics.branch_updl R g r es s val))
  (letrec_semantics.conc_bottom r s)) => //.
- exact: fpat_uniq.
- by apply: fpat_perm => defd sub; [exact: Ssel_progress|exact: id].
- exact: fpat_valid.
- exact: fpat_valid.
Qed.

(* a state is the sum of its restrictions to the valuations of the booleans *)
Local Lemma state_partition k V : measurable V ->
  k s V = \sum_(val <- valuations (bools r g)) k s (V `&` C val).
Proof.
move=> mV; transitivity (\int[k s]_rho (\1_V rho)%:E).
  by rewrite integral_indic// setIT.
have mI : measurable_fun setT (fun rho => (\1_V rho : R)%:E).
  exact: (measurable_EFinP _ _).2 (measurable_indic mV).
have f0 rho : 0 <= (\1_V rho : R)%:E by rewrite lee_fin.
rewrite -(letrec_semantics.integral_partition s (k s) mI f0).
apply: eq_bigr => val _; rewrite integral_indic//.
exact: letrec_semantics.measurable_C.
Qed.

(* confluence: the strategy state is the block state *)
Theorem strategy_block_state V : measurable V ->
  strategy eqs S s V = block_state es s V.
Proof.
move=> mV; rewrite !state_partition//; apply: eq_bigr => val _.
have VC : V `&` C val `<=` [set rho | extends val (rho, s)].
  by move=> rho [_ /letrec_semantics.C_sub_Cx].
rewrite -(setIidl VC); apply: strategy_eqon.
exact: measurableI mV (letrec_semantics.measurable_C r s val).
Qed.

(* the semantics of the block, with the strategy state in place of the
   block state, for any continuation kernel ke *)
Corollary letrec_sem_strategy t (ke : pval R (r ++ g) t) U : measurable U ->
  letrec_sem eqs ke s U =
  letin' (strategy eqs S)
    (ite measurable_cready (kprecomp (measurable_env r g) ke) fail') s U.
Proof.
move=> mU; rewrite /letrec_sem !letin'E.
by apply: eq_measure_integral => A mA _; rewrite strategy_block_state.
Qed.

Corollary execP_letrec_strategy t (e : @exp R P (r ++ g) t) U : measurable U ->
  execP (exp_letrec es e) s U =
  letin' (strategy eqs S) (ite measurable_cready (cont e) fail') s U.
Proof. by move=> mU; rewrite execP_letrec; exact: letrec_sem_strategy. Qed.

End confluence.
