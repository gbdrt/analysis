(* mathcomp analysis (c) 2025 Inria and AIST. License: CeCILL-C.              *)
From Stdlib Require Import String PeanoNat.
From HB Require Import structures.
From mathcomp Require Import boot order ssralg ssrnum ssrint interval.
From mathcomp Require Import interval_inference ring_tactic.
From mathcomp Require Import arithmetic_tactic.
#[warning="-warn-library-file-internal-analysis"]
From mathcomp Require Import unstable.
From mathcomp Require Import boolp classical_sets functions cardinality fsbigop.
From mathcomp Require Import reals.
From mathcomp Require Import ereal topology normedtype sequences esum measure
  lebesgue_measure measurable_realfun numfun derive exp realfun
  lebesgue_integral kernel ftc probability trigo.
From mathcomp Require Import prob_lang lang_syntax_util.

(**md**************************************************************************)
(* # Syntax and Evaluation for a Probabilistic Programming Language           *)
(*                                                                            *)
(* Reference:                                                                 *)
(* - R. Saito, R. Affeldt. Experimenting with an Intrinsically-Typed          *)
(*   Probabilistic Programming Language in Coq using s-finite kernels in Coq. *)
(*   APLAS 2023                                                               *)
(*                                                                            *)
(* ```                                                                        *)
(*                 typ == syntax for types of data structures                 *)
(* measurable_of_typ t == the measurable type corresponding to type t         *)
(*                        It is of type {d & measurableType d}                *)
(*         mtyp_disp t == the display corresponding to type t                 *)
(*              mtyp t == the measurable type corresponding to type t         *)
(*                        It is of type measurableType (mtyp_disp t)          *)
(* measurable_of_seq s == the product space corresponding to the              *)
(*                        list s : seq typ                                    *)
(*                        It is of type {d & measurableType d}                *)
(*         acc_typ s n == function that access the nth element of s : seq typ *)
(*                        It is a function from projT2 (measurable_of_seq s)  *)
(*                        to projT2 (measurable_of_typ (nth Unit s n))        *)
(*                 ctx == type of context                                     *)
(*                     := seq (string * type)                                 *)
(*         mctx_disp g == the display corresponding to the context g          *)
(*              mctx g := the measurable type corresponding to the context g  *)
(*                        It is formed of nested pairings of measurable       *)
(*                        spaces. It is of type measurableType (mctx_disp g)  *)
(*                flag == a flag is either D (deterministic) or               *)
(*                        P (probabilistic)                                   *)
(*           exp f g t == syntax of expressions with flag f of type t         *)
(*                        context g                                           *)
(*          dval R g t == "deterministic value", i.e.,                        *)
(*                        function from mctx g to mtyp t                      *)
(*          pval R g t == "probabilistic value", i.e.,                        *)
(*                        s-finite kernel, from mctx g to mtyp t              *)
(*        e -D> f ; mf == the evaluation of the deterministic expression e    *)
(*                        leads to the deterministic value f                  *)
(*                        (mf is the proof that f is measurable)              *)
(*             e -P> k == the evaluation of the probabilistic function f      *)
(*                        leads to the probabilistic value k                  *)
(*             execD e == a dependent pair of a function corresponding to the *)
(*                        evaluation of e and a proof that this function is   *)
(*                        measurable                                          *)
(*             execP e == a s-finite kernel corresponding to the evaluation   *)
(*                        of the probabilistic expression e                   *)
(* ```                                                                        *)
(*                                                                            *)
(* ## Recursive blocks (mutual recursion)                                     *)
(*                                                                            *)
(* The semantics of a block `let rec x1 := e1 and ... and xn := en in e` is   *)
(* letrec_sem (eval_letrec, execP_letrec). Its states (pstate) are kernels    *)
(* mctx g ~> mctx (lifted r): for each ambient environment, a measure on      *)
(* partial environments of the block, where each variable is undefined or has *)
(* a value. It follows the rules of the paper (Figure 1): an equation x = e   *)
(* fires in a partial environment where x is undefined and the free variables *)
(* of e are defined; a conditional equation x = if c then e1 else e2, with c  *)
(* a variable, fires as x = e1 or x = e2 once c is defined, by the value of   *)
(* c. Its properties, in particular schedule independence                     *)
(* (execP_letrec_sched), are proved in letrec_semantics.v.                    *)
(*                                                                            *)
(* ```                                                                        *)
(*   exp_letrec es e == let rec x1 := e1 and ... and xn := en in e, with      *)
(*                      r := [:: (x1, t1); ...; (xn, tn)] (ti is inferred     *)
(*                      or annotated as xi : ti := ei), the bodies            *)
(*                      es i : exp P (r ++ g) (nth Unit (map snd r) i), and   *)
(*                      the continuation e : exp P (r ++ g) t                 *)
(*           eqs_nil == the empty block of equations                          *)
(* eqs_cons x t es e == the equation x : t := e followed by the block es      *)
(*   eqtree r g == equation trees, the surface syntax of the paper, over the  *)
(*                 block context r and the ambient context g:                 *)
(*                 eq_def x e (the leaf x := e, x a variable of r), eq_and    *)
(*                 E1 E2, and eq_if c H E1 E2 (if c then E1 else E2, c a      *)
(*                 variable, H : Bool = lookup Unit (r ++ g) c)               *)
(*   [eqs E] == the equation tree E in the syntax of the paper, e.g.          *)
(*              [eqs "c" := e and if "c" then ("x" := e1) else ("x" := e2)]   *)
(*    eq_wf E == E is well-formed: both branches of a conditional define the  *)
(*               same positions, and every position of r is defined exactly   *)
(*               once on each path                                            *)
(*  desugar E == the per-variable bodies of exp_letrec: the body of n is the  *)
(*               tree of ifs leading to the definitions of n (eq_body), a     *)
(*               placeholder if there is none (not so if E is well-formed,    *)
(*               eq_wf_body); exp_letrec (desugar E) e is the block           *)
(*               [let rec {E} in e]                                           *)
(* ```                                                                        *)
(*                                                                            *)
(* ```                                                                        *)
(*      guard_var e == Some c if the condition e is the variable c, None      *)
(*                     otherwise                                              *)
(*      free_vars e == the free variables of e                                *)
(*     body_guard e == Some c if the equation body e is a conditional         *)
(*                     if c then e1 else e2 with c a variable, None if e is   *)
(*                     plain                                                  *)
(* body_branch e b == the branch e1 (b = true) or e2 (b = false) of such a    *)
(*                     conditional, e itself if e is plain                    *)
(* ```                                                                        *)
(*                                                                            *)
(* ```                                                                        *)
(*        lifted r == the context r with each type t replaced by Pair Bool t  *)
(*                    An environment of lifted r is a partial environment of  *)
(*                    the block r: each variable has a flag (is it defined)   *)
(*                    and a value, a placeholder if the flag is false.        *)
(*    pstate R g r == the states of the fixpoint of a block: s-finite         *)
(*                    kernels from mctx g to mctx (lifted r)                  *)
(*    ptrans R g r == the transitions of the fixpoint: s-finite kernels       *)
(*                    from mctx (lifted r) * mctx g (a partial environment    *)
(*                    and an ambient environment) to mctx (lifted r)          *)
(* fillv r g rho s == the environment of r ++ g made of rho : mctx r and      *)
(*                    s : mctx g                                              *)
(*         isdef v == the flag of v : mtyp t if t is Pair Bool _, false       *)
(*                    otherwise                                               *)
(*   dflag r i rho == the flag of the variable at position i (is it           *)
(*                    defined) in rho : mctx (lifted r)                       *)
(*      vals r rho == the values of rho : mctx (lifted r), the flags dropped  *)
(*  updl r i v rho == rho with position i defined, with the value v           *)
(*                    (rho itself if size r <= i)                             *)
(*           env p == fillv (vals p.1) p.2, the environment of r ++ g read    *)
(*                    from p : mctx (lifted r) * mctx g, a partial            *)
(*                    environment of r and an ambient environment of g        *)
(*        tobool v == v : mtyp t as a boolean (false if t is not Bool)        *)
(*      bval g c s == the value of the boolean variable c in s : mctx g       *)
(*                    (false if c is not a boolean variable)                  *)
(* defined r c rho == c is not in r or its flag is set in                     *)
(*                    rho : mctx (lifted r)                                   *)
(* ```                                                                        *)
(*                                                                            *)
(* The equations of a block over r in the context g are a family eqs of       *)
(* semantic equations, eqs i : eqn R (r ++ g) (nth Unit (map snd r) i).       *)
(* ```                                                                        *)
(*            eqn R g t == semantic equations x = e, e of type t in context   *)
(*                         g: the guard eqn_guard (None for a plain           *)
(*                         equation) and, for each value b of the guard, the  *)
(*                         kernel eqn_ker b and the free variables eqn_fv b   *)
(*                         of the branch b                                    *)
(*          eqn_of e ks == the equation x = e, with the kernels ks of the     *)
(*                         branches of e                                      *)
(*           exec_eqn e == eqn_of e with the kernels execP of the branches    *)
(*         gval eqs i p == the value at p of the guard of the equation i      *)
(*                         (true if there is none)                            *)
(*   fv_defined eqs i p == the variables read by the equation i are defined   *)
(*                         at p: fv e for x = e; c, then fv e1 if c is true,  *)
(*                         fv e2 if c is false, for x = if c then e1 else e2  *)
(*        ready eqs i p == x_i is undefined at p and fv_defined eqs i p       *)
(*         gsel eqs i x == the value in x : mctx (r ++ g) of the guard of the *)
(*                         equation i (true if there is none)                 *)
(*            sel eqs i == the kernel of the branch of the equation i         *)
(*                         selected by gsel eqs i                             *)
(*         branch eqs i == sel eqs i at env p: the kernel mapping p to        *)
(*                         sel eqs i (env p)                                  *)
(*            run eqs i == the transition that, at p, runs branch eqs i and   *)
(*                         writes the result at position i of p.1             *)
(*           step eqs i == run eqs i at the pairs p where ready eqs i p       *)
(*                         holds, the identity elsewhere                      *)
(*          round eqs k == the steps of the equations 0, ..., size r - 1, in  *)
(*                         order, after the state k, each step seeing the     *)
(*                         effect of the earlier steps of the round           *)
(*           bottom g r == the constant state returning point : mctx          *)
(*                         (lifted r), the empty partial environment          *)
(*             cready p == every variable of the block is defined in p.1      *)
(* ```                                                                        *)
(*                                                                            *)
(* ```                                                                        *)
(* letrec_sem eqs ke == the semantics of a block with equations eqs and       *)
(*                      continuation ke: size r rounds from bottom, then ke   *)
(*                      in env p at the pairs p where cready p holds          *)
(*                      (call-by-value: every variable is defined), the zero  *)
(*                      measure elsewhere, e.g., on a genuine cycle           *)
(* ```                                                                        *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldTopology.Exports.

Reserved Notation "e -D> f ; mf" (at level 40).
Reserved Notation "e -P> k" (at level 40).

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Local Open Scope ereal_scope.

(* In this module, we use the lemma continuous_FTC2 to compute the value of
   integration of the indicator function over the interval [0, 1].
   We can use the lemma continuous_FTC2 because it requires continuity within
   [0, 1], which the indicator function satisfies.
   We also show that the indicator function is not continuous in [0, 1].
   This shows that the lemma continuous_FTC2 is * enough weak to be usable
   in practice. *)
Module integral_indicator_function.
Section integral_indicator_function.

Context {R : realType}.
Notation mu := lebesgue_measure.
Local Open Scope ereal_scope.
Implicit Types (f : R -> R) (a b : R).

Local Import set_interval.

Let uni := @indic R R `[0%R, 1%R]%classic.

Import MeasurableR.

Let integrable_uni : mu.-integrable setT (EFin \o uni).
Proof.
apply/integrableP; split.
  apply: measurableT_comp => //.
  exact: measurable_indic.
apply/abse_integralP => //.
  apply: measurableT_comp => //.
  exact: measurable_indic.
rewrite -ge0_fin_numE; first exact: abse_ge0.
rewrite abse_fin_num integral_indic// setIT.
by rewrite /= lebesgue_measure_itv ifT.
Qed.

Let cuni_within : {within `[0%R, 1%R], continuous uni}.
Proof.
apply/continuous_within_itvccP => //; split.
- move=> x x01.
  apply: (@near_cst_continuous R R 1%R).
  near=> z.
  rewrite /uni indic_restrict patchE ifT//.
  rewrite inE/=.
  apply: subset_itv_oo_cc.
  near: z.
  exact: near_in_itvoo.
- rewrite (_: uni 0 = 1%R).
    rewrite /uni indic_restrict patchE ifT//.
    by rewrite inE/= boundl_in_itv bnd_simp/=.
  apply: cvg_near_cst.
  near=> z.
  rewrite /uni indic_restrict patchE ifT// inE/= in_itv/=; apply/andP; split => //.
  near: z.
  exact: nbhs_right_le.
- rewrite (_:uni 1 = 1%R).
    rewrite /uni indic_restrict patchE ifT//.
    by rewrite inE/= boundr_in_itv bnd_simp/=.
  apply: cvg_near_cst.
  near=> z.
  rewrite /uni indic_restrict patchE ifT// inE/= in_itv/=; apply/andP; split => //.
  near: z.
  exact: nbhs_left_ge.
Unshelve. all: end_near. Qed.

Example cuni : ~ {in `[0%R, 1%R], continuous uni}.
Proof.
rewrite -existsNE/=.
exists 0%R.
rewrite not_implyE; split; first by rewrite boundl_in_itv/= bnd_simp.
move/left_right_continuousP.
apply/not_andP; left.
move/(@cvgrPdist_le _ R^o).
apply/existsNP.
exists 2%:R^-1%R.
rewrite not_implyE; split; first by rewrite invr_gt0.
move=> [e /= e0].
move/(_ (-(e / 2))%R).
apply/not_implyP; split.
  rewrite /= sub0r opprK ger0_norm; first by rewrite divr_ge0// ltW.
  rewrite -{1}(add0r e).
  exact: (midf_lt e0).2.
apply/not_implyP; split.
  rewrite oppr_lt0.
  exact: divr_gt0.
apply/negP; rewrite -ltNge.
rewrite /uni !indic_restrict !patchE.
rewrite ifT; first by rewrite inE/= boundl_in_itv/= bnd_simp.
rewrite ifF.
  apply: negbTE; apply/negP.
  rewrite inE/= in_itv/=.
  apply/negP; rewrite negb_and; apply/orP; left.
  by rewrite -ltNge oppr_lt0 divr_gt0.
rewrite /point/= {2}/1%R/= subr0.
rewrite ger0_norm//.
rewrite invf_lt1//.
rewrite {1}(_:1%R = 1%:R)//; apply: ltr_nat.
Qed.

Let dintuni : derivable_oo_LRcontinuous (@id R^o) 0 1.
Proof.
split.
- move=> x _.
  exact: derivable_id.
- exact: cvg_at_right_filter.
- exact: cvg_at_left_filter.
Qed.

Let intuni'uni : {in `]0%R, 1%R[, (@id R^o)^`() =1 uni}.
Proof.
move=> x x01.
rewrite derive1E derive_id.
rewrite /uni indic_restrict patchE ifT// inE/=.
exact: subset_itv_oo_cc.
Qed.

Lemma intuni1 : (\int[mu]_(x in `[0, 1]) uni x)%R = 1%R.
Proof.
rewrite [RHS](_:1%R = fine (1%:E))//; congr (fine _).
rewrite (continuous_FTC2 ltr01 cuni_within dintuni intuni'uni).
by rewrite sube0.
Qed.

End integral_indicator_function.
End integral_indicator_function.

(* TODO: move? *)
Lemma derivable_oo_bnd_id {R : numFieldType} (a b : R) :
  derivable_oo_LRcontinuous (@id R^o) a b.
Proof.
by split => //;
  [exact/cvg_at_right_filter/cvg_id|exact/cvg_at_left_filter/cvg_id].
Qed.

Lemma derivable_oo_bndN {R : realFieldType} (f : R -> R^o) a b :
  derivable_oo_LRcontinuous f (- a) (- b) ->
  derivable_oo_LRcontinuous (f \o -%R) b a.
Proof.
move=> [dF cFa cFb].
have oppK : (-%R \o -%R) = @id R by apply/funext => x/=; rewrite opprK.
split.
- move=> x xba; apply/derivable1_diffP.
  apply/(@differentiable_comp _ _ R^o _ -%R f x) => //.
  by apply/derivable1_diffP/dF; rewrite oppr_itvoo 2!opprK.
- by apply/cvg_at_rightNP; rewrite -compA oppK.
- by apply/cvg_at_leftNP; rewrite -compA oppK.
Qed.

Section continuous_withinN.
Import MeasurableR.

(* NB: not used *)
Lemma continuous_withinN {R : realType} (f : R -> R) a b : (a < b)%R ->
  {within `[(- b)%R, (- a)%R], continuous (f \o -%R)} ->
  {within `[a, b], continuous f}.
Proof.
move=> ab cf.
- apply/continuous_within_itvccP (* TODO: us [/\ ...] *) => //.
- split; rewrite -ltrN2 in ab.
  + move=> x xab.
    move/continuous_within_itvccP : cf => /(_ ab) [cf _ _].
    rewrite (_ : f = (f \o -%R) \o -%R).
      by apply/funext => y; rewrite /= opprK.
    apply: continuous_comp; first exact: opp_continuous.
    by apply: cf; rewrite -oppr_itvoo opprK.
  + move/continuous_within_itvccP : cf => /(_ ab) [_ _ cf].
    apply/cvg_at_rightNP.
    by rewrite /= opprK in cf.
  + move/continuous_within_itvccP : cf => /(_ ab) [_ cf _].
    apply/cvg_at_leftNP.
    by rewrite /= opprK in cf.
Qed.

End continuous_withinN.

Section integral_exprn.
Import MeasurableR.

Lemma integral_exprn {R : realType} n :
  fine (\int[lebesgue_measure]_(x in `[0%R, 1%R]) (x ^+ n)%:E) = n.+1%:R^-1%R :> R.
Proof.
pose F (x : R) : R^o := (n.+1%:R^-1 * x ^+ n.+1)%R.
have cX m : {in `[0%R, 1%R], continuous (fun x : R => x ^+ m)%R}.
  by move=> x x01; exact: exprn_continuous.
have cF0 : {for 0%R, continuous F}.
  apply: continuousM; first exact: cvg_cst.
  by apply: cX; rewrite /= in_itv/= lexx ler01.
have cF1 : {for 1%R, continuous F}.
  apply: continuousM; first exact: cvg_cst.
  by apply: cX; rewrite /= in_itv/= lexx ler01.
have dcF : derivable_oo_LRcontinuous F 0 1.
  split.
  - by move=> x x01; apply: derivableM => //; exact: exprn_derivable.
  - apply: continuous_cvg; first exact: mulrl_continuous.
    by apply/cvg_at_right_filter/cX; rewrite in_itv/= lexx ler01.
  - apply: continuous_cvg; first exact: mulrl_continuous.
    by apply/cvg_at_left_filter/cX; rewrite in_itv/= lexx ler01.
have dFE : {in `]0%R, 1%R[, F^`() =1 (fun x : R => x ^+ n : R)%R}.
  move=> x x01.
  rewrite derive1Ml; first exact: exprn_derivable.
  by rewrite derive1E exp_derive !mulrA mulVf// mulr1 mul1r.
rewrite (@continuous_FTC2 _ (fun x : R => x ^+ n)%R F)//.
  by apply: continuous_subspaceT; exact: exprn_continuous.
by rewrite /F/= expr1n expr0n/= mulr1 mulr0 subr0.
Qed.

End integral_exprn.

Local Open Scope ereal_scope.
Local Open Scope ring_scope.

Declare Scope lang_scope.
Delimit Scope lang_scope with P.

Section syntax_of_types.
Context {R : realType}.

Inductive typ :=
| Unit | Bool | Nat | Real
| Pair : typ -> typ -> typ
| Prob : typ -> typ.

HB.instance Definition _ := gen_eqMixin typ.

Import MeasurableR.

Fixpoint measurable_of_typ (t : typ) : {d & pmeasurableType d} :=
  match t with
  | Unit => existT pmeasurableType _ unit
  | Bool => existT pmeasurableType _ bool
  | Nat => existT pmeasurableType _ nat
  | Real => existT pmeasurableType _ R
  | Pair A B => existT pmeasurableType _
      (projT2 (measurable_of_typ A) * projT2 (measurable_of_typ B))%type
  | Prob A => existT pmeasurableType _ (pprobability (projT2 (measurable_of_typ A)) R)
  end.

Definition mtyp_disp t : measure_display := projT1 (measurable_of_typ t).

Definition mtyp t : measurableType (mtyp_disp t) :=
  projT2 (measurable_of_typ t).

Definition measurable_of_seq (l : seq typ) : {d & pmeasurableType d} :=
  iter_mprod (List.map measurable_of_typ l).

End syntax_of_types.
Arguments measurable_of_typ {R}.
Arguments mtyp {R}.
Arguments measurable_of_seq {R}.

Section accessor_functions.
Context {R : realType}.

(* NB: almost the same as acc (map (@measurable_of_typ R) s) n l,
   modulo commutativity of map and measurable_of_typ *)
Fixpoint acc_typ (s : seq typ) n :
  projT2 (@measurable_of_seq R s) ->
  projT2 (measurable_of_typ (nth Unit s n)) :=
  match s return
    projT2 (measurable_of_seq s) -> projT2 (measurable_of_typ (nth Unit s n))
  with
  | [::] => match n with | 0 => (fun=> tt) | m.+1 => (fun=> tt) end
  | a :: l => match n with
              | 0 => fst
              | m.+1 => fun H => @acc_typ l m H.2
              end
  end.

(*Definition acc_typ : forall (s : seq typ) n,
  projT2 (@measurable_of_seq R s) ->
  projT2 (@measurable_of_typ R (nth Unit s n)).
fix H 1.
intros s n x.
destruct s as [|s].
  destruct n as [|n].
    exact tt.
  exact tt.
destruct n as [|n].
  exact (fst x).
rewrite /=.
apply H.
exact: (snd x).
Show Proof.
Defined.*)

Lemma measurable_acc_typ (s : seq typ) n : measurable_fun setT (@acc_typ s n).
Proof.
elim: s n => //= h t ih [|m]; first exact: measurable_fst.
by apply: (measurableT_comp (ih _)); exact: measurable_snd.
Qed.

End accessor_functions.
Arguments acc_typ {R} s n.
Arguments measurable_acc_typ {R} s n.

Section context.
Variables (R : realType).
Definition ctx := seq (string * typ).

Definition mctx_disp (g : ctx) := projT1 (@measurable_of_seq R (map snd g)).

Definition mctx (g : ctx) : measurableType (mctx_disp g) :=
  projT2 (@measurable_of_seq R (map snd g)).

End context.
Arguments mctx {R}.

Section syntax_of_expressions.
Context {R : realType}.

Inductive flag := D | P.

(*
Section uniop.

Inductive uniop :=
| uniop_not
| uniop_neg | uniop_inv.

Definition type_of_uniop (u : uniop) : typ :=
match u with
| uniop_not => Bool
| uniop_neg => Real
| uniop_inv => Real
end.

Definition fun_of_uniop g (u : uniop) : (mctx g -> mtyp (type_of_uniop u)) ->
  @mctx R g -> @mtyp R (type_of_uniop u) :=
match u with
| uniop_not => (fun f x => f x && f x : mtyp Bool)
| uniop_neg => (fun f => (\- f)%R)
| uniop_inv => (fun f => (f ^-1)%R)
end.

Definition mfun_of_uniop g b
  (f : @mctx R g -> @mtyp R (type_of_uniop b)) (mf : measurable_fun setT f)
  measurable_fun [set: @mctx R g] (fun_of_uniop f).
destruct b.
exact: measurable_and mf1 mf2.
exact: measurable_or mf1 mf2.
exact: measurable_funD.
exact: measurable_funB.
exact: measurable_funM.
Defined.

End uniop.
*)

Section binop.

Inductive binop :=
| binop_and | binop_or
| binop_add | binop_minus | binop_mult.

Definition type_of_binop (b : binop) : typ :=
match b with
| binop_and => Bool
| binop_or => Bool
| binop_add => Real
| binop_minus => Real
| binop_mult => Real
end.

Definition fun_of_binop g (b : binop) : (mctx g -> mtyp (type_of_binop b)) ->
  (mctx g -> mtyp (type_of_binop b)) -> @mctx R g -> @mtyp R (type_of_binop b) :=
match b with
| binop_and => (fun f1 f2 x => f1 x && f2 x : mtyp Bool)
| binop_or => (fun f1 f2 x => f1 x || f2 x : mtyp Bool)
| binop_add => (fun f1 f2 => (f1 \+ f2)%R)
| binop_minus => (fun f1 f2 => (f1 \- f2)%R)
| binop_mult => (fun f1 f2 => (f1 \* f2)%R)
end.

Definition mfun_of_binop g b
  (f1 : @mctx R g -> @mtyp R (type_of_binop b)) (mf1 : measurable_fun setT f1)
  (f2 : @mctx R g -> @mtyp R (type_of_binop b)) (mf2 : measurable_fun setT f2) :
  measurable_fun [set: @mctx R g] (fun_of_binop f1 f2).
destruct b.
exact: measurable_and mf1 mf2.
exact: measurable_or mf1 mf2.
exact: measurable_funD.
exact: measurable_funB.
exact: measurable_funM.
Defined.

End binop.

(* TODO: rename, generalize? *)
Section relop.
Inductive relop :=
| relop_le | relop_lt | relop_eq .

Definition fun_of_relop g (r : relop) : (@mctx R g -> @mtyp R Nat) ->
  (mctx g -> mtyp Nat) -> @mctx R g -> @mtyp R Bool :=
match r with
| relop_le => (fun f1 f2 x => (f1 x <= f2 x)%N)
| relop_lt => (fun f1 f2 x => (f1 x < f2 x)%N)
| relop_eq => (fun f1 f2 x => (f1 x == f2 x)%N)
end.

Definition mfun_of_relop g r
  (f1 : @mctx R g -> @mtyp R Nat) (mf1 : measurable_fun setT f1)
  (f2 : @mctx R g -> @mtyp R Nat) (mf2 : measurable_fun setT f2) :
  measurable_fun [set: @mctx R g] (fun_of_relop r f1 f2).
destruct r.
exact: measurable_fun_leq.
exact: measurable_fun_ltn.
exact: measurable_fun_eqn.
Defined.

End relop.

Section relop_Real.
Inductive relop_real :=
| relop_real_le | relop_real_lt | relop_real_eq .

Definition fun_of_relop_real g (r : relop_real) : (@mctx R g -> @mtyp R Real) ->
  (mctx g -> mtyp Real) -> @mctx R g -> @mtyp R Bool :=
match r with
| relop_real_le => (fun f1 f2 x => (f1 x <= f2 x)%R)
| relop_real_lt => (fun f1 f2 x => (f1 x < f2 x)%R)
| relop_real_eq => (fun f1 f2 x => (f1 x == f2 x)%R)
end.

Definition mfun_of_relop_real g r
  (f1 : @mctx R g -> @mtyp R Real) (mf1 : measurable_fun setT f1)
  (f2 : @mctx R g -> @mtyp R Real) (mf2 : measurable_fun setT f2) :
  measurable_fun [set: @mctx R g] (fun_of_relop_real r f1 f2).
destruct r.
exact: measurable_fun_ler.
exact: measurable_fun_ltr.
exact: measurable_fun_eqr.
Defined.

End relop_Real.

Inductive exp : flag -> ctx -> typ -> Type :=
| exp_unit g : exp D g Unit
| exp_bool g : bool -> exp D g Bool
| exp_nat g : nat -> exp D g Nat
| exp_real g : R -> exp D g Real
| exp_pow g : exp D g Real -> nat -> exp D g Real
| exp_pow_real g : R (* base *) -> exp D g Real -> exp D g Real
| exp_bin (b : binop) g : exp D g (type_of_binop b) ->
    exp D g (type_of_binop b) -> exp D g (type_of_binop b)
| exp_rel (r : relop) g : exp D g Nat ->
    exp D g Nat -> exp D g Bool
| exp_rel_real (r : relop_real) g : exp D g Real ->
    exp D g Real -> exp D g Bool
| exp_pair g t1 t2 : exp D g t1 -> exp D g t2 -> exp D g (Pair t1 t2)
| exp_proj1 g t1 t2 : exp D g (Pair t1 t2) -> exp D g t1
| exp_proj2 g t1 t2 : exp D g (Pair t1 t2) -> exp D g t2
| exp_var g str t : t = lookup Unit g str -> exp D g t
| exp_bernoulli g : exp D g Real -> exp D g (Prob Bool)
| exp_binomial g (n : nat) : exp D g Real -> exp D g (Prob Nat)
| exp_uniform g (a b : R) (ab : (a < b)%R) : exp D g (Prob Real)
| exp_beta g (a b : nat) : exp D g (Prob Real)
| exp_poisson g : nat -> exp D g Real -> exp D g Real
| exp_normal g : exp D g Real -> forall (s : R), (s != 0)%R -> exp D g (Prob Real)
| exp_normalize g t : exp P g t -> exp D g (Prob t)
| exp_letin g t1 t2 str : exp P g t1 -> exp P ((str, t1) :: g) t2 ->
    exp P g t2
| exp_sample g t : exp D g (Prob t) -> exp P g t
| exp_score g : exp D g Real -> exp P g Unit
| exp_return g t : exp D g t -> exp P g t
| exp_if z g t : exp D g Bool -> exp z g t -> exp z g t -> exp z g t
| exp_weak z g h t x : exp z (g ++ h) t ->
  x.1 \notin dom (g ++ h) -> exp z (g ++ x :: h) t
| exp_letrec g (r : ctx) t
    (es : forall n, exp P (r ++ g) (nth Unit (map snd r) n))
    (e : exp P (r ++ g) t) : exp P g t.
Arguments exp_var {g} _ {t}.

Definition exp_var' (str : string) (t : typ) (g : find str t) :=
  @exp_var (untag (ctx_of g)) str t (ctx_prf g).
Arguments exp_var' str {t} g.

Lemma exp_var'E str t (f : find str t) H :
  exp_var' str f = exp_var str H :> (@exp _ _ _).
Proof. by rewrite /exp_var'; congr exp_var. Qed.

End syntax_of_expressions.
Arguments exp {R}.
Arguments exp_unit {R g}.
Arguments exp_bool {R g}.
Arguments exp_nat {R g}.
Arguments exp_real {R g}.
Arguments exp_pow {R g} &.
Arguments exp_pow_real {R g} &.
Arguments exp_bin {R} b {g} &.
Arguments exp_rel {R} r {g} &.
Arguments exp_rel_real {R} r {g} &.
Arguments exp_pair {R g} & {t1 t2}.
Arguments exp_var {R g} _ {t} & H.
Arguments exp_bernoulli {R g} &.
Arguments exp_binomial {R g} &.
Arguments exp_uniform {R g} &.
Arguments exp_beta {R g} &.
Arguments exp_poisson {R g}.
Arguments exp_normal {R g} &.
Arguments exp_normalize {R g _}.
Arguments exp_letin {R g} & {_ _}.
Arguments exp_sample {R g} & {t}.
Arguments exp_score {R g} &.
Arguments exp_return {R g} & {_}.
Arguments exp_if {R z g t} &.
Arguments exp_weak {R} z g h {t} x.
Arguments exp_letrec {R g r t} & es e.
Arguments exp_var' {R} str {t} g &.

(* a block of equations is a function from positions to bodies *)
Definition eqs_nil {R : realType} {g} n :
  @exp R P g (nth Unit (map snd ([::] : ctx)) n) :=
  (* nth recurses on n: matching on n makes the type reduce to Unit *)
  match n with 0 | _.+1 => exp_return exp_unit end.

Definition eqs_cons {R : realType} {g r : ctx} x t
    (rest : forall n, @exp R P g (nth Unit (map snd r) n)) (e : exp P g t) n :
  exp P g (nth Unit (map snd ((x, t) :: r)) n) :=
  if n is m.+1 then rest m else e.
Arguments eqs_cons {R g r} x t & rest e.

(* surface syntax of the paper for the equations of a block: equation trees,
   whose leaves are the bodies of the equations of exp_letrec *)
Section eqtrees.
Context {R : realType}.

Fixpoint default_D (t : typ) g : @exp R D g t :=
  match t with
  | Unit => exp_unit
  | Bool => exp_bool false
  | Nat => exp_nat 0
  | Real => exp_real 0%R
  | Pair t1 t2 => exp_pair (default_D t1 g) (default_D t2 g)
  | Prob t => exp_normalize (exp_return (default_D t g))
  end.

Inductive eqtree (r g : ctx) : Type :=
| eq_def (x : string) : @exp R P (r ++ g) (lookup Unit r x) -> eqtree r g
| eq_and : eqtree r g -> eqtree r g -> eqtree r g
| eq_if (c : string) : Bool = lookup Unit (r ++ g) c ->
    eqtree r g -> eqtree r g -> eqtree r g.
Arguments eq_def {r g} x.
Arguments eq_and {r g}.
Arguments eq_if {r g} c.

(* the positions (in r) defined on every path, if defined at most once on each
   path and by both branches of a conditional *)
Fixpoint eq_defs r g (E : eqtree r g) : option (seq nat) :=
  match E with
  | eq_def x _ => Some [:: index x (dom r)]
  | eq_and E1 E2 =>
      match eq_defs E1, eq_defs E2 with
      | Some d1, Some d2 =>
          if all (fun n => n \notin d2) d1 then Some (d1 ++ d2) else None
      | _, _ => None
      end
  | eq_if _ _ E1 E2 =>
      match eq_defs E1, eq_defs E2 with
      | Some d1, Some d2 => if perm_eq d1 d2 then Some d1 else None
      | _, _ => None
      end
  end.

(* well-formed: every variable of r is defined exactly once on each path *)
Definition eq_wf r g (E : eqtree r g) : bool :=
  if eq_defs E is Some d then perm_eq d (iota 0 (size r)) else false.

(* the body of position n: the tree of ifs leading to its definitions *)
Fixpoint eq_body r g (E : eqtree r g) n :
    option (exp P (r ++ g) (nth Unit (map snd r) n)) :=
  match E with
  | eq_def x e =>
      match Nat.eq_dec (index x (dom r)) n with
      | left h => Some (eq_rect (index x (dom r))
          (fun k => exp P (r ++ g) (nth Unit (map snd r) k)) e n h)
      | right _ => None
      end
  | eq_and E1 E2 => if eq_body E1 n is Some e then Some e else eq_body E2 n
  | eq_if c H E1 E2 =>
      match eq_body E1 n, eq_body E2 n with
      | Some e1, Some e2 => Some (exp_if (exp_var c H) e1 e2)
      | _, _ => None
      end
  end.

(* the per-variable bodies of exp_letrec; positions without a definition (none
   when E is well-formed, see eq_wf_body) get a placeholder body *)
Definition desugar r g (E : eqtree r g) n :
    exp P (r ++ g) (nth Unit (map snd r) n) :=
  if eq_body E n is Some e then e
  else exp_return (default_D (nth Unit (map snd r) n) (r ++ g)).

Lemma eq_defs_body r g (E : eqtree r g) d : eq_defs E = Some d ->
  forall n, (n \in d) = isSome (eq_body E n).
Proof.
elim: E d => [x e|E1 ih1 E2 ih2|c H E1 ih1 E2 ih2] d /=.
- case=> <- n; rewrite inE; case: (Nat.eq_dec _ n) => [h|h] /=.
    by apply/eqP; rewrite h.
  by apply/negbTE/eqP => nm; apply: h; rewrite nm.
- case d1E: (eq_defs E1) => [d1|] //; case d2E: (eq_defs E2) => [d2|] //.
  case: ifP => // _ [<-] n.
  by rewrite mem_cat (ih1 _ d1E) (ih2 _ d2E); case: (eq_body E1 n).
- case d1E: (eq_defs E1) => [d1|] //; case d2E: (eq_defs E2) => [d2|] //.
  case: ifP => // /perm_mem d12 [<-] n.
  have e12 := d12 n; rewrite (ih1 _ d1E) (ih2 _ d2E) in e12.
  by rewrite (ih1 _ d1E); case: (eq_body E1 n) e12; case: (eq_body E2 n).
Qed.

(* in a well-formed tree, every position of r has a definition *)
Lemma eq_wf_body r g (E : eqtree r g) n : eq_wf E -> (n < size r)%N ->
  isSome (eq_body E n).
Proof.
rewrite /eq_wf; case dE: (eq_defs E) => [d|] // /perm_mem dr nr.
by rewrite -(eq_defs_body dE) dr mem_iota.
Qed.

End eqtrees.
Arguments eq_def {R r g} x &.
Arguments eq_and {R r g} &.
Arguments eq_if {R r g} c &.

Declare Custom Entry expr.
Notation "[ e ]" := e (e custom expr at level 5) : lang_scope.
Notation "'TT'" := (exp_unit) (in custom expr at level 1) : lang_scope.
Notation "b ':B'" := (@exp_bool _ _ b%bool)
  (in custom expr at level 1) : lang_scope.
Notation "n ':N'" := (@exp_nat _ _ n%N)
  (in custom expr at level 1) : lang_scope.
Notation "r ':R'" := (@exp_real _ _ r%R)
  (in custom expr at level 1, format "r :R") : lang_scope.
Notation "e ^+ n" := (exp_pow e n)
  (in custom expr at level 1) : lang_scope.
Notation "e `^ r" := (exp_pow_real e r)
  (in custom expr at level 1) : lang_scope.
Notation "e1 && e2" := (exp_bin binop_and e1 e2)
  (in custom expr at level 2) : lang_scope.
Notation "e1 || e2" := (exp_bin binop_or e1 e2)
  (in custom expr at level 2) : lang_scope.
Notation "e1 + e2" := (exp_bin binop_add e1 e2)
  (in custom expr at level 3) : lang_scope.
Notation "e1 - e2" := (exp_bin binop_minus e1 e2)
  (in custom expr at level 3) : lang_scope.
Notation "e1 * e2" := (exp_bin binop_mult e1 e2)
  (in custom expr at level 2) : lang_scope.
Notation "e1 <= e2" := (exp_rel relop_le e1 e2)
  (in custom expr at level 2) : lang_scope.
Notation "e1 == e2" := (exp_rel relop_eq e1 e2)
  (in custom expr at level 4) : lang_scope.
Notation "e1 <=R e2" := (exp_rel_real relop_real_le e1 e2)
  (in custom expr at level 2) : lang_scope.
Notation "e1 ==R e2" := (exp_rel_real relop_real_eq e1 e2)
  (in custom expr at level 4) : lang_scope.
Notation "'return' e" := (@exp_return _ _ _ e)
  (in custom expr at level 7) : lang_scope.
(*Notation "% str" := (@exp_var _ _ str%string _ erefl)
  (in custom expr at level 1, format "% str") : lang_scope.*)
(* Notation "% str H" := (@exp_var _ _ str%string _ H)
  (in custom expr at level 1, format "% str H") : lang_scope. *)
Notation "# str" := (@exp_var' _ str%string _ _)
  (in custom expr at level 1, format "# str").
Notation "e :+ str" := (exp_weak _ [::] _ (str, _) e erefl)
  (in custom expr at level 1) : lang_scope.
Notation "( e1 , e2 )" := (exp_pair e1 e2)
  (in custom expr at level 1) : lang_scope.
Notation "\pi_1 e" := (exp_proj1 e)
  (in custom expr at level 1) : lang_scope.
Notation "\pi_2 e" := (exp_proj2 e)
  (in custom expr at level 1) : lang_scope.
Notation "'let' x ':=' e 'in' f" := (exp_letin x e f)
  (in custom expr at level 6,
   x constr,
   f custom expr at level 6,
   left associativity) : lang_scope.
Notation "{ c }" := c (in custom expr, c constr) : lang_scope.
Notation "x" := x
  (in custom expr at level 0, x ident) : lang_scope.
Notation "'Sample' e" := (exp_sample e)
  (in custom expr at level 6) : lang_scope.
Notation "'Score' e" := (exp_score e)
  (in custom expr at level 6) : lang_scope.
Notation "'Normalize' e" := (exp_normalize e)
  (in custom expr at level 0) : lang_scope.
Notation "'Bernoulli' p" := (exp_bernoulli p)
  (in custom expr at level 6) : lang_scope.
Notation "'Binomial' n k" := (exp_binomial n k)
  (in custom expr at level 6) : lang_scope.
Notation "'Uniform' a b ab" := (exp_uniform a b ab)
  (in custom expr at level 6) : lang_scope.
Notation "'Beta' a b" := (exp_beta a b)
  (in custom expr at level 6) : lang_scope.
Notation "'Normal' m s s0" := (exp_normal m s s0)
  (in custom expr at level 6) : lang_scope.
Notation "'if' e1 'then' e2 'else' e3" := (exp_if e1 e2 e3)
  (in custom expr at level 7) : lang_scope.
Notation "( e )" := e
  (in custom expr at level 1) : lang_scope.
(* equations x : t := e with an annotated type, or x := e with an inferred
   one; the inferred forms come last so that they are used for printing *)
Declare Custom Entry letrec_eqs.
Notation "'let' 'rec' es 'in' f" := (exp_letrec es f)
  (in custom expr at level 6,
   es custom letrec_eqs at level 0,
   f custom expr at level 6,
   left associativity) : lang_scope.
Notation "x ':' t ':=' e" := (eqs_cons x t eqs_nil e)
  (in custom letrec_eqs at level 0, x constr at level 0, t constr at level 0,
   e custom expr at level 200) : lang_scope.
Notation "x ':' t ':=' e 'and' es" := (eqs_cons x t es e)
  (in custom letrec_eqs at level 0, x constr at level 0, t constr at level 0,
   e custom expr at level 200, es custom letrec_eqs at level 0) : lang_scope.
Notation "x ':=' e" := (eqs_cons x _ eqs_nil e)
  (in custom letrec_eqs at level 0, x constr at level 0,
   e custom expr at level 200) : lang_scope.
Notation "x ':=' e 'and' es" := (eqs_cons x _ es e)
  (in custom letrec_eqs at level 0, x constr at level 0,
   e custom expr at level 200, es custom letrec_eqs at level 0) : lang_scope.

(* a block given by an equation tree E : eqtree r g, written [let rec {E} in e];
   the block context r cannot be inferred from E (a variable may be defined in
   several branches), it is given by the type of E *)
Notation "{ E }" := (desugar E)
  (in custom letrec_eqs at level 0, E constr) : lang_scope.

(* equation trees in the syntax of the paper *)
Declare Custom Entry eqtree.
Notation "[eqs E ]" := E
  (E custom eqtree at level 100, format "[eqs  E ]") : lang_scope.
Notation "x ':=' e" := (eq_def x e)
  (in custom eqtree at level 0, x constr at level 0,
   e custom expr at level 200) : lang_scope.
Notation "E1 'and' E2" := (eq_and E1 E2)
  (in custom eqtree at level 100, right associativity) : lang_scope.
Notation "'if' c 'then' E1 'else' E2" := (eq_if c erefl E1 E2)
  (in custom eqtree at level 0, c constr at level 0,
   E1 custom eqtree at level 0, E2 custom eqtree at level 0) : lang_scope.
Notation "( E )" := E (in custom eqtree at level 0, E at level 100)
  : lang_scope.

Section free_vars.
Context {R : realType}.

Definition guard_var g (e : @exp R D g Bool) : option string :=
  if e is exp_var _ c _ _ then Some c else None.

Fixpoint free_vars k g t (e : @exp R k g t) : seq string :=
  match e with
  | exp_unit _              => [::]
  | exp_bool _ _            => [::]
  | exp_nat _ _             => [::]
  | exp_real _ _            => [::]
  | exp_pow _ e _           => free_vars e
  | exp_pow_real _ _ e      => free_vars e
  | exp_bin _ _ e1 e2       => free_vars e1 ++ free_vars e2
  | exp_rel _ _ e1 e2       => free_vars e1 ++ free_vars e2
  | exp_rel_real _ _ e1 e2  => free_vars e1 ++ free_vars e2
  | exp_pair _ _ _ e1 e2    => free_vars e1 ++ free_vars e2
  | exp_proj1 _ _ _ e       => free_vars e
  | exp_proj2 _ _ _ e       => free_vars e
  | exp_var _ x _ _         => [:: x]
  | exp_bernoulli _ e       => free_vars e
  | exp_binomial _ _ e      => free_vars e
  | exp_uniform _ _ _ _     => [::]
  | exp_beta _ _ _          => [::]
  | exp_poisson _ _ e       => free_vars e
  | exp_normal _ e _ _      => free_vars e
  | exp_normalize _ _ e     => free_vars e
  | exp_letin _ _ _ x e1 e2 => free_vars e1 ++ [seq v <- free_vars e2 | v != x]
  | exp_sample _ _ e        => free_vars e
  | exp_score _ e           => free_vars e
  | exp_return _ _ e        => free_vars e
  | exp_if _ _ _ e1 e2 e3   => free_vars e1 ++ free_vars e2 ++ free_vars e3
  | exp_weak _ _ _ _ x e _  => [seq v <- free_vars e | v != x.1]
  | exp_letrec _ r _ es e   =>
      [seq v <- flatten [seq free_vars (es i) | i <- iota 0 (size r)]
                ++ free_vars e | v \notin dom r]
  end.

(* an equation body e is a conditional equation if it is
   if c then e2 else e3 with c a variable: its guard is c and its branches
   are e2 (b = true) and e3 (b = false); otherwise it is a plain equation,
   without a guard, both of whose branches are e itself *)
Definition body_guard k g t (e : @exp R k g t) : option string :=
  if e is exp_if _ _ _ e1 _ _ then guard_var e1 else None.

Definition body_branch k g t (e : @exp R k g t) (b : bool) : exp k g t :=
  match e with
  | exp_if _ _ _ e1 e2 e3 =>
      if guard_var e1 is Some _ then if b then e2 else e3 else exp_if e1 e2 e3
  | e => e
  end.

End free_vars.

Definition dval R g t := @mctx R g -> @mtyp R t.
Definition pval R g t := R.-sfker @mctx R g ~> @mtyp R t.

Section weak.
Context {R : realType}.
Implicit Types (g h : ctx) (x : string * typ).

Fixpoint mctx_strong g h x (f : @mctx R (g ++ x :: h)) : @mctx R (g ++ h) :=
  match g as g0 return mctx (g0 ++ x :: h) -> mctx (g0 ++ h) with
  | [::] => fun f0 : mctx ([::] ++ x :: h) => let (a, b) := f0 in (fun=> id) a b
  | a :: t => uncurry (fun a b => (a, @mctx_strong t h x b))
  end f.

Definition weak g h x t (f : dval R (g ++ h) t) : dval R (g ++ x :: h) t :=
  f \o @mctx_strong g h x.

Lemma measurable_fun_mctx_strong g h x :
  measurable_fun setT (@mctx_strong g h x).
Proof.
elim: g h x => [h x|x g ih h x0]; first exact: measurable_snd.
apply/measurable_fun_pairP; split.
- rewrite [X in measurable_fun _ X](_ : _ = fst)//.
  by apply/funext => -[].
- rewrite [X in measurable_fun _ X](_ : _ = @mctx_strong g h x0 \o snd).
    by apply/funext => -[].
  apply: measurableT_comp; last exact: measurable_snd.
  exact: ih.
Qed.

Lemma measurable_weak g h x t (f : dval R (g ++ h) t) :
  measurable_fun setT f -> measurable_fun setT (@weak g h x t f).
Proof.
move=> mf; apply: measurableT_comp; first exact: mf.
exact: measurable_fun_mctx_strong.
Qed.

Definition kweak g h x t (f : pval R (g ++ h) t)
    : @mctx R (g ++ x :: h) -> {measure set @mtyp R t -> \bar R} :=
  f \o @mctx_strong g h x.

Section kernel_weak.
Context g h x t (f : pval R (g ++ h) t).

Let mf U : measurable U -> measurable_fun setT (@kweak g h x t f ^~ U).
Proof.
move=> mU.
rewrite (_ : kweak _ ^~ U = f ^~ U \o @mctx_strong g h x)//.
apply: measurableT_comp => //; first exact: measurable_kernel.
exact: measurable_fun_mctx_strong.
Qed.

HB.instance Definition _ := isKernel.Build _ _ _ _ _ (@kweak g h x t f) mf.
End kernel_weak.

Section sfkernel_weak.
Context g h (x : string * typ) t (f : pval R (g ++ h) t).

Let sf : exists2 s : (R.-ker @mctx R (g ++ x :: h) ~> @mtyp R t)^nat,
  forall n, measure_fam_uub (s n) &
  forall z U, measurable U -> (@kweak g h x t f) z U = kseries s z U .
Proof.
have [s hs] := sfinite_kernel f.
exists (fun n => @kweak g h x t (s n)).
  by move=> n; have [M hM] := measure_uub (s n); exists M => x0; exact: hM.
by move=> z U mU; by rewrite /kweak/= hs.
Qed.

HB.instance Definition _ :=
  isSFiniteKernel_subdef.Build _ _ _ _ _ (@kweak g h x t f) sf.

End sfkernel_weak.

Section fkernel_weak.
Context g h x t (f : R.-fker @mctx R (g ++ h) ~> @mtyp R t).

Let uub : measure_fam_uub (@kweak g h x t f).
Proof. by have [M hM] := measure_uub f; exists M => x0; exact: hM. Qed.

HB.instance Definition _ := @Kernel_isFinite.Build _ _ _ _ _
  (@kweak g h x t f) uub.
End fkernel_weak.

End weak.
Arguments weak {R} g h x {t}.
Arguments measurable_weak {R} g h x {t}.
Arguments kweak {R} g h x {t}.

Section normal_kernel.
Variable R : realType.
Variables s : R.
Hypothesis s0 : s != 0.
Local Open Scope ring_scope.
Notation mu := lebesgue_measure.

Lemma bij_shift x : bijective (id \+ @cst R R x).
Proof.
apply: (@Bijective _ _ _ (id \- cst x)).
- by move=> z;rewrite /=addrK.
- by move=> z; rewrite /= subrK.
Qed.

Lemma shift_ocitv (x a b : R) :
  (shift x) @` `]a, b]%classic = `]a + x, b + x]%classic.
Proof.
rewrite eqEsubset; split => r/=.
  move=> [r' + <-].
  rewrite in_itv/=; move/andP => [ar' r'b].
  by rewrite in_itv/=; apply/andP; split; rewrite ?lerD2 ?ltrD2.
rewrite in_itv/=; move/andP => [axr rbx].
exists (r - x); last by rewrite subrK.
rewrite in_itv/=; apply/andP; split.
- by rewrite ltrBrDr.
- by rewrite lerBlDr.
Qed.

Lemma shift_preimage (x : R) U : (shift x) @^-1` U = (shift (- x)) @` U.
Proof.
rewrite eqEsubset; split => r.
  rewrite /= => Urx.
  by exists (r + x) => //; rewrite addrK.
by move=> [z Uz <-]/=; rewrite subrK.
Qed.

Import MeasurableR.

Lemma pushforward_shift_itv (mu : measure R R) (a b x : R) :
  pushforward mu (fun z => z + x) `]a, b] =
  mu `]a - x, b - x]%classic.
Proof.
rewrite /pushforward.
rewrite shift_preimage.
by rewrite shift_ocitv.
Qed.

Lemma pushforward_shift_measurable (mu : measure R R) (x : R)
    (U : set R) :
  pushforward mu (fun z => z + x) U = mu ((center x) @` U).
Proof.
by rewrite /pushforward shift_preimage.
Qed.

(* TODO: move to master *)
Lemma measurable_normal_prob2 :
  measurable_fun setT (normal_prob ^~ s : R -> pprobability _ _).
Proof.
apply: (@measurability _ _ _ _ _ _
  (@pset _ _ _ : set_system (pprobability _ R))) => //.
move=>_  -[_ [r r01] [Ys mYs <-]]  <-.
apply: emeasurable_fun_infty_o => //=.
under [X in _ _ X]eq_fun.
  move=> x.
  rewrite -(@fineK _ (normal_prob x s Ys)).
    rewrite ge0_fin_numE => //.
    apply: (@le_lt_trans _ _ (normal_prob x s setT)).
      by rewrite le_measure ?inE.
    exact: (le_lt_trans (probability_le1 _ _) (ltey _)).
  over.
rewrite -/(measurable_fun _ _) {r r01}.
apply/measurable_EFinP; apply: continuous_measurable_fun.
exact: normal_prob_continuous.
Qed.

End normal_kernel.

(* partial environments of recursive blocks *)
Definition lifted (r : ctx) : ctx := [seq (p.1, Pair Bool p.2) | p <- r].

(* states of the fixpoint of a block: for each ambient environment, a measure
   over partial environments *)
Definition pstate R g r := R.-sfker @mctx R g ~> @mctx R (lifted r).

(* transitions of the fixpoint: from a partial environment and an ambient
   environment to the next partial environment *)
Definition ptrans R g r :=
  R.-sfker (@mctx R (lifted r) * @mctx R g) ~> @mctx R (lifted r).

Section lifted_env.
Context {R : realType}.
Implicit Types (r g : ctx) (c : string).
Local Notation pt r g := (@mctx R (lifted r) * @mctx R g)%type.

Fixpoint fillv r g : @mctx R r -> @mctx R g -> @mctx R (r ++ g) :=
  if r is _ :: r' then fun rho sigma => (rho.1, fillv rho.2 sigma)
  else fun=> id.

Lemma measurable_fillv r g :
  measurable_fun setT (fun p : @mctx R r * @mctx R g => fillv p.1 p.2).
Proof.
elim: r => [|a r ih] /=; first exact: measurable_snd.
apply: measurable_fun_pair.
  exact: (measurableT_comp measurable_fst measurable_fst).
exact: (measurableT_comp ih (measurable_fun_pair
  (measurableT_comp measurable_snd measurable_fst) measurable_snd)).
Qed.

Definition isdef (t : typ) : @mtyp R t -> bool :=
  if t is Pair Bool _ then fst else fun=> false.

Let measurable_isdef d (X : measurableType d) t (f : X -> @mtyp R t) :
  measurable_fun setT f -> measurable_fun setT (fun x => isdef (f x)).
Proof.
case: t f => [| | | |[]|] *;
  by [exact: measurable_cst | exact: (measurableT_comp measurable_fst)].
Qed.

Definition dflag r i (rho : @mctx R (lifted r)) : bool :=
  isdef (acc_typ (map snd (lifted r)) i rho).

Lemma measurable_dflag r i : measurable_fun setT (@dflag r i).
Proof. exact: (measurable_isdef (measurable_acc_typ _ _)). Qed.

Lemma dflag_point r i : @dflag r i point = false.
Proof. by elim: r i => [|a r ih] [|i] //=; exact: ih. Qed.

Fixpoint vals r : @mctx R (lifted r) -> @mctx R r :=
  if r is _ :: r' then fun rho => (rho.1.2, vals rho.2) else fun=> point.

Lemma measurable_vals r : measurable_fun setT (@vals r).
Proof.
elim: r => [|a r ih] /=; first exact: measurable_cst.
exact: (measurable_fun_pair (measurableT_comp measurable_snd measurable_fst)
  (measurableT_comp ih measurable_snd)).
Qed.

Fixpoint updl r i : @mtyp R (nth Unit (map snd r) i) ->
    @mctx R (lifted r) -> @mctx R (lifted r) :=
  if r is _ :: r' then
    if i is j.+1 then fun v rho => (rho.1, @updl r' j v rho.2)
    else fun v rho => ((true, v), rho.2)
  else fun=> id.

Lemma measurable_updl r i : measurable_fun setT
  (fun p : @mtyp R (nth Unit (map snd r) i) * @mctx R (lifted r) =>
   updl p.1 p.2).
Proof.
elim: r i => [i|a r ih [|i]] /=; first exact: measurable_snd.
  exact: (measurable_fun_pair (measurable_fun_pair (measurable_cst true)
    measurable_fst) (measurableT_comp measurable_snd measurable_snd)).
apply: (measurable_fun_pair (measurableT_comp measurable_fst measurable_snd)).
exact: (measurableT_comp (ih i) (measurable_fun_pair measurable_fst
  (measurableT_comp measurable_snd measurable_snd))).
Qed.

Lemma measurable_updl' r i d (Y : measurableType d) : measurable_fun setT
  (fun q : @mtyp R (nth Unit (map snd r) i) * (@mctx R (lifted r) * Y) =>
   updl q.1 q.2.1).
Proof.
exact: (measurableT_comp (@measurable_updl r i) (measurable_fun_pair
  measurable_fst (measurableT_comp measurable_fst measurable_snd))).
Qed.

Definition env r g (p : pt r g) : @mctx R (r ++ g) :=
  fillv (vals p.1) p.2.

Lemma measurable_env r g : measurable_fun setT (@env r g).
Proof.
exact: (measurableT_comp (@measurable_fillv r g) (measurable_fun_pair
  (measurableT_comp (@measurable_vals r) measurable_fst) measurable_snd)).
Qed.

Definition tobool (t : typ) : @mtyp R t -> bool :=
  if t is Bool then id else fun=> false.

Let measurable_tobool d (X : measurableType d) t (f : X -> @mtyp R t) :
  measurable_fun setT f -> measurable_fun setT (fun x => tobool (f x)).
Proof. by case: t f => //= f _; exact: measurable_cst. Qed.

Definition bval g c (s : @mctx R g) : bool :=
  tobool (acc_typ (map snd g) (index c (dom g)) s).

Lemma measurable_bval g c : measurable_fun setT (@bval g c).
Proof. exact: (measurable_tobool (measurable_acc_typ _ _)). Qed.

Definition defined r c (rho : @mctx R (lifted r)) : bool :=
  (c \notin dom r) || dflag (index c (dom r)) rho.

Lemma measurable_defined r c : measurable_fun setT (@defined r c).
Proof.
rewrite /defined; case: (c \notin dom r); first exact: measurable_cst.
exact: measurable_dflag.
Qed.

End lifted_env.
Arguments fillv {R} r g.
Arguments measurable_fillv {R} r g.
Arguments dflag {R} r i.
Arguments measurable_dflag {R} r i.
Arguments vals {R} r.
Arguments measurable_vals {R} r.
Arguments updl {R} r i.
Arguments measurable_updl {R} r i.
Arguments measurable_updl' {R} r i {d Y}.
Arguments env {R r g}.
Arguments measurable_env {R} r g.
Arguments bval {R} g c.
Arguments measurable_bval {R} g c.
Arguments defined {R} r c.
Arguments measurable_defined {R} r c.

(* the semantic equations of a block: an equation x = e in the context g,
   with e of type t, has the guard of e and, for each value b of the guard,
   the kernel and the free variables of the branch b of e *)
Record eqn (R : realType) (g : ctx) (t : typ) := Eqn {
  eqn_guard : option string ;
  eqn_ker : bool -> pval R g t ;
  eqn_fv : bool -> seq string }.
Arguments Eqn {R g t}.

(* the equation x = e, with the kernels ks of the branches of e *)
Definition eqn_of {R : realType} g t (e : @exp R P g t)
    (ks : bool -> pval R g t) : eqn R g t :=
  Eqn (body_guard e) ks (fun b => free_vars (body_branch e b)).

Section letrec_semantics.
Context {R : realType}.
Variables (g r : ctx) (t : typ).
Variables (eqs : forall i, eqn R (r ++ g) (nth Unit (map snd r) i))
          (ke : pval R (r ++ g) t).
Local Notation pt := (@mctx R (lifted r) * @mctx R g)%type.

Lemma measurable_all_dflag L :
  measurable_fun setT (fun p : pt => all (dflag r ^~ p.1) L).
Proof.
elim: L => [|j L ih]; first exact: measurable_cst.
exact: (measurable_and
  (measurableT_comp (measurable_dflag r j) measurable_fst) ih).
Qed.

Let measurable_all_defined L :
  measurable_fun setT (fun p : pt => all (defined r ^~ p.1) L).
Proof.
elim: L => [|c L ih]; first exact: measurable_cst.
exact: (measurable_and
  (measurableT_comp (measurable_defined r c) measurable_fst) ih).
Qed.

(* the value of the guard of equation i at p (true if there is none) *)
Definition gval i (p : pt) : bool :=
  if eqn_guard (eqs i) is Some c then bval (r ++ g) c (env p) else true.

Lemma measurable_gval i : measurable_fun setT (gval i).
Proof.
rewrite /gval; case: (eqn_guard _) => [c|]; last exact: measurable_cst.
exact: measurableT_comp (measurable_bval _ c) (measurable_env r g).
Qed.

(* the variables read by equation i are defined at p: fv e for x = e, c and
   fv e1 (c true) or fv e2 (c false) for x = if c then e1 else e2 *)
Definition fv_defined i (p : pt) : bool :=
  if eqn_guard (eqs i) is Some c then
    defined r c p.1 &&
    all (defined r ^~ p.1) (eqn_fv (eqs i) (bval (r ++ g) c (env p)))
  else all (defined r ^~ p.1) (eqn_fv (eqs i) true).

Lemma measurable_fv_defined i : measurable_fun setT (fv_defined i).
Proof.
rewrite /fv_defined; case: (eqn_guard _) => [c|]; last first.
  exact: measurable_all_defined.
apply: measurable_and.
  exact: measurableT_comp (measurable_defined r c) measurable_fst.
apply: (eq_measurable_fun (fun p => if bval (r ++ g) c (env p)
  then all (defined r ^~ p.1) (eqn_fv (eqs i) true)
  else all (defined r ^~ p.1) (eqn_fv (eqs i) false))).
  by move=> p _; case: bval.
exact: measurable_fun_ifT
  (measurableT_comp (measurable_bval _ c) (measurable_env r g))
  (measurable_all_defined _) (measurable_all_defined _).
Qed.

Definition ready i (p : pt) : bool := ~~ dflag r i p.1 && fv_defined i p.

Lemma measurable_ready i : measurable_fun setT (ready i).
Proof.
exact: (measurable_and (measurable_neg
  (measurableT_comp (measurable_dflag r i) measurable_fst))
  (measurable_fv_defined i)).
Qed.

(* the value of the guard of equation i in a full environment x (true if there
   is none); sel i runs the branch it selects, branch i runs sel i in env p *)
Definition gsel i (x : @mctx R (r ++ g)) : bool :=
  if eqn_guard (eqs i) is Some c then bval (r ++ g) c x else true.

Lemma measurable_gsel i : measurable_fun setT (gsel i).
Proof.
rewrite /gsel; case: (eqn_guard _) => [c|]; last exact: measurable_cst.
exact: measurable_bval.
Qed.

Definition sel i : pval R (r ++ g) (nth Unit (map snd r) i) :=
  ite (measurable_gsel i) (eqn_ker (eqs i) true) (eqn_ker (eqs i) false).

Definition branch i := kprecomp (measurable_env r g) (sel i).

Definition run i : ptrans R g r :=
  letin' (branch i) (ret (measurable_updl' r i)).

Definition step i : ptrans R g r :=
  ite (measurable_ready i) (run i) (ret measurable_fst).

Definition round (k : pstate R g r) :=
  foldl (fun k i => letin' k (step i)) k (iota 0 (size r)).

Definition bottom : pstate R g r :=
  ret (measurable_cst point).

Definition cready (p : pt) : bool := all (dflag r ^~ p.1) (iota 0 (size r)).

Lemma measurable_cready : measurable_fun setT cready.
Proof. exact: measurable_all_dflag. Qed.

(* the iteration is stationary after size r rounds: a round defines a
   variable in each partial environment where an equation is ready; the
   continuation runs where every variable is defined (call-by-value) *)
Definition letrec_sem : pval R g t :=
  letin' (iter (size r) round bottom)
    (ite measurable_cready (kprecomp (measurable_env r g) ke) fail').

End letrec_semantics.
Arguments measurable_all_dflag {R g r}.
Arguments cready {R g r}.
Arguments measurable_cready {R g r}.

Section eval.
Context {R : realType}.
Implicit Type (g : ctx) (str : string).
Local Open Scope lang_scope.
Import MeasurableR.

Inductive evalD : forall g t, exp D g t ->
  forall f : dval R g t, measurable_fun setT f -> Prop :=
| eval_unit g : ([TT] : exp D g _) -D> cst tt ; ktt

| eval_bool g b : ([b:B] : exp D g _) -D> cst b ; kb b

| eval_nat g n : ([n:N] : exp D g _) -D> cst n; kn n

| eval_real g r : ([r:R] : exp D g _) -D> cst r ; kr r

| eval_pow g n (e : exp D g _) f mf : e -D> f ; mf ->
  [e ^+ {n}] -D> (fun x => (f x ^+ n)%R) ; (measurable_funX n mf)

| eval_pow_real g (e : exp D g _) r f mf : e -D> f ; mf ->
  [{r} `^ e] -D> (fun x => (r `^ (f x))%R) ; measurableT_comp (measurable_powRr r) mf

| eval_bin g bop (e1 : exp D g _) f1 mf1 e2 f2 mf2 :
  e1 -D> f1 ; mf1 -> e2 -D> f2 ; mf2 ->
  exp_bin bop e1 e2 -D> fun_of_binop f1 f2 ; mfun_of_binop mf1 mf2

| eval_rel g rop (e1 : exp D g _) f1 mf1 e2 f2 mf2 :
  e1 -D> f1 ; mf1 -> e2 -D> f2 ; mf2 ->
  exp_rel rop e1 e2 -D> fun_of_relop rop f1 f2 ; mfun_of_relop rop mf1 mf2

| eval_rel_real g rop (e1 : exp D g _) f1 mf1 e2 f2 mf2 :
  e1 -D> f1 ; mf1 -> e2 -D> f2 ; mf2 ->
  exp_rel_real rop e1 e2 -D> fun_of_relop_real rop f1 f2 ; mfun_of_relop_real rop mf1 mf2

| eval_pair g t1 (e1 : exp D g t1) f1 mf1 t2 (e2 : exp D g t2) f2 mf2 :
  e1 -D> f1 ; mf1 -> e2 -D> f2 ; mf2 ->
  [(e1, e2)] -D> fun x => (f1 x, f2 x) ; measurable_fun_pair mf1 mf2

| eval_proj1 g t1 t2 (e : exp D g (Pair t1 t2)) f mf :
  e -D> f ; mf ->
  [\pi_1 e] -D> fst \o f ; measurableT_comp measurable_fst mf

| eval_proj2 g t1 t2 (e : exp D g (Pair t1 t2)) f mf :
  e -D> f ; mf ->
  [\pi_2 e] -D> snd \o f ; measurableT_comp measurable_snd mf

(* | eval_var g str : let i := index str (dom g) in
  [% str] -D> acc_typ (map snd g) i ; measurable_acc_typ (map snd g) i *)

| eval_var g x H : let i := index x (dom g) in
  exp_var x H -D> acc_typ (map snd g) i ; measurable_acc_typ (map snd g) i

| eval_bernoulli g e r mr :
  e -D> r ; mr -> (exp_bernoulli e : exp D g _) -D> bernoulli_prob \o r ;
                  measurableT_comp measurable_bernoulli_prob mr

| eval_binomial g n e r mr :
  e -D> r ; mr -> ([Binomial n e] : exp _ g _) -D> binomial_prob n \o r ;
                   measurableT_comp (measurable_binomial_prob n) mr

| eval_uniform g (a b : R) (ab : (a < b)%R) :
  ([Uniform a b ab] : exp D g _) -D> cst (uniform_prob ab) ;
                                       measurable_cst _

| eval_beta g (a b : nat) :
  ([Beta a b] : exp D g _) -D> cst (beta_prob a b) ; measurable_cst _

| eval_poisson g n (e : exp D g _) f mf :
  e -D> f ; mf ->
  exp_poisson n e -D> poisson_pmf ^~ n \o f ;
                      measurableT_comp (measurable_poisson_pmf n measurableT) mf

| eval_normal g s (s0 : (s != 0)%R) (e : exp D g _) r mr :
  e -D> r ; mr ->
  ([Normal e s s0] : exp D g _) -D> (fun x => @normal_prob _ (r x) s) ;
 measurableT_comp (measurable_normal_prob2 s0) mr

| eval_normalize g t (e : exp P g t) k :
  e -P> k ->
  [Normalize e] -D> normalize_pt k ; measurable_normalize_pt k

| evalD_if g t e f mf (e1 : exp D g t) f1 mf1 e2 f2 mf2 :
  e -D> f ; mf -> e1 -D> f1 ; mf1 -> e2 -D> f2 ; mf2 ->
  [if e then e1 else e2] -D> fun x => if f x then f1 x else f2 x ;
                             measurable_fun_ifT mf mf1 mf2

| evalD_weak g h t e x (H : x.1 \notin dom (g ++ h)) f mf :
  e -D> f ; mf ->
  (exp_weak _ g h x e H : exp _ _ t) -D> weak g h x f ;
                                         measurable_weak g h x f mf

where "e -D> v ; mv" := (@evalD _ _ e v mv)

with evalP : forall g t, exp P g t -> pval R g t -> Prop :=

| eval_letin g t1 t2 str (e1 : exp _ g t1) (e2 : exp _ _ t2) k1 k2 :
  e1 -P> k1 -> e2 -P> k2 ->
  [let str := e1 in e2] -P> letin' k1 k2

| eval_sample g t (e : exp _ _ (Prob t))
    (p : mctx g -> pprobability (mtyp t) R) mp :
  e -D> p ; mp -> [Sample e] -P> sample p mp

| eval_score g (e : exp _ g _) f mf :
  e -D> f ; mf -> [Score e] -P> kscore mf

| eval_return g t (e : exp D g t) f mf :
  e -D> f ; mf -> [return e] -P> ret mf

| evalP_if g t e f mf (e1 : exp P g t) k1 e2 k2 :
  e -D> f ; mf -> e1 -P> k1 -> e2 -P> k2 ->
  [if e then e1 else e2] -P> ite mf k1 k2

| evalP_weak g h t (e : exp P (g ++ h) t) x
    (H : x.1 \notin dom (g ++ h)) f :
  e -P> f ->
  exp_weak _ g h x e H -P> kweak g h x f

| eval_letrec g r t (es : forall n, exp P (r ++ g) (nth Unit (map snd r) n))
    (e : exp P (r ++ g) t)
    (ks : forall n, bool -> pval R (r ++ g) (nth Unit (map snd r) n)) ke :
  (forall n b, body_branch (es n) b -P> ks n b) -> e -P> ke ->
  exp_letrec es e -P> letrec_sem (fun n => eqn_of (es n) (ks n)) ke

where "e -P> v" := (@evalP _ _ e v).

End eval.

Notation "e -D> v ; mv" := (@evalD _ _ _ e v mv) : lang_scope.
Notation "e -P> v" := (@evalP _ _ _ e v) : lang_scope.

Scheme evalD_mut_ind := Induction for evalD Sort Prop
with evalP_mut_ind := Induction for evalP Sort Prop.

(* properties of the evaluation relation *)
Section eval_prop.
Variables (R : realType).
Local Open Scope lang_scope.

Lemma evalD_uniq g t (e : exp D g t) (u v : dval R g t) mu mv :
  e -D> u ; mu -> e -D> v ; mv -> u = v.
Proof.
move=> hu.
apply: (@evalD_mut_ind R
  (fun g t (e : exp D g t) f mf (h1 : e -D> f; mf) =>
    forall v mv, e -D> v; mv -> f = v)
  (fun g t (e : exp P g t) u (h1 : e -P> u) =>
    forall v, e -P> v -> u = v)); last exact: hu.
all: (rewrite {g t e u v mu mv hu}).
- move=> g {}v {}mv.
  inversion 1; subst g0.
  by inj_ex H3.
- move=> g b {}v {}mv.
  inversion 1; subst g0 b0.
  by inj_ex H3.
- move=> g n {}v {}mv.
  inversion 1; subst g0 n0.
  by inj_ex H3.
- move=> g r {}v {}mv.
  inversion 1; subst g0 r0.
  by inj_ex H3.
- move=> g n e f mf ev IH {}v {}mv.
  inversion 1; subst g0 n0.
  inj_ex H4; subst v.
  inj_ex H0; subst e0.
  by move: H3 => /IH <-.
- move=> g e r f mf ev IH {}v {}mv.
  inversion 1; subst g0 r0.
  inj_ex H4; subst v.
  inj_ex H2; subst e0.
  by move: H3 => /IH <-.
- move=> g bop e1 f1 mf1 e2 f2 mf2 ev1 IH1 ev2 IH2 {}v {}mv.
  inversion 1; subst g0 bop0.
  inj_ex H10; subst v.
  inj_ex H5; subst e1.
  inj_ex H6; subst e5.
  by move: H4 H11 => /IH1 <- /IH2 <-.
- move=> g rop e1 f1 mf1 e2 f2 mf2 ev1 IH1 ev2 IH2 {}v {}mv.
  inversion 1; subst g0 rop0.
  inj_ex H5; subst v.
  inj_ex H1; subst e1.
  inj_ex H3; subst e3.
  by move: H6 H7 => /IH1 <- /IH2 <-.
- move=> g rop e1 f1 mf1 e2 f2 mf2 ev1 IH1 ev2 IH2 {}v {}mv.
  inversion 1; subst g0 rop0.
  inj_ex H5; subst v.
  inj_ex H1; subst e1.
  inj_ex H3; subst e3.
  by move: H6 H7 => /IH1 <- /IH2 <-.
- move=> g t1 e1 f1 mf1 t2 e2 f2 mf2 ev1 IH1 ev2 IH2 {}v {}mv.
  simple inversion 1 => //; subst g0.
  case: H3 => ? ?; subst t0 t3.
  inj_ex H4; case: H4 => He1 He2.
  inj_ex He1; subst e0.
  inj_ex He2; subst e3.
  inj_ex H5; subst v.
  by move=> /IH1 <- /IH2 <-.
- move=> g t1 t2 e f mf H ih v mv.
  inversion 1; subst g0 t3 t0.
  inj_ex H11; subst v.
  clear H9.
  inj_ex H7; subst e1.
  by rewrite (ih _ _ H4).
- move=> g t1 t2 e f mf H ih v mv.
  inversion 1; subst g0 t3 t0.
  inj_ex H11; subst v.
  clear H9.
  inj_ex H7; subst e1.
  by rewrite (ih _ _ H4).
- move=> g str H n {}v {}mv.
  inversion 1; subst g0.
  inj_ex H9; rewrite -H9.
  by inj_ex H10.
- move=> g e r mr ev IH {}v {}mv.
  inversion 1; subst g0.
  inj_ex H0; subst e0.
  inj_ex H3; subst v.
  by rewrite (IH _ _ H4).
- move=> g n e f mf ev IH {}v {}mv.
  inversion 1; subst g0 n0.
  inj_ex H2; subst e0.
  inj_ex H4; subst v.
  by rewrite (IH _ _ H5).
- move=> g a b ab {}v {}mv.
  inversion 1; subst g0 a0 b0.
  inj_ex H4; subst v.
  by have -> : ab = ab1.
- (* TODO: beta *) move=> g a b {}v {}mv.
  inversion 1; subst g0 a0 b0.
  by inj_ex H4; subst v.
- move=> g t e k mk ev IH {}v {}mv.
  inversion 1; subst g0 t.
  inj_ex H2; subst e0.
  inj_ex H4; subst v.
  by rewrite (IH _ _ H3).
- move=> g s s0 e r mr ev IH {}v {}mv.
  inversion 1; subst g0 s1.
  inj_ex H0; subst e0.
  inj_ex H3; subst v.
  by rewrite (IH _ _ H5).
- move=> g t e k ev IH f mf.
  inversion 1; subst g0 t0.
  inj_ex H2; subst e0.
  inj_ex H4; subst f.
  inj_ex H5; subst mf.
  by rewrite (IH _ H3).
- move=> g t e f mf e1 f1 mf1 e2 f2 mf2 ev ih ev1 ih1 ev2 ih2 v m.
  inversion 1; subst g0 t0.
  inj_ex H2; subst e0.
  inj_ex H6; subst e5.
  inj_ex H7; subst e6.
  inj_ex H9; subst v.
  clear H11.
  have ? := ih1 _ _ H12; subst f6.
  have ? := ih2 _ _ H13; subst f7.
  by rewrite (ih _ _ H5).
- move=> g h t e  x H f mf ef ih {}v {}mv.
  inversion 1; subst t0 g0 h0 x0.
  inj_ex H12; subst e1.
  inj_ex H14; subst v.
  clear H16.
  by rewrite (ih _ _ H5).
- move=> g t1 t2 x e1 e2 k1 k2 ev1 IH1 ev2 IH2 k.
  inversion 1; subst g0 t0 t3 x.
  inj_ex H7; subst k.
  inj_ex H6; subst e5.
  inj_ex H5; subst e4.
  by rewrite (IH1 _ H4) (IH2 _ H8).
- move=> g t e p mp ev IH k.
  inversion 1; subst g0.
  inj_ex H5; subst t0.
  inj_ex H5; subst e1.
  inj_ex H7; subst k.
  have ? := IH _ _ H3; subst p1.
  by have -> : mp = mp1 by [].
- move=> g e f mf ev IH k.
  inversion 1; subst g0.
  inj_ex H0; subst e0.
  inj_ex H4; subst k.
  have ? := IH _ _ H2; subst f1.
  by have -> : mf = mf0 by [].
- move=> g t e0 f mf ev IH k.
  inversion 1; subst g0 t0.
  inj_ex H5; subst e1.
  inj_ex H7; subst k.
  have ? := IH _ _ H3; subst f1.
  by have -> : mf = mf1 by [].
- move=> g t e f mf e1 k1 e2 k2 ev ih ev1 ih1 ev2 ih2 k.
  inversion 1; subst g0 t0.
  inj_ex H0; subst e0.
  inj_ex H1; subst e3.
  inj_ex H5; subst k.
  inj_ex H2; subst e4.
  have ? := ih _ _ H6; subst f1.
  have -> : mf = mf0 by [].
  by rewrite (ih1 _ H7) (ih2 _ H8).
- move=> g h t e x xgh k ek ih.
  inversion 1; subst x0 g0 h0 t0.
  inj_ex H13; rewrite -H13.
  inj_ex H11; subst e1.
  by rewrite (ih _ H4).
- move=> g r t es e ks ke _ IHs _ IHe v.
  inversion 1; subst g0 t0.
  inj_ex H6; subst v.
  inj_ex H1; subst es1.
  inj_ex H5; subst e1.
  rewrite (IHe _ H7); congr letrec_sem.
  apply: functional_extensionality_dep => n; congr eqn_of.
  by apply: funext => b; exact: IHs.
Qed.

Lemma evalP_uniq g t (e : exp P g t) (u v : pval R g t) :
  e -P> u -> e -P> v -> u = v.
Proof.
move=> eu.
apply: (@evalP_mut_ind R
  (fun g t (e : exp D g t) f mf (h : e -D> f; mf) =>
    forall v mv, e -D> v; mv -> f = v)
  (fun g t (e : exp P g t) u (h : e -P> u) =>
    forall v, e -P> v -> u = v)); last exact: eu.
all: rewrite {g t e u v eu}.
- move=> g {}v {}mv.
  inversion 1; subst g0.
  by inj_ex H3.
- move=> g b {}v {}mv.
  inversion 1; subst g0 b0.
  by inj_ex H3.
- move=> g n {}v {}mv.
  inversion 1; subst g0 n0.
  by inj_ex H3.
- move=> g r {}v {}mv.
  inversion 1; subst g0 r0.
  by inj_ex H3.
- move=> g n e f mf ev IH {}v {}mv.
  inversion 1; subst g0 n0.
  inj_ex H4; subst v.
  inj_ex H0; subst e0.
  by move: H3 => /IH <-.
- move=> g e b f mf ev IH {}v {}mv.
  inversion 1; subst g0 r.
  inj_ex H4; subst v.
  inj_ex H2; subst e0.
  by move: H3 => /IH <-.
- move=> g bop e1 f1 mf1 e2 f2 mf2 ev1 IH1 ev2 IH2 {}v {}mv.
  inversion 1; subst g0 bop0.
  inj_ex H10; subst v.
  inj_ex H5; subst e1.
  inj_ex H6; subst e5.
  by move: H4 H11 => /IH1 <- /IH2 <-.
- move=> g rop e1 f1 mf1 e2 f2 mf2 ev1 IH1 ev2 IH2 {}v {}mv.
  inversion 1; subst g0 rop0.
  inj_ex H5; subst v.
  inj_ex H1; subst e1.
  inj_ex H3; subst e3.
  by move: H6 H7 => /IH1 <- /IH2 <-.
- move=> g rop e1 f1 mf1 e2 f2 mf2 ev1 IH1 ev2 IH2 {}v {}mv.
  inversion 1; subst g0 rop0.
  inj_ex H5; subst v.
  inj_ex H1; subst e1.
  inj_ex H3; subst e3.
  by move: H6 H7 => /IH1 <- /IH2 <-.
- move=> g t1 e1 f1 mf1 t2 e2 f2 mf2 ev1 IH1 ev2 IH2 {}v {}mv.
  simple inversion 1 => //; subst g0.
  case: H3 => ? ?; subst t0 t3.
  inj_ex H4; case: H4 => He1 He2.
  inj_ex He1; subst e0.
  inj_ex He2; subst e3.
  inj_ex H5; subst v.
  move=> e1f0 e2f3.
  by rewrite (IH1 _ _ e1f0) (IH2 _ _ e2f3).
- move=> g t1 t2 e f mf H ih v mv.
  inversion 1; subst g0 t3 t0.
  inj_ex H11; subst v.
  clear H9.
  inj_ex H7; subst e1.
  by rewrite (ih _ _ H4).
- move=> g t1 t2 e f mf H ih v mv.
  inversion 1; subst g0 t3 t0.
  inj_ex H11; subst v.
  clear H9.
  inj_ex H7; subst e1.
  by rewrite (ih _ _ H4).
- move=> g str H n {}v {}mv.
  inversion 1; subst g0.
  inj_ex H9; rewrite -H9.
  by inj_ex H10.
- move=> g e r mr ev IH {}v {}mv.
  inversion 1; subst g0.
  inj_ex H0; subst e0.
  inj_ex H3; subst v.
  by rewrite (IH _ _ H4).
- move=> g n e f mf ev IH {}v {}mv.
  inversion 1; subst g0 n0.
  inj_ex H2; subst e0.
  inj_ex H4; subst v.
  by rewrite (IH _ _ H5).
- move=> g a b ab {}v {}mv.
  inversion 1; subst g0 a0 b0.
  inj_ex H4; subst v.
  by have -> : ab = ab1.
- (* TODO: beta case*) move=> g a b {}v {}mv.
  inversion 1; subst g0 a0 b0.
  by inj_ex H4; subst v.
- move=> g n e f mf ev IH {}v {}mv.
  inversion 1; subst g0 n0.
  inj_ex H2; subst e0.
  inj_ex H4; subst v.
  inj_ex H5; subst mv.
  by rewrite (IH _ _ H3).
- move=> g s s0 e r mr ev IH {}v {}mv.
  inversion 1; subst g0 s1.
  inj_ex H0; subst e0.
  inj_ex H3; subst v.
  by rewrite (IH _ _ H5).
- move=> g t e k ev IH {}v {}mv.
  inversion 1; subst g0 t0.
  inj_ex H2; subst e0.
  inj_ex H4; subst v.
  inj_ex H5; subst mv.
  by rewrite (IH _ H3).
- move=> g t e f mf e1 f1 mf1 e2 f2 mf2 ef ih ef1 ih1 ef2 ih2 {}v {}mv.
  inversion 1; subst g0 t0.
  inj_ex H2; subst e0.
  inj_ex H6; subst e5.
  inj_ex H7; subst e6.
  inj_ex H9; subst v.
  clear H11.
  have ? := ih1 _ _ H12; subst f6.
  have ? := ih2 _ _ H13; subst f7.
  by rewrite (ih _ _ H5).
- move=> g h t e x H f mf ef ih {}v {}mv.
  inversion 1; subst x0 g0 h0 t0.
  inj_ex H12; subst e1.
  inj_ex H14; subst v.
  clear H16.
  by rewrite (ih _ _ H5).
- move=> g t1 t2 x e1 e2 k1 k2 ev1 IH1 ev2 IH2 k.
  inversion 1; subst g0 x t3 t0.
  inj_ex H7; subst k.
  inj_ex H5; subst e4.
  inj_ex H6; subst e5.
  by rewrite (IH1 _ H4) (IH2 _ H8).
- move=> g t e p mp ep IH v.
  inversion 1; subst g0 t0.
  inj_ex H7; subst v.
  inj_ex H5; subst e1.
  have ? := IH _ _ H3; subst p1.
  by have -> : mp = mp1 by [].
- move=> g e f mf ev IH k.
  inversion 1; subst g0.
  inj_ex H0; subst e0.
  inj_ex H4; subst k.
  have ? := IH _ _ H2; subst f1.
  by have -> : mf = mf0 by [].
- move=> g t e f mf ev IH k.
  inversion 1; subst g0 t0.
  inj_ex H7; subst k.
  inj_ex H5; subst e1.
  have ? := IH _ _ H3; subst f1.
  by have -> : mf = mf1 by [].
- move=> g t e f mf e1 k1 e2 k2 ev ih ev1 ih1 ev2 ih2 k.
  inversion 1; subst g0 t0.
  inj_ex H0; subst e0.
  inj_ex H1; subst e3.
  inj_ex H5; subst k.
  inj_ex H2; subst e4.
  have ? := ih _ _ H6; subst f1.
  have -> : mf0 = mf by [].
  by rewrite (ih1 _ H7) (ih2 _ H8).
- move=> g h t e x xgh k ek ih.
  inversion 1; subst x0 g0 h0 t0.
  inj_ex H13; rewrite -H13.
  inj_ex H11; subst e1.
  by rewrite (ih _ H4).
- move=> g r t es e ks ke _ IHs _ IHe v.
  inversion 1; subst g0 t0.
  inj_ex H6; subst v.
  inj_ex H1; subst es1.
  inj_ex H5; subst e1.
  rewrite (IHe _ H7); congr letrec_sem.
  apply: functional_extensionality_dep => n; congr eqn_of.
  by apply: funext => b; exact: IHs.
Qed.

(* the branches of an equation body that evaluates also evaluate *)
Let evalP_body_branch g t (e : @exp R P g t) k b :
  e -P> k -> exists k', body_branch e b -P> k'.
Proof.
move=> ek; case: ek (ek) => {g t e k} /=; try by move=> *; eexists; eassumption.
move=> g t e f mf e1 k1 e2 k2 _ e1k1 e2k2 ek.
case: (guard_var e) => [_|]; last by exists (ite mf k1 k2).
by case: b; eexists; eassumption.
Qed.

Lemma eval_total z g t (e : @exp R z g t) :
  (match z with
  | D => fun e => exists f mf, e -D> f ; mf
  | P => fun e => exists k, e -P> k
  end) e.
Proof.
elim: e.
all: rewrite {z g t}.
- by do 2 eexists; exact: eval_unit.
- by do 2 eexists; exact: eval_bool.
- by do 2 eexists; exact: eval_nat.
- by do 2 eexists; exact: eval_real.
- move=> g e [f [mf H]] n.
  by exists (fun x => (f x ^+ n)%R); eexists; exact: eval_pow.
- move=> g r e [f [mf H]].
  by exists (fun x => (r `^ (f x))%R); eexists; exact: eval_pow_real.
- move=> b g e1 [f1 [mf1 H1]] e2 [f2 [mf2 H2]].
  by exists (fun_of_binop f1 f2); eexists; exact: eval_bin.
- move=> r g e1 [f1 [mf1 H1]] e2 [f2 [mf2 H2]].
  by exists (fun_of_relop r f1 f2); eexists; exact: eval_rel.
- move=> r g e1 [f1 [mf1 H1]] e2 [f2 [mf2 H2]].
  by exists (fun_of_relop_real r f1 f2); eexists; exact: eval_rel_real.
- move=> g t1 t2 e1 [f1 [mf1 H1]] e2 [f2 [mf2 H2]].
  by exists (fun x => (f1 x, f2 x)); eexists; exact: eval_pair.
- move=> g t1 t2 e [f [mf H]].
  by exists (fst \o f); eexists; exact: eval_proj1.
- move=> g t1 t2 e [f [mf H]].
  by exists (snd \o f); eexists; exact: eval_proj2.
- by move=> g x t tE; subst t; eexists; eexists; exact: eval_var.
- move=> g e [p [mp H]].
  exists ((bernoulli_prob : R -> pprobability bool R) \o p).
  by eexists; exact: eval_bernoulli.
- move=> g n e [p [mp H]].
  exists ((binomial_prob n : R -> pprobability nat R) \o p).
  by eexists; exact: (eval_binomial n).
- by eexists; eexists; exact: eval_uniform.
- by eexists; eexists; exact: eval_beta.
- move=> g h e [f [mf H]].
  by exists (poisson_pmf ^~ h \o f); eexists; exact: eval_poisson.
- move=> g e [r [mr H]] s s0.
  exists (fun x => @normal_prob _ (r x) s : pprobability _ _).
  by eexists; exact: eval_normal.
- move=> g t e [k ek].
  by exists (normalize_pt k); eexists; exact: eval_normalize.
- move=> g t1 t2 x e1 [k1 ev1] e2 [k2 ev2].
  by exists (letin' k1 k2); exact: eval_letin.
- move=> g t e [f [/= mf ef]].
  by eexists; exact: (@eval_sample _ _ _ _ _ mf).
- move=> g e [f [mf f_mf]].
  by exists (kscore mf); exact: eval_score.
- by move=> g t e [f [mf f_mf]]; exists (ret mf); exact: eval_return.
- case.
  + move=> g t e1 [f [mf H1]] e2 [f2 [mf2 H2]] e3 [f3 [mf3 H3]].
    by exists (fun g => if f g then f2 g else f3 g),
      (measurable_fun_ifT mf mf2 mf3); exact: evalD_if.
  + move=> g t e1 [f [mf H1]] e2 [k2 H2] e3 [k3 H3].
    by exists (ite mf k2 k3); exact: evalP_if.
- case=> [g h t x e [f [mf ef]] xgh|g h st x e [k ek] xgh].
  + by exists (weak _ _ _ f), (measurable_weak _ _ _ _ mf); exact/evalD_weak.
  + by exists (kweak _ _ _ k); exact: evalP_weak.
- move=> g r t es IHs e [ke eke]; eexists; apply: eval_letrec eke => n b.
  exact: (svalP (cid (evalP_body_branch b (svalP (cid (IHs n)))))).
Qed.

Lemma evalD_total g t (e : @exp R D g t) : exists f mf, e -D> f ; mf.
Proof. exact: (eval_total e). Qed.

Lemma evalP_total g t (e : @exp R P g t) : exists k, e -P> k.
Proof. exact: (eval_total e). Qed.

End eval_prop.

Section execution_functions.
Local Open Scope lang_scope.
Context {R : realType}.
Implicit Type g : ctx.

Definition execD g t (e : exp D g t) :
    {f : dval R g t & measurable_fun setT f} :=
  let: exist _ H := cid (evalD_total e) in
  existT _ _ (projT1 (cid H)).

Lemma eq_execD g t (p1 p2 : @exp R D g t) :
  projT1 (execD p1) = projT1 (execD p2) -> execD p1 = execD p2.
Proof.
rewrite /execD /=.
case: cid => /= f1 [mf1 ev1].
case: cid => /= f2 [mf2 ev2] f12.
subst f2.
have ? : mf1 = mf2 by [].
subst mf2.
congr existT.
rewrite /sval.
case: cid => mf1' ev1'.
have ? : mf1 = mf1' by [].
subst mf1'.
case: cid => mf2' ev2'.
have ? : mf1 = mf2' by [].
by subst mf2'.
Qed.

Definition execP g t (e : exp P g t) : pval R g t :=
  projT1 (cid (evalP_total e)).

Definition exec_eqn g t (e : exp P g t) : eqn R g t :=
  eqn_of e (fun b => execP (body_branch e b)).

Lemma execD_evalD g t e x mx:
  @execD g t e = existT _ x mx <-> e -D> x ; mx.
Proof.
rewrite /execD; split.
  case: cid => x' [mx' H] [?]; subst x'.
  have ? : mx = mx' by [].
  by subst mx'.
case: cid => f' [mf' f'mf']/=.
move/evalD_uniq => /(_ _ _ f'mf') => ?; subst f'.
by case: cid => //= ? ?; congr existT.
Qed.

Lemma evalD_execD g t (e : exp D g t) :
  e -D> projT1 (execD e); projT2 (execD e).
Proof.
by rewrite /execD; case: cid => // x [mx xmx]/=; case: cid.
Qed.

Lemma execP_evalP g t (e : exp P g t) x :
  execP e = x <-> e -P> x.
Proof.
rewrite /execP; split; first by move=> <-; case: cid.
case: cid => // x0 Hx0.
by move/evalP_uniq => /(_ _ Hx0) ?; subst x.
Qed.

Lemma evalP_execP g t (e : exp P g t) : e -P> execP e.
Proof. by rewrite /execP; case: cid. Qed.

Lemma execD_unit g : @execD g _ [TT] = existT _ (cst tt) ktt.
Proof. exact/execD_evalD/eval_unit. Qed.

Lemma execD_bool g b : @execD g _ [b:B] = existT _ (cst b) (kb b).
Proof. exact/execD_evalD/eval_bool. Qed.

Lemma execD_nat g n : @execD g _ [n:N] = existT _ (cst n) (kn n).
Proof. exact/execD_evalD/eval_nat. Qed.

Lemma execD_real g r : @execD g _ [r:R] = existT _ (cst r) (kr r).
Proof. exact/execD_evalD/eval_real. Qed.

Lemma execD_pow g (e : exp D g _) n :
  let f := projT1 (execD e) in let mf := projT2 (execD e) in
  execD (exp_pow e n) =
  @existT _ _ (fun x => (f x ^+ n)%R) (measurable_funX n mf).
Proof.
by move=> f mf; apply/execD_evalD/eval_pow/evalD_execD.
Qed.

Import MeasurableR.

Lemma execD_pow_real g r (e : exp D g _) :
  let f := projT1 (execD e) in let mf := projT2 (execD e) in
  execD (exp_pow_real r e) =
  @existT _ _ (fun x => (r `^ f x)%R) (measurableT_comp (measurable_powRr r) mf).
Proof.
by move=> f mf; apply/execD_evalD/eval_pow_real/evalD_execD.
Qed.

Lemma execD_bin g bop (e1 : exp D g _) (e2 : exp D g _) :
  let f1 := projT1 (execD e1) in let f2 := projT1 (execD e2) in
  let mf1 := projT2 (execD e1) in let mf2 := projT2 (execD e2) in
  execD (exp_bin bop e1 e2) =
  @existT _ _ (fun_of_binop f1 f2) (mfun_of_binop mf1 mf2).
Proof.
by move=> f1 f2 mf1 mf2; apply/execD_evalD/eval_bin; exact/evalD_execD.
Qed.

Lemma execD_rel g rop (e1 : exp D g _) (e2 : exp D g _) :
  let f1 := projT1 (execD e1) in let f2 := projT1 (execD e2) in
  let mf1 := projT2 (execD e1) in let mf2 := projT2 (execD e2) in
  execD (exp_rel rop e1 e2) =
  @existT _ _ (fun_of_relop rop f1 f2) (mfun_of_relop rop mf1 mf2).
Proof.
by move=> f1 f2 mf1 mf2; apply/execD_evalD/eval_rel; exact: evalD_execD.
Qed.

Lemma execD_rel_real g rop (e1 : exp D g _) (e2 : exp D g _) :
  let f1 := projT1 (execD e1) in let f2 := projT1 (execD e2) in
  let mf1 := projT2 (execD e1) in let mf2 := projT2 (execD e2) in
  execD (exp_rel_real rop e1 e2) =
  @existT _ _ (fun_of_relop_real rop f1 f2) (mfun_of_relop_real rop mf1 mf2).
Proof.
by move=> f1 f2 mf1 mf2; apply/execD_evalD/eval_rel_real; exact: evalD_execD.
Qed.

Lemma execD_pair g t1 t2 (e1 : exp D g t1) (e2 : exp D g t2) :
  let f1 := projT1 (execD e1) in let f2 := projT1 (execD e2) in
  let mf1 := projT2 (execD e1) in let mf2 := projT2 (execD e2) in
  execD [(e1, e2)] =
  @existT _ _ (fun z => (f1 z, f2 z))
              (@measurable_fun_pair _ _ _ (mctx g) (mtyp t1) (mtyp t2)
              f1 f2 mf1 mf2).
Proof.
by move=> f1 f2 mf1 mf2; apply/execD_evalD/eval_pair; exact: evalD_execD.
Qed.

Lemma execD_proj1 g t1 t2 (e : exp D g (Pair t1 t2)) :
  let f := projT1 (execD e) in
  let mf := projT2 (execD e) in
  execD [\pi_1 e] = @existT _ _ (fst \o f)
                    (measurableT_comp measurable_fst mf).
Proof.
by move=> f mf; apply/execD_evalD/eval_proj1; exact: evalD_execD.
Qed.

Lemma execD_proj2 g t1 t2 (e : exp D g (Pair t1 t2)) :
  let f := projT1 (execD e) in let mf := projT2 (execD e) in
  execD [\pi_2 e] = @existT _ _ (snd \o f)
                    (measurableT_comp measurable_snd mf).
Proof.
by move=> f mf; apply/execD_evalD/eval_proj2; exact: evalD_execD.
Qed.

Lemma execD_var_erefl g str : let i := index str (dom g) in
  @execD g _ (exp_var str erefl) = existT _ (acc_typ (map snd g) i)
                      (measurable_acc_typ (map snd g) i).
Proof. by move=> i; apply/execD_evalD; exact: eval_var. Qed.

Lemma execD_var g x (H : nth Unit (map snd g) (index x (dom g)) = lookup Unit g x) :
  let i := index x (dom g) in
  @execD g _ (exp_var x H) = existT _ (acc_typ (map snd g) i)
                                      (measurable_acc_typ (map snd g) i).
Proof. by move=> i; apply/execD_evalD; exact: eval_var. Qed.

Lemma execD_bernoulli g e :
  @execD g _ (exp_bernoulli e) =
    existT _ ((bernoulli_prob : R -> pprobability bool R) \o projT1 (execD e))
             (measurableT_comp measurable_bernoulli_prob (projT2 (execD e))).
Proof. exact/execD_evalD/eval_bernoulli/evalD_execD. Qed.

Lemma execD_binomial g n e :
  @execD g _ [Binomial n e] =
    existT _ ((binomial_prob n : R -> pprobability nat R) \o projT1 (execD e))
             (measurableT_comp (measurable_binomial_prob n) (projT2 (execD e))).
Proof. exact/execD_evalD/eval_binomial/evalD_execD. Qed.

Lemma execD_uniform g a b ab0 :
  @execD g _ [Uniform a b ab0] =
    existT _ (cst (uniform_prob ab0 : pprobability _ R)) (measurable_cst _).
Proof. exact/execD_evalD/eval_uniform. Qed.

Lemma execD_beta g a b :
  @execD g _ [Beta a b] =
    existT _ (cst (beta_prob a b : pprobability _ R)) (measurable_cst _).
Proof. exact/execD_evalD/eval_beta. Qed.

Lemma execD_normal g s s0 e :
  let f := projT1 (execD e) in let mf := projT2 (execD e) in
  @execD g _ [Normal e s s0] =
    existT _ (fun x => @normal_prob _ (f x) s : pprobability _ R)
       (measurableT_comp (measurable_normal_prob2 s0) mf).
Proof. exact/execD_evalD/eval_normal/evalD_execD. Qed.

Lemma execD_normalize_pt g t (e : exp P g t) :
  @execD g _ [Normalize e] =
  existT _ (normalize_pt (execP e) : _ -> pprobability _ _)
           (measurable_normalize_pt (execP e)).
Proof. exact/execD_evalD/eval_normalize/evalP_execP. Qed.

Lemma execD_poisson g n (e : exp D g Real) :
  execD (exp_poisson n e) =
    existT _ (poisson_pmf ^~ n \o projT1 (execD e))
             (measurableT_comp (measurable_poisson_pmf n measurableT)
                               (projT2 (execD e))).
Proof. exact/execD_evalD/eval_poisson/evalD_execD. Qed.

Lemma execD_if g t e (e1 e2 : exp D g t) :
  let f := projT1 (execD e) in let mf := projT2 (execD e) in
  let f1 := projT1 (execD e1) in let mf1 := projT2 (execD e1) in
  let f2 := projT1 (execD e2) in let mf2 := projT2 (execD e2) in
  execD [if e then e1 else e2] =
  existT _ (fun x => if f x then f1 x else f2 x)
    (measurable_fun_ifT mf mf1 mf2).
Proof. by apply/execD_evalD/evalD_if; exact: evalD_execD. Qed.

Lemma execD_weak g h x t (e : exp D (g ++ h) t)
    (xl : x.1 \notin dom (g ++ h)) :
  let f := projT1 (execD e) in let mf := projT2 (execD e) in
  execD (exp_weak D g h _ e xl) =
  existT _ (weak g h x f) (measurable_weak g h x f mf).
Proof. exact/execD_evalD/evalD_weak/evalD_execD. Qed.

Lemma execP_if g st e1 e2 e3 :
  @execP g st [if e1 then e2 else e3] =
  ite (projT2 (execD e1)) (execP e2) (execP e3).
Proof.
by apply/execP_evalP/evalP_if; [apply: evalD_execD| exact: evalP_execP..].
Qed.

Lemma execP_letin g x t1 t2 (e1 : exp P g t1) (e2 : exp P ((x, t1) :: g) t2) :
  execP [let x := e1 in e2] = letin' (execP e1) (execP e2) :> (R.-sfker _ ~> _).
Proof. by apply/execP_evalP/eval_letin; exact: evalP_execP. Qed.

Lemma execP_sample g t (e : @exp R D g (Prob t)) :
  let x := execD e in
  execP [Sample e] = sample (projT1 x) (projT2 x).
Proof. exact/execP_evalP/eval_sample/evalD_execD. Qed.

Lemma execP_score g (e : exp D g Real) :
  execP [Score e] = score (projT2 (execD e)).
Proof. exact/execP_evalP/eval_score/evalD_execD. Qed.

Lemma execP_return g t (e : exp D g t) :
  execP [return e] = ret (projT2 (execD e)).
Proof. exact/execP_evalP/eval_return/evalD_execD. Qed.

Lemma execP_weak g h x t (e : exp P (g ++ h) t)
    (xl : x.1 \notin dom (g ++ h)) :
  execP (exp_weak P g h _ e xl) = kweak _ _ _ (execP e).
Proof. exact/execP_evalP/evalP_weak/evalP_execP. Qed.

Lemma execP_letrec g r t
    (es : forall n, exp P (r ++ g) (nth Unit (map snd r) n))
    (e : exp P (r ++ g) t) :
  execP (exp_letrec es e) = letrec_sem (fun n => exec_eqn (es n)) (execP e).
Proof. by apply/execP_evalP/eval_letrec => [n b|]; exact: evalP_execP. Qed.

End execution_functions.
Arguments execD_var_erefl {R g} str.
Arguments execD_weak {R} g h x {t} e.
Arguments execP_weak {R} g h x {t} e.
Arguments exp_var'E {R} str.

Local Open Scope lang_scope.
Lemma congr_letinl {R : realType} g t1 t2 str (e1 e2 : @exp _ _ g t1)
    (e : @exp _ _ (_ :: g) t2) x U :
    (forall y V, execP e1 y V = execP e2 y V) ->
  measurable U ->
  @execP R g t2 [let str := e1 in e] x U =
  @execP R g t2 [let str := e2 in e] x U.
Proof. by move=> + mU; move/eq_sfkernel => He; rewrite !execP_letin He. Qed.

Lemma congr_letinr {R : realType} g t1 t2 str (e : @exp _ _ _ t1)
  (e1 e2 : @exp _ _ (_ :: g) t2) x U :
  (forall y V, execP e1 (y, x) V = execP e2 (y, x) V) ->
  @execP R g t2 [let str := e in e1] x U = @execP R g t2 [let str := e in e2] x U.
Proof.
by move=> He; rewrite !execP_letin !letin'E; apply: eq_integral => ? _; exact: He.
Qed.

Lemma congr_normalize {R : realType} g t (e1 e2 : @exp R _ g t) :
  (forall x U, execP e1 x U = execP e2 x U) ->
  execD [Normalize e1] = execD [Normalize e2].
Proof.
move=> He; apply: eq_execD.
rewrite !execD_normalize_pt /=.
f_equal.
apply: eq_kernel => y V.
exact: He.
Qed.
Local Close Scope lang_scope.
