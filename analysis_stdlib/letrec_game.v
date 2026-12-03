(* mathcomp analysis (c) 2025 Inria and AIST. License: CeCILL-C.              *)
From Stdlib Require Import String.
From mathcomp Require Import boot order ssralg ssrnum interval.
From mathcomp Require Import arithmetic_tactic.
From mathcomp Require Import boolp classical_sets functions.
From mathcomp Require Import reals ereal topology normedtype sequences derive.
From mathcomp Require Import realfun.
From mathcomp Require Import exp measure measurable_realfun numfun
  lebesgue_measure lebesgue_integral ftc kernel probability.

(**md**************************************************************************)
(* # A continuous leader/follower game                                        *)
(*                                                                            *)
(* A recursive block where a fair coin c decides who moves first: if c, Alice *)
(* leads (a is standard normal) and Bob follows two steps away                *)
(* (b ~ N(a + 2, 1)); otherwise Bob leads (b is standard normal) and Alice    *)
(* follows him closely (a ~ N(b, 1/10)). The program observes |a - b| < 1 and *)
(* returns c. The block is the sum of two observed chains (chain in           *)
(* letrec_semantics.v), along the schedule c, a, b when c is true and c, b, a *)
(* when c is false (execP_game, an instance of execP_letrec_sum); each chain  *)
(* is computed in closed form (chain_alice, chain_bob).                       *)
(*                                                                            *)
(* With Phi the standard normal cdf, the chain where Alice leads has mass     *)
(* N(0,1)(]-3, -1[) / 2 = (Phi(-1) - Phi(-3)) / 2 (b - a - 2 is standard      *)
(* normal) and the one where Bob leads N(0,1)(]-10, 10[) / 2 = (Phi(10) -     *)
(* Phi(-10)) / 2 ((a - b) / 0.1 is standard normal), by translation and       *)
(* scaling of the normal distribution (normal_prob_affine, a change of        *)
(* variables in the density). The game is thus known in closed form           *)
(* (execP_game_closed), and so is its normalization (game_posterior): the     *)
(* posterior probability that Alice moved first is (Phi(-1) - Phi(-3)) /      *)
(* (Phi(-1) - Phi(-3) + Phi(10) - Phi(-10)), numerically 0.1573 / 1.1573 ~    *)
(* 0.136 (not proved: Phi has no closed form).                                *)
(* ```                                                                        *)
(*             game == the block, of type exp P [::] Bool                     *)
(*           game_r == the variables c, a, b of the block and their types     *)
(*          game_es == the equations of the block, one per variable: c is a   *)
(*                     fair coin, a and b are conditionals on c               *)
(*     [rec_eqs es] == the equations es, written as in let rec es in e        *)
(*                     (local notation)                                       *)
(*           game_e == the continuation: observe |a - b| < 1, return c        *)
(*      alice_first == the valuation where c is true                          *)
(*        bob_first == the valuation where c is false                         *)
(*         e1 <R e2 == the strict comparison of reals (local notation)        *)
(* std_normal_cdf x == the standard normal cdf at x, i.e. the real            *)
(*                     fine (normal_prob 0 1 `]-oo, x]); Phi (local notation) *)
(* ```                                                                        *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldTopology.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section standard_normal.
Context {R : realType}.
Local Open Scope ereal_scope.
Import MeasurableR.

(* translation and scaling: if x ~ N(m, s), then (x - m) / s ~ N(0, 1) *)
Lemma normal_prob_affine (m s a b : R) : (0 < s)%R ->
  normal_prob m s `](m + s * a)%R, (m + s * b)%R[ = normal_prob 0 1 `]a, b[.
Proof.
move=> s0.
have [ab|ba] := ltP a b; last first.
  by rewrite !set_itv_ge ?bnd_simp -?leNgt ?lerD2l ?ler_pM2l//
    /normal_prob /measure_of_density !integral_set0.
pose F (x : R^o) : R^o := (m + s * x)%R.
have dF : F^`()%classic = cst s.
  apply/funext => x; rewrite derive1E /F deriveD// derive_cst add0r.
  by rewrite deriveM// derive_id derive_cst scaler0 addr0 scaler1.
have mpdf m' s' (A : set R) :
    measurable_fun A (fun x => (normal_pdf m' s' x)%:E).
  by apply/measurable_EFinP/measurable_funTS; exact: measurable_normal_pdf.
rewrite /normal_prob /measure_of_density
  -[LHS](@integral_itvbb_itvoo _ _ _ _ true false)//.
rewrite -[RHS](@integral_itvbb_itvoo _ _ _ _ true false)//.
rewrite (@integration_by_substitution_increasing _ F _ _ _ (ltW ab)).
- by move=> x y _ _ xy; rewrite /F ltrD2l ltr_pM2l.
- by rewrite dF => x _; exact: cvg_cst.
- by rewrite dF; exact: is_cvg_cst.
- by rewrite dF; exact: is_cvg_cst.
- have cF : continuous F by move=> x; exact: differentiable_continuous.
  split => [x _||]; first exact: ex_derive.
  + exact/cvg_at_right_filter/cF.
  + exact/cvg_at_left_filter/cF.
- by apply: continuous_subspaceT; exact/continuous_normal_pdf/lt0r_neq0.
apply: eq_integral => x _; rewrite dF /= /F !normal_pdfE ?lt0r_neq0//.
congr EFin; rewrite /normal_fun /normal_peak.
rewrite [LHS]/GRing.mul /= [(m + _)%R]addrC addrK subr0 mulrAC.
congr (_ * _)%R.
  rewrite -!mulrnAr sqrtrM ?sqr_ge0// sqrtr_sqr gtr0_norm// expr1n mul1r.
  by rewrite invfM mulrAC mulVf ?mul1r// lt0r_neq0.
congr expR; rewrite exprMn expr1n !mulNr; congr (- _)%R.
by rewrite -mulr_natr invfM mulrACA divff ?mul1r ?sqrf_eq0 ?lt0r_neq0.
Qed.

(* the density is positive, hence so is the mass of a nonempty interval *)
Lemma normal_prob_itv_gt0 (a b : R) : (a < b)%R ->
  0 < normal_prob 0 1 `]a, b[.
Proof.
move=> ab; pose c := (normal_peak 1 * expR (- (a ^+ 2 + b ^+ 2) / 2))%R.
have c0 : (0 < c)%R by rewrite mulr_gt0 ?normal_peak_gt0 ?expR_gt0 ?oner_neq0.
apply: (@lt_le_trans _ _ (\int[lebesgue_measure]_(x in `]a, b[) c%:E)).
  rewrite integral_cst//= lebesgue_measure_itv/= lte_fin ab -EFinD.
  by rewrite -EFinM lte_fin mulr_gt0// subr_gt0.
apply: ge0_le_integral => //=.
- by move=> x _; rewrite lee_fin ltW.
- apply/measurable_EFinP/measurable_funTS; exact: measurable_normal_pdf.
move=> x; rewrite /= in_itv/= => /andP[ax xb].
rewrite lee_fin normal_pdfE ?oner_neq0// /c.
rewrite ler_pM2l ?normal_peak_gt0 ?oner_neq0//.
rewrite /normal_fun ler_expR subr0 expr1n ler_pM2r ?invr_gt0// lerN2.
have [x0|x0] := leP 0%R x.
  rewrite (@le_trans _ _ (b ^+ 2)%R)// ?lerDr ?sqr_ge0//.
  have b0 : (0 <= b)%R by exact: le_trans x0 (ltW xb).
  by rewrite ler_sqr ?nnegrE// ltW.
rewrite (@le_trans _ _ (a ^+ 2)%R)// ?lerDl ?sqr_ge0//.
by rewrite -sqrrN -[(a ^+ 2)%R]sqrrN ler_sqr ?nnegrE ?lerN2 ?oppr_ge0 ?ltW//
  (lt_trans ax x0).
Qed.

Definition std_normal_cdf (x : R) : R := fine (normal_prob 0 1 `]-oo, x]).
Local Notation Phi := std_normal_cdf.

Lemma normal_prob_itvoo (a b : R) : (a <= b)%R ->
  normal_prob 0 1 `]a, b[ = (Phi b - Phi a)%:E.
Proof.
move=> ab; have finN A : measurable A -> @normal_prob R 0 1 A \is a fin_num.
  by move=> mA; exact: fin_num_measure.
rewrite /Phi (@itv_bndbnd_setU _ _ (BInfty _ true) (BRight a) (BRight b))//.
rewrite measureU//=.
  apply/seteqP; split => // x [/=]; rewrite !in_itv/= => xa /andP[ax _].
  by move: (lt_le_trans ax xa); rewrite ltxx.
rewrite fineD ?finN// addrAC subrr add0r fineK ?finN//.
rewrite /normal_prob /measure_of_density
  (@integral_itvbb_itvoo _ _ _ _ false false)//.
by apply/measurable_EFinP/measurable_funTS; exact: measurable_normal_pdf.
Qed.

Lemma std_normal_cdf_lt (a b : R) : (a < b)%R -> (Phi a < Phi b)%R.
Proof.
move=> ab; have := normal_prob_itv_gt0 ab.
by rewrite normal_prob_itvoo ?ltW// lte_fin subr_gt0.
Qed.

End standard_normal.

(* imported late: with lang_syntax, "`]a, b[" no longer parses, since "["
   then opens a program *)
From mathcomp Require Import prob_lang lang_syntax_util lang_syntax.
From mathcomp Require Import letrec_semantics.

(* the equations of a block, as in let rec ... in e *)
Local Notation "[rec_eqs es ]" := es (es custom letrec_eqs at level 0)
  : lang_scope.

Local Notation "e1 <R e2" := (exp_rel_real relop_real_lt e1 e2)
  (in custom expr at level 4) : lang_scope.

Section game.
Context {R : realType}.
Local Open Scope string_scope.
Local Open Scope lang_scope.

(* side condition of integral_bernoulli_prob, closed by done *)
Let half01 : (0 <= (1 / 2 : R) <= 1)%R.
Proof. by rewrite div1r invr_ge0 invf_le1// ler0n ler1n. Qed.

(* the standard deviation of the follower Alice *)
Local Lemma tenth_neq0 : (1 / 10 : R) != 0.
Proof. by rewrite div1r invr_eq0 pnatr_eq0. Qed.

(* the variables of the block *)
Definition game_r : ctx := [:: ("c", Bool); ("a", Real); ("b", Real)].

(* the equations of the block, one per variable, the coin c selecting the
   distributions of a and b *)
Definition game_es :
    forall n, @exp R P (game_r ++ [::])%SEQ (nth Unit (map snd game_r) n) :=
  [rec_eqs "c" := Sample Bernoulli {1 / 2}:R
   and "a" := if #{"c"} then Sample Normal {0}:R {1} {oner_neq0 R}
              else Sample Normal #{"b"} {1 / 10 : R} {tenth_neq0}
   and "b" := if #{"c"} then Sample Normal (#{"a"} + {2}:R) {1} {oner_neq0 R}
              else Sample Normal {0}:R {1} {oner_neq0 R}].

(* the continuation: observe that the players are close, return c *)
Definition game_e : @exp R P (game_r ++ [::])%SEQ Bool :=
  [let "_" := Score (if (#{"a"} - #{"b"} <R {1}:R) &&
                        (#{"b"} - #{"a"} <R {1}:R)
                     then {1}:R else {0}:R) in
   return #{"c"}].

Definition game : @exp R P [::] Bool := exp_letrec game_es game_e.

(* c is the only boolean in scope *)
Let game_bools : bools game_r [::] = [:: "c"].
Proof. by rewrite /bools /lookup /= eqxx; case: eqP. Qed.

(* the two total valuations of c *)
Definition alice_first : valuation := setval "c" (Some true) (fun=> None).
Definition bob_first : valuation := setval "c" (Some false) (fun=> None).

Local Open Scope ereal_scope.

(* the chain along the schedule L, conditioned on val, then the continuation *)
Local Notation game_chain L val :=
  (letin' (letin' (chain game_es L) (observe val)) (cont game_e)).

(* the block is the sum of the chains along the schedules c, a, b (Alice
   first) and c, b, a (Bob first), observed on the value of c *)
Theorem execP_game U : measurable U ->
  execP game tt U =
  game_chain [:: 0; 1; 2]%N alice_first tt U +
  game_chain [:: 0; 2; 1]%N bob_first tt U.
Proof.
move=> mU.
pose L (val : valuation) :=
  if val "c" == Some true then [:: 0; 1; 2]%N else [:: 0; 2; 1]%N.
rewrite /game (execP_letrec_sum _ _ mU (L := L)) => [val|]; last first.
  by rewrite game_bools /L !big_cons big_nil /= adde0.
rewrite game_bools /totval /L /= andbT.
by case vc: (val "c") => [[]|] // _;
  rewrite /schedule /= /ready_abs /deps_val /= vc.
Qed.

(* a chain of three equations, in integral form *)
Local Lemma integral_chain3 (g r : ctx)
    (es : forall n, @exp R P (r ++ g)%SEQ (nth Unit (map snd r) n)) i j k
    (s : @mctx R g)
    (h : @mctx R (lifted r) -> \bar R) :
  (forall x, 0 <= h x) -> measurable_fun setT h ->
  \int[chain es [:: i; j; k] s]_x h x =
  \int[execP (es i) (env (point, s))]_u
    \int[execP (es j) (env (updl r i u point, s))]_v
      \int[execP (es k) (env (updl r j v (updl r i u point), s))]_w
        h (updl r k w (updl r j v (updl r i u point))).
Proof.
move=> h0 mh; pose ks n := execP (es n).
have iL l K q : (forall x, 0 <= q x) -> measurable_fun setT q ->
    \int[letin' K (run (fun n => exec_eqn (es n)) l) s]_x q x =
    \int[K s]_x \int[ks l (env (x, s))]_v q (updl r l v x).
  move=> q0 mq; rewrite integral_letin'//.
  by apply: eq_integral => x _; rewrite integral_run// branch_exec.
have mI l q : (forall x, 0 <= q x) -> measurable_fun setT q ->
    measurable_fun setT (fun x => \int[ks l (env (x, s))]_v q (updl r l v x)).
  move=> q0 mq.
  apply: (eq_measurable_fun
    (fun x => \int[run (fun n => exec_eqn (es n)) l (x, s)]_v q v)).
    by move=> x _; rewrite integral_run// branch_exec.
  exact: measurable_int_kernel.
pose q2 x := \int[ks k (env (x, s))]_w h (updl r k w x).
pose q1 x := \int[ks j (env (x, s))]_v q2 (updl r j v x).
have q20 x : 0 <= q2 x by exact: integral_ge0.
have q10 x : 0 <= q1 x by exact: integral_ge0.
have mq2 : measurable_fun setT q2 by exact: mI.
have mq1 : measurable_fun setT q1 by exact: mI.
have mq0 := mI i q1 q10 mq1.
rewrite /chain /sched /= (iL k _ h)// (iL j _ q2)// (iL i _ q1)//.
by rewrite /bottom /= integral_dirac// diracT mul1e.
Qed.

Local Notation Phi := std_normal_cdf.

(* the observation, as a function of the follower x: x is in ball y 1 *)
Let windowE (y x : R) :
  (`|if (y - x < 1) && (x - y < 1) then 1 else 0 : R| = \1_(ball y 1) x)%R.
Proof.
rewrite indicE ball_itv mem_setE in_itv/= !ltrBlDr (addrC 1%R x) (addrC 1%R y).
by case: ifP; rewrite ?normr1 ?normr0.
Qed.

Let ball_swap (a b : R) : (\1_(ball a 1) b = \1_(ball b 1) a :> R)%R.
Proof. by rewrite -!windowE andbC. Qed.

(* the follower's step: the probability that it lands within 1 of y *)
Let integral_window (m s y k : R) : (0 < s)%R -> (0 <= k)%R ->
  \int[normal_prob m s]_x ((\1_(ball y 1) x)%:E * k%:E) =
  ((Phi ((y + 1 - m) / s) - Phi ((y - 1 - m) / s)) * k)%:E.
Proof.
move=> s0 k0; have mB := @measurable_ball R y 1%R.
rewrite ge0_integralZr//=.
- exact/measurable_EFinP/measurable_indic.
- by move=> x _; rewrite lee_fin.
rewrite integral_indic//= setIT EFinM -normal_prob_itvoo.
  by rewrite ler_pM2r ?invr_gt0// lerD2r; lra.
rewrite -(normal_prob_affine m _ _ s0) ball_itv.
have e c : (m + s * ((c - m) / s))%R = c.
  by rewrite mulrC divfK ?lt0r_neq0// addrC subrK.
by rewrite !e.
Qed.

(* the continuation: the observation of the window, then the value of c *)
Let cont_game (c : bool) (a b : R) U :
  cont game_e (true, c, (true, a, (true, b, point)), tt) U =
  (\1_(ball a 1) b)%:E * (\1_U c)%:E.
Proof.
rewrite kprecompE /game_e /=.
rewrite !execP_letin !letin'E !execP_score !execP_return /=.
rewrite !execD_if /= !(@execD_bin _ _ binop_and) /= !execD_rel_real /=.
rewrite !(@execD_bin _ _ binop_minus) /= !exp_var'E !execD_real /=.
rewrite (execD_var_erefl "a") (execD_var_erefl "b") (execD_var_erefl "c").
by rewrite ge0_integral_mscale//= integral_cst//= diracT mule1 -windowE.
Qed.

(* the chain where Alice leads: b - a - 2 is standard normal, and
   |a - b| < 1 iff it lies in ]-3, -1[ *)
Lemma chain_alice U : measurable U ->
  game_chain [:: 0; 1; 2]%N alice_first tt U =
  (1 / 2 * (\1_U true * (Phi (-1) - Phi (-3))))%:E.
Proof.
move=> mU; have mc := measurable_kernel1 (cont game_e) tt mU.
rewrite letin'E integral_letin'//.
set h := (fun y => \int[observe _ _]_z _).
have h0 x : 0 <= h x by exact: integral_ge0.
have mh : measurable_fun setT h by exact: measurable_int_kernel.
have hE x : h x = if consistent (g := [::]) alice_first (x, tt)
    then cont game_e (x, tt) U else 0.
  by rewrite /h (integral_observe _ _ mc).
rewrite (integral_chain3 _ _ _ _ _ h0 mh).
rewrite /game_es /= execP_sample execD_bernoulli execD_real /=.
rewrite integral_bernoulli_prob//; first by move=> u;
  apply: integral_ge0 => v _; exact: integral_ge0.
rewrite [X in _ + _ * X]integral0_eq ?mule0 ?adde0 => [v _|].
  apply: integral0_eq => w _.
  by rewrite hE /consistent game_bools /pointval /= eqxx.
rewrite [RHS]EFinM; congr (_ * _).
have hT a b : h (true, true, (true, a, (true, b, point))) =
    (\1_(ball a 1) b)%:E * (\1_U true)%:E.
  by rewrite hE /consistent game_bools /pointval /= eqxx cont_game.
under eq_integral do under eq_integral do rewrite hT.
rewrite execP_if iteE exp_var'E (execD_var_erefl "c") /=.
rewrite execP_sample execD_normal execD_real /=.
under eq_integral => a _.
  rewrite execP_if iteE (execD_var_erefl "c") /= execP_sample execD_normal.
  rewrite (@execD_bin _ _ binop_add) /= exp_var'E (execD_var_erefl "a").
  rewrite execD_real /= integral_window//.
  have -> : ((a + 1 - (a + 2)) / 1 = -1 :> R)%R by lra.
  have -> : ((a - 1 - (a + 2)) / 1 = -3 :> R)%R by lra.
  over.
by rewrite integral_cst//= probability_setT mule1 mulrC.
Qed.

(* the chain where Bob leads: (a - b) / 0.1 is standard normal, and
   |a - b| < 1 iff it lies in ]-10, 10[ *)
Lemma chain_bob U : measurable U ->
  game_chain [:: 0; 2; 1]%N bob_first tt U =
  (1 / 2 * (\1_U false * (Phi 10 - Phi (-10))))%:E.
Proof.
move=> mU; have mc := measurable_kernel1 (cont game_e) tt mU.
rewrite letin'E integral_letin'//.
set h := (fun y => \int[observe _ _]_z _).
have h0 x : 0 <= h x by exact: integral_ge0.
have mh : measurable_fun setT h by exact: measurable_int_kernel.
have hE x : h x = if consistent (g := [::]) bob_first (x, tt)
    then cont game_e (x, tt) U else 0.
  by rewrite /h (integral_observe _ _ mc).
rewrite (integral_chain3 _ _ _ _ _ h0 mh).
rewrite /game_es /= execP_sample execD_bernoulli execD_real /=.
rewrite integral_bernoulli_prob//; first by move=> u;
  apply: integral_ge0 => v _; exact: integral_ge0.
rewrite [X in _ * X + _]integral0_eq ?mule0 ?add0e => [v _|].
  apply: integral0_eq => w _.
  by rewrite hE /consistent game_bools /pointval /= eqxx.
rewrite onem1S [RHS]EFinM; congr (_ * _).
have hF b a : h (true, false, (true, a, (true, b, point))) =
    (\1_(ball b 1) a)%:E * (\1_U false)%:E.
  by rewrite hE /consistent game_bools /pointval /= eqxx cont_game ball_swap.
under eq_integral do under eq_integral do rewrite hF.
rewrite execP_if iteE exp_var'E (execD_var_erefl "c") /=.
rewrite execP_sample execD_normal execD_real /=.
under eq_integral => b _.
  rewrite execP_if iteE (execD_var_erefl "c") /= execP_sample execD_normal.
  rewrite exp_var'E (execD_var_erefl "b") /=.
  rewrite integral_window//; first by rewrite divr_gt0.
  have -> : ((b + 1 - b) / (1 / 10) = 10 :> R)%R by lra.
  have -> : ((b - 1 - b) / (1 / 10) = -10 :> R)%R by lra.
  over.
by rewrite integral_cst//= probability_setT mule1 mulrC.
Qed.

(* the semantics of the game in closed form *)
Theorem execP_game_closed U : measurable U ->
  execP game tt U =
  (1 / 2 * (\1_U true * (Phi (-1) - Phi (-3)) +
                               \1_U false * (Phi 10 - Phi (-10))))%:E.
Proof.
move=> mU; rewrite execP_game// chain_alice// chain_bob//.
by rewrite -EFinD -mulrDr.
Qed.

(* numerically, Phi (-1) - Phi (-3) ~ 0.1573 and Phi 10 - Phi (-10) ~ 1 *)
Corollary execP_game_true :
  execP game tt [set true] = (1 / 2 * (Phi (-1) - Phi (-3)))%:E.
Proof.
rewrite execP_game_closed// !indicE (@mem_set _ [set true] true)// memNset//.
by rewrite /= mul0r addr0 !mul1r.
Qed.

(* the evidence Z ~ 0.0787 + 0.5 = 0.5787 *)
Corollary execP_game_mass : execP game tt setT =
  (1 / 2 * ((Phi (-1) - Phi (-3)) + (Phi 10 - Phi (-10))))%:E.
Proof. by rewrite execP_game_closed// !indicT !mul1r. Qed.

(* the posterior probability that Alice moved first, ~ 0.1573 / 1.1573
   ~ 0.136; the mass Z is in ]0, +oo[, hence no fallback of normalize *)
Theorem game_posterior :
  projT1 (execD (exp_normalize game)) tt [set true] =
  ((Phi (-1) - Phi (-3)) / ((Phi (-1) - Phi (-3)) + (Phi 10 - Phi (-10))))%:E.
Proof.
have p0 : (0 < Phi (-1) - Phi (-3) :> R)%R.
  by rewrite subr_gt0 std_normal_cdf_lt//; lra.
have q0 : (0 < Phi 10 - Phi (-10) :> R)%R.
  by rewrite subr_gt0 std_normal_cdf_lt//; lra.
rewrite execD_normalize_pt /= /normalize_pt normalizeE execP_game_mass/=.
set p := (Phi (-1) - Phi (-3))%R in p0 *.
set q := (Phi 10 - Phi (-10))%R in q0 *.
have pq0 : (0 < 1 / 2 * (p + q))%R.
  by rewrite mulr_gt0 ?divr_gt0//; exact: addr_gt0.
rewrite eqe (gt_eqF pq0) /= execP_game_true -EFinM invfM mulrACA.
by rewrite divff ?mul1r// invr_eq0 pnatr_eq0.
Qed.

End game.
