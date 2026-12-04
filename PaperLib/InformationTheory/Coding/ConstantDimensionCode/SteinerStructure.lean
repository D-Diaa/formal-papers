module

public import PaperLib.InformationTheory.Coding.ConstantDimensionCode.Bounds

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.IntegralDomain

/-!
# $q$-Steiner Structures, WXS Bound Equality, and Cyclotomic Spreads

This module develops the theory of subspace Steiner structures ($q$-analogs of Steiner systems)
$S[t, l, n]_q$, their exact correspondence with constant-dimension codes attaining the
Wang–Xing–Safavi-Naini (WXS) bound, and explicit Desarguesian and cyclotomic-coset spread
constructions. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.IsQSteinerSystem`: a collection `C : Set (Submodule F V)` of
  `l`-dimensional subspaces of `V` such that every `t`-dimensional subspace of `V` is contained in
  a unique block of `C`.
* `PaperLib.InformationTheory.towerLineMap`, `PaperLib.InformationTheory.desarguesianSpread`: the
  $F$-linear dilation map $a \mapsto a \cdot x$ and the Desarguesian spread over a division-ring
  tower $(F, E, L)$.
* `PaperLib.InformationTheory.cyclotomicCoset`, `PaperLib.InformationTheory.cyclotomicBlockSet`:
  cyclotomic cosets $C_i = \alpha^i \langle \alpha^e \rangle$ and augmented cyclotomic blocks
  $E_i = C_i \cup \{0\}$.

## Main results

* `PaperLib.InformationTheory.IsQSteinerSystem.map`: transport of $q$-Steiner systems along linear
  equivalences.
* `PaperLib.InformationTheory.IsQSteinerSystem.ncard_mul_qBinom_eq`,
  `PaperLib.InformationTheory.IsQSteinerSystem.qBinom_dvd_of_le`,
  `PaperLib.InformationTheory.IsQSteinerSystem.ncard_eq_div`,
  `PaperLib.InformationTheory.IsQSteinerSystem.ncard_coe_real_eq`: Gaussian-binomial block count
  identities $|C| = \binom{n}{t}_q / \binom{l}{t}_q$ and divisibility criterion.
* `PaperLib.InformationTheory.IsQSteinerSystem.finrank_inf_le`,
  `PaperLib.InformationTheory.IsQSteinerSystem.isMinDistSubspaceCode`,
  `PaperLib.InformationTheory.IsQSteinerSystem.hasExactMinSubspaceDist`: intersection dimension
  bound and sharp exact minimum distance $D(C) = 2(l - t + 1)$ for $1 \le t \le l < \dim_F V$.
* `PaperLib.InformationTheory.ncard_mul_qBinom_eq_iff_isQSteinerSystem`,
  `PaperLib.InformationTheory.achieves_wxsBound_iff_isQSteinerSystem`,
  `PaperLib.InformationTheory.maxConstantDimCard_eq_wxsBound_iff_exists_isQSteinerSystem`:
  characterization of WXS-bound equality via $q$-Steiner structures.
* `PaperLib.InformationTheory.isQSteinerSystem_singleton_top`,
  `PaperLib.InformationTheory.isQSteinerSystem_all_subspaces`: trivial $q$-Steiner structures
  $S[t, n, n]_q$ and $S[t, t, n]_q$.
* `PaperLib.InformationTheory.isQSteinerSystem_desarguesianSpread`,
  `PaperLib.InformationTheory.cyclotomicBlockSet_eq_range`,
  `PaperLib.InformationTheory.cyclotomicBlocks_eq_desarguesianSpread`,
  `PaperLib.InformationTheory.exists_isQSteinerSystem_one_mul`,
  `PaperLib.InformationTheory.maxConstantDimCard_mul_eq`: cyclotomic realization of Desarguesian
  spreads $S[1, l, k l]_q$ and exact formula $A_q[k l, 2 l, l] = (q^{k l} - 1) / (q^l - 1)$.

## References

* M. Braun, T. Etzion, P. R. J. Östergård, A. Vardy, and A. Wassermann,
  *Existence of q-Analogs of Steiner Systems*, Forum of Mathematics, Pi (2016),
  doi:10.1017/fmp.2016.5.
* H. Wang, C. Xing, and R. Safavi-Naini, *Linear authentication codes: bounds and constructions*,
  IEEE Transactions on Information Theory **49** (2003), no. 4, 866–872,
  doi:10.1109/TIT.2003.809567.
* S.-T. Xia and F.-W. Fu, *Johnson type bounds on constant dimension codes*,
  Designs, Codes and Cryptography **50** (2009), no. 2, 163–172,
  doi:10.1007/s10623-008-9221-7.
* E. F. Assmus and J. D. Key, *Designs and their Codes*,
  Cambridge University Press, Cambridge, 1992, doi:10.1017/cbo9781316529836.
* R. Lidl and H. Niederreiter, *Finite Fields*,
  Cambridge University Press, Cambridge, 1996, doi:10.1017/cbo9780511525926.

## Tags

coding theory, constant-dimension code, subspace code, Steiner system, spread,
cyclotomic coset, Wang-Xing-Safavi-Naini bound
-/

namespace PaperLib.InformationTheory

open SubspaceCode
open scoped Finset

public section

private lemma nat_sub_one_dvd_pow_sub_one (a k : ℕ) : a - 1 ∣ a ^ k - 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rcases k with _ | k <;> simp
  · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha1
      have hdecomp : a ^ (k + 1) - 1 = a * (a ^ k - 1) + (a - 1) := by
        rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
        have hle : a ≤ a * a ^ k := Nat.le_mul_of_pos_right a hk1
        omega
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_right ih a) dvd_rfl

/-! ### Definition and Transport of $q$-Steiner Systems -/

section SteinerDefs

variable {F V W : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- A collection `C : Set (Submodule F V)` of subspaces is a $q$-Steiner structure
$S[t, l, \dim_F V]_q$ if every block in `C` has $F$-dimension `l` and every `t`-dimensional
subspace of `V` is contained in a unique block of `C`. -/
@[expose]
def IsQSteinerSystem (t l : ℕ) (C : Set (Submodule F V)) : Prop :=
  IsConstantDimCode l C ∧
    ∀ U : Submodule F V, Module.finrank F U = t → ∃! X : Submodule F V, X ∈ C ∧ U ≤ X

/-- Definitional unfolding of `PaperLib.InformationTheory.IsQSteinerSystem`. -/
lemma isQSteinerSystem_def (t l : ℕ) (C : Set (Submodule F V)) :
    IsQSteinerSystem t l C ↔
      IsConstantDimCode l C ∧
        ∀ U : Submodule F V, Module.finrank F U = t →
          ∃! X : Submodule F V, X ∈ C ∧ U ≤ X := by
  rfl

/-- Every $q$-Steiner structure $S[t, l, n]_q$ is a constant-dimension-`l` subspace code. -/
lemma IsQSteinerSystem.isConstantDimCode {t l : ℕ} {C : Set (Submodule F V)}
    (hS : IsQSteinerSystem t l C) : IsConstantDimCode l C :=
  hS.1

/-- Transport of `IsQSteinerSystem` along an $F$-linear equivalence `e : V ≃ₗ[F] W`. -/
theorem IsQSteinerSystem.map {t l : ℕ} {C : Set (Submodule F V)}
    (hS : IsQSteinerSystem t l C) (e : V ≃ₗ[F] W) :
    IsQSteinerSystem t l ((Submodule.map (e : V →ₗ[F] W)) '' C) := by
  refine ⟨hS.1.map e, fun U hU ↦ ?_⟩
  have hpre : Module.finrank F ↥(U.map (e.symm : W →ₗ[F] V)) = t := by
    rw [LinearEquiv.finrank_map_eq, hU]
  rcases hS.2 (U.map (e.symm : W →ₗ[F] V)) hpre with ⟨X, ⟨hXC, hUX⟩, huniq⟩
  refine ⟨X.map (e : V →ₗ[F] W), ⟨⟨X, hXC, rfl⟩, ?_⟩, ?_⟩
  · intro w hw
    have hw' : e.symm w ∈ X := hUX ⟨w, hw, rfl⟩
    exact ⟨e.symm w, hw', e.apply_symm_apply w⟩
  · rintro _ ⟨⟨Y, hYC, rfl⟩, hUY⟩
    have hUY' : U.map (e.symm : W →ₗ[F] V) ≤ Y := by
      rintro v ⟨w, hw, rfl⟩
      rcases hUY hw with ⟨y, hy, hyw⟩
      rw [← hyw]
      change e.symm (e y) ∈ Y
      rwa [e.symm_apply_apply]
    exact congrArg (Submodule.map (e : V →ₗ[F] W)) (huniq Y ⟨hYC, hUY'⟩)

end SteinerDefs

/-! ### Block Count, Intersection Dimension, and Exact Minimum Distance -/

section SteinerProperties

/-- Any two distinct blocks of a $q$-Steiner structure $S[t, l, n]_q$ (`1 ≤ t`) intersect in
dimension at most `t - 1`. -/
theorem IsQSteinerSystem.finrank_inf_le {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {t l : ℕ} (ht1 : 1 ≤ t)
    {C : Set (Submodule F V)} (hS : IsQSteinerSystem t l C)
    {X Y : Submodule F V} (hX : X ∈ C) (hY : Y ∈ C) (hne : X ≠ Y) :
    Module.finrank F ↥(X ⊓ Y) ≤ t - 1 := by
  by_contra hlt
  have hge : t ≤ Module.finrank F ↥(X ⊓ Y) := by omega
  rcases Submodule.exists_le_and_finrank_eq (X ⊓ Y) hge with ⟨U, hU_inf, hU_dim⟩
  rcases hS.2 U hU_dim with ⟨Z, _, huniq⟩
  have hXZ : X = Z := huniq X ⟨hX, hU_inf.trans inf_le_left⟩
  have hYZ : Y = Z := huniq Y ⟨hY, hU_inf.trans inf_le_right⟩
  exact hne (hXZ.trans hYZ.symm)

/-- Every $q$-Steiner structure $S[t, l, n]_q$ with `1 ≤ t ≤ l` has minimum subspace distance at
least `2 * (l - t + 1)`. -/
theorem IsQSteinerSystem.isMinDistSubspaceCode {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {t l : ℕ} (ht1 : 1 ≤ t) (htl : t ≤ l)
    {C : Set (Submodule F V)} (hS : IsQSteinerSystem t l C) :
    IsMinDistSubspaceCode (2 * (l - t + 1)) C := by
  rw [isMinDistSubspaceCode_two_mul_iff_finrank_inf_le (by omega) hS.1]
  intro X hX Y hY hne
  have hle := hS.finrank_inf_le ht1 hX hY hne
  omega

/-- Sharp exact minimum distance of non-trivial $q$-Steiner structures: whenever `1 ≤ t ≤ l` and
`l < Module.finrank F V`, every $q$-Steiner structure $S[t, l, \dim_F V]_q$ has *exact* minimum
subspace distance `2 * (l - t + 1)`. -/
theorem IsQSteinerSystem.hasExactMinSubspaceDist {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {t l : ℕ}
    (ht1 : 1 ≤ t) (htl : t ≤ l) (hln_lt : l < Module.finrank F V)
    {C : Set (Submodule F V)} (hS : IsQSteinerSystem t l C) :
    HasExactMinSubspaceDist (2 * (l - t + 1)) C := by
  refine ⟨hS.isMinDistSubspaceCode ht1 htl, ?_⟩
  have ht_top : t ≤ Module.finrank F (⊤ : Submodule F V) := by
    rw [finrank_top]; omega
  rcases Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) ht_top with ⟨U₀, _, hU₀_dim⟩
  rcases hS.2 U₀ hU₀_dim with ⟨X₁, ⟨hX₁C, _⟩, _⟩
  have hX₁_dim : Module.finrank F X₁ = l := hS.1 X₁ hX₁C
  have ht1_le : t - 1 ≤ Module.finrank F X₁ := by omega
  rcases Submodule.exists_le_and_finrank_eq X₁ ht1_le with ⟨W₀, hW₀X₁, hW₀_dim⟩
  have hex_out : ∃ v : V, v ∉ X₁ := by
    by_contra hall
    have htop_eq : X₁ = ⊤ := eq_top_iff.mpr fun v _ ↦ not_not.mp fun hv ↦ hall ⟨v, hv⟩
    rw [htop_eq, finrank_top] at hX₁_dim
    omega
  rcases hex_out with ⟨v, hvX₁⟩
  have hvW₀ : v ∉ W₀ := fun hv ↦ hvX₁ (hW₀X₁ hv)
  let U₂ : Submodule F V := W₀ ⊔ (F ∙ v)
  have hU₂_dim : Module.finrank F U₂ = t := by
    rw [Submodule.finrank_sup_span_singleton hvW₀, hW₀_dim]
    omega
  rcases hS.2 U₂ hU₂_dim with ⟨X₂, ⟨hX₂C, hU₂X₂⟩, _⟩
  have hne : X₁ ≠ X₂ := by
    intro heq
    apply hvX₁
    rw [heq]
    exact hU₂X₂ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
  have hW₀_inf : W₀ ≤ X₁ ⊓ X₂ := le_inf hW₀X₁ (le_sup_left.trans hU₂X₂)
  have hinf_ge : t - 1 ≤ Module.finrank F ↥(X₁ ⊓ X₂) :=
    hW₀_dim ▸ Submodule.finrank_mono hW₀_inf
  have hinf_le : Module.finrank F ↥(X₁ ⊓ X₂) ≤ t - 1 :=
    hS.finrank_inf_le ht1 hX₁C hX₂C hne
  have hinf_eq : Module.finrank F ↥(X₁ ⊓ X₂) = t - 1 := le_antisymm hinf_le hinf_ge
  refine ⟨X₁, hX₁C, X₂, hX₂C, hne, ?_⟩
  rw [subspaceDist_eq_two_mul_sub_of_finrank_eq hX₁_dim (hS.1 X₂ hX₂C), hinf_eq]
  omega

/-- Cleared-denominator block-count identity for $q$-Steiner structures over a finite division
ring `F` of cardinality $q = |F|$: if `dim_F V = n`, then $|C| \binom{l}{t}_q = \binom{n}{t}_q$. -/
theorem IsQSteinerSystem.ncard_mul_qBinom_eq {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {t l n : ℕ}
    (hn : Module.finrank F V = n) {C : Set (Submodule F V)} (hS : IsQSteinerSystem t l C) :
    C.ncard * qBinom (Nat.card F) l t = qBinom (Nat.card F) n t := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  let FC : Finset (Submodule F V) := C.toFinset
  let T : Finset (Submodule F V) :=
    Finset.univ.filter fun U : Submodule F V ↦ Module.finrank F U = t
  let shadow (X : Submodule F V) : Finset (Submodule F V) :=
    Finset.univ.filter fun U : Submodule F V ↦ U ≤ X ∧ Module.finrank F U = t
  have hdisj : (FC : Set (Submodule F V)).PairwiseDisjoint shadow := by
    intro X hX Y hY hne
    refine Finset.disjoint_left.mpr fun U hUX hUY ↦ ?_
    simp only [shadow, Finset.mem_filter, Finset.mem_univ, true_and] at hUX hUY
    rcases hS.2 U hUX.2 with ⟨Z, _, huniq⟩
    exact hne ((huniq X ⟨Set.mem_toFinset.mp hX, hUX.1⟩).trans
      (huniq Y ⟨Set.mem_toFinset.mp hY, hUY.1⟩).symm)
  have hbiUnion : FC.biUnion shadow = T := by
    ext U
    simp only [FC, shadow, T, Finset.mem_biUnion, Set.mem_toFinset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, _, _, hUt⟩ ↦ hUt, fun hUt ↦ ?_⟩
    rcases hS.2 U hUt with ⟨X, ⟨hXC, hUX⟩, _⟩
    exact ⟨X, hXC, hUX, hUt⟩
  have hshadow_card : ∀ X ∈ FC, #(shadow X) = qBinom (Nat.card F) l t := by
    intro X hX
    rw [Submodule.card_le_and_finrank_eq X t, hS.1 X (Set.mem_toFinset.mp hX),
      Nat.card_eq_fintype_card]
  have hT_card : #T = qBinom (Nat.card F) n t := by
    rw [Submodule.card_finrank_eq t, hn, Nat.card_eq_fintype_card]
  calc C.ncard * qBinom (Nat.card F) l t
      = #FC * qBinom (Nat.card F) l t := by rw [Set.ncard_eq_toFinset_card' C]
    _ = ∑ X ∈ FC, #(shadow X) := by
        rw [Finset.sum_congr rfl hshadow_card, Finset.sum_const, smul_eq_mul]
    _ = #(FC.biUnion shadow) := (Finset.card_biUnion hdisj).symm
    _ = #T := congrArg Finset.card hbiUnion
    _ = qBinom (Nat.card F) n t := hT_card

/-- Necessary divisibility condition for existence of an $S[t, l, n]_q$:
$\binom{l}{t}_q \mid \binom{n}{t}_q$. -/
theorem IsQSteinerSystem.qBinom_dvd_of_le {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {t l n : ℕ}
    (hn : Module.finrank F V = n) {C : Set (Submodule F V)} (hS : IsQSteinerSystem t l C) :
    qBinom (Nat.card F) l t ∣ qBinom (Nat.card F) n t :=
  ⟨C.ncard, ((mul_comm _ _).trans (hS.ncard_mul_qBinom_eq hn)).symm⟩

/-- Exact natural-number quotient formula for the block count of an $S[t, l, n]_q$ (`t ≤ l`):
$|C| = \binom{n}{t}_q / \binom{l}{t}_q$. -/
theorem IsQSteinerSystem.ncard_eq_div {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {t l n : ℕ}
    (hn : Module.finrank F V = n) (htl : t ≤ l)
    {C : Set (Submodule F V)} (hS : IsQSteinerSystem t l C) :
    C.ncard = qBinom (Nat.card F) n t / qBinom (Nat.card F) l t := by
  have hpos : 0 < qBinom (Nat.card F) l t := Nat.qBinom_pos (Nat.card F) htl
  rw [← hS.ncard_mul_qBinom_eq hn, Nat.mul_div_cancel _ hpos]

/-- Exact real-ratio formula for the block count of an $S[t, l, n]_q$ (`t ≤ l`):
$(|C| : \mathbb{R}) = \binom{n}{t}_q / \binom{l}{t}_q$. -/
theorem IsQSteinerSystem.ncard_coe_real_eq {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {t l n : ℕ}
    (hn : Module.finrank F V = n) (htl : t ≤ l)
    {C : Set (Submodule F V)} (hS : IsQSteinerSystem t l C) :
    (C.ncard : ℝ) =
      ((qBinom (Nat.card F) n t : ℕ) : ℝ) / ((qBinom (Nat.card F) l t : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((qBinom (Nat.card F) l t : ℕ) : ℝ) := by
    exact_mod_cast Nat.qBinom_pos (Nat.card F) htl
  rw [eq_div_iff hpos.ne']
  exact_mod_cast hS.ncard_mul_qBinom_eq hn

end SteinerProperties

/-! ### Equivalence Between WXS-Bound Equality and $q$-Steiner Structures -/

section WxsEquality

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Cleared-denominator characterization of constant-dimension codes achieving the
Wang–Xing–Safavi-Naini bound: for `δ ≤ l` (`n = dim_F V`) and any constant-dimension-`l`
code `C` of minimum distance at least `2 * δ`,
$|C| \binom{l}{l - \delta + 1}_q = \binom{n}{l - \delta + 1}_q$ iff `C` is a
$q$-Steiner structure $S[l - \delta + 1, l, n]_q$. -/
theorem ncard_mul_qBinom_eq_iff_isQSteinerSystem {n δ l : ℕ}
    (hn : Module.finrank F V = n) (hδl : δ ≤ l)
    {C : Set (Submodule F V)} (hdim : IsConstantDimCode l C)
    (hd : IsMinDistSubspaceCode (2 * δ) C) :
    C.ncard * qBinom (Nat.card F) l (l - δ + 1) = qBinom (Nat.card F) n (l - δ + 1) ↔
      IsQSteinerSystem (l - δ + 1) l C := by
  refine ⟨fun heq ↦ ⟨hdim, ?_⟩, fun hS ↦ hS.ncard_mul_qBinom_eq hn⟩
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  let t : ℕ := l - δ + 1
  let FC : Finset (Submodule F V) := C.toFinset
  let T : Finset (Submodule F V) :=
    Finset.univ.filter fun U : Submodule F V ↦ Module.finrank F U = t
  let shadow (X : Submodule F V) : Finset (Submodule F V) :=
    Finset.univ.filter fun U : Submodule F V ↦ U ≤ X ∧ Module.finrank F U = t
  have hpair_unique : ∀ U : Submodule F V, Module.finrank F U = t →
      ∀ X ∈ C, ∀ Y ∈ C, U ≤ X → U ≤ Y → X = Y := by
    intro U hUt X hX Y hY hUX hUY
    by_contra hne
    have hdim_inf : t ≤ Module.finrank F ↥(X ⊓ Y) :=
      hUt ▸ Submodule.finrank_mono (le_inf hUX hUY)
    have hinf_ub :=
      (isMinDistSubspaceCode_two_mul_iff_finrank_inf_le hδl hdim).mp hd X hX Y hY hne
    omega
  have hdisj : (FC : Set (Submodule F V)).PairwiseDisjoint shadow := by
    intro X hX Y hY hne
    refine Finset.disjoint_left.mpr fun U hUX hUY ↦ ?_
    simp only [shadow, Finset.mem_filter, Finset.mem_univ, true_and] at hUX hUY
    exact hne (hpair_unique U hUX.2 X (Set.mem_toFinset.mp hX) Y (Set.mem_toFinset.mp hY)
      hUX.1 hUY.1)
  have hsub : FC.biUnion shadow ⊆ T := by
    intro U hU
    rcases Finset.mem_biUnion.mp hU with ⟨_, _, hUX⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ U, (Finset.mem_filter.mp hUX).2.2⟩
  have hshadow_card : ∀ X ∈ FC, #(shadow X) = qBinom (Nat.card F) l t := by
    intro X hX
    rw [Submodule.card_le_and_finrank_eq X t, hdim X (Set.mem_toFinset.mp hX),
      Nat.card_eq_fintype_card]
  have hT_card : #T = qBinom (Nat.card F) n t := by
    rw [Submodule.card_finrank_eq t, hn, Nat.card_eq_fintype_card]
  have hbi_card : #(FC.biUnion shadow) = #T := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hshadow_card, Finset.sum_const,
      smul_eq_mul, ← Set.ncard_eq_toFinset_card' C, hT_card]
    exact heq
  have hbi_eq : FC.biUnion shadow = T :=
    Finset.eq_of_subset_of_card_le hsub hbi_card.symm.le
  intro U hUt
  have hUT : U ∈ FC.biUnion shadow := by
    rw [hbi_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ U, hUt⟩
  rcases Finset.mem_biUnion.mp hUT with ⟨X, hX_FC, hUX_sh⟩
  have hXC : X ∈ C := Set.mem_toFinset.mp hX_FC
  have hUX : U ≤ X := (Finset.mem_filter.mp hUX_sh).2.1
  exact ⟨X, ⟨hXC, hUX⟩, fun Y ⟨hYC, hUY⟩ ↦ hpair_unique U hUt Y hYC X hXC hUY hUX⟩

/-- Real-ratio characterization of constant-dimension codes achieving the
Wang–Xing–Safavi-Naini bound: for `1 ≤ δ ≤ l` (`n = dim_F V`), a constant-dimension-`l` code `C`
of minimum distance at least `2 * δ` satisfies
$|C| = \binom{n}{l - \delta + 1}_q / \binom{l}{l - \delta + 1}_q$ if and only if `C` is a
$q$-Steiner structure $S[l - \delta + 1, l, n]_q$. -/
theorem achieves_wxsBound_iff_isQSteinerSystem {n δ l : ℕ}
    (hn : Module.finrank F V = n) (hδ1 : 1 ≤ δ) (hδl : δ ≤ l)
    {C : Set (Submodule F V)} (hdim : IsConstantDimCode l C)
    (hd : IsMinDistSubspaceCode (2 * δ) C) :
    (C.ncard : ℝ) =
        ((qBinom (Nat.card F) n (l - δ + 1) : ℕ) : ℝ) /
          ((qBinom (Nat.card F) l (l - δ + 1) : ℕ) : ℝ) ↔
      IsQSteinerSystem (l - δ + 1) l C := by
  have hden_pos : (0 : ℝ) < ((qBinom (Nat.card F) l (l - δ + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.qBinom_pos (Nat.card F) (by omega : l - δ + 1 ≤ l)
  rw [eq_div_iff hden_pos.ne', ← ncard_mul_qBinom_eq_iff_isQSteinerSystem hn hδl hdim hd]
  norm_cast

end WxsEquality

section WxsExtremal

/-- Extremal WXS-bound equality criterion: for `1 ≤ δ ≤ l`,
$A_q[n, 2\delta, l] = \binom{n}{l - \delta + 1}_q / \binom{l}{l - \delta + 1}_q$ holds if and
only if a $q$-Steiner structure $S[l - \delta + 1, l, n]_q$ exists in `Fin n → F`. -/
theorem maxConstantDimCard_eq_wxsBound_iff_exists_isQSteinerSystem
    (F : Type*) [DivisionRing F] [Finite F] {n δ l : ℕ}
    (hδ1 : 1 ≤ δ) (hδl : δ ≤ l) :
    (maxConstantDimCard F n (2 * δ) l : ℝ) =
        ((qBinom (Nat.card F) n (l - δ + 1) : ℕ) : ℝ) /
          ((qBinom (Nat.card F) l (l - δ + 1) : ℕ) : ℝ) ↔
      ∃ C : Set (Submodule F (Fin n → F)), IsQSteinerSystem (l - δ + 1) l C := by
  have hn_dim : Module.finrank F (Fin n → F) = n := by rw [Module.finrank_pi, Fintype.card_fin]
  refine ⟨fun heq ↦ ?_, fun ⟨C, hS⟩ ↦ ?_⟩
  · rcases exists_isOptimalConstantDimCode F (Fin n → F) (2 * δ) l with ⟨C, hdim, hd, hcard⟩
    rw [maxConstantDimCard_def, ← hcard] at heq
    exact ⟨C, (achieves_wxsBound_iff_isQSteinerSystem hn_dim hδ1 hδl hdim hd).mp heq⟩
  · apply le_antisymm (maxConstantDimCard_le_wxsBound F hδ1 hδl)
    have hmin : IsMinDistSubspaceCode (2 * δ) C := by
      have h := hS.isMinDistSubspaceCode (by omega : 1 ≤ l - δ + 1) (by omega : l - δ + 1 ≤ l)
      rwa [(by omega : l - (l - δ + 1) + 1 = δ)] at h
    have hle : C.ncard ≤ maxConstantDimCard F n (2 * δ) l :=
      ncard_le_maxConstantDimCard hn_dim hS.1 hmin
    rw [← hS.ncard_coe_real_eq hn_dim (by omega)]
    exact_mod_cast hle

end WxsExtremal

/-! ### Trivial Steiner Structures, Desarguesian & Cyclotomic Spreads, and $A_q[k l, 2 l, l]$ -/

section ConstructionsAndSpreads

/-- Trivial $q$-Steiner structure $S[t, n, n]_q$: when `dim_F V = n`, the singleton `{⊤}` is an
$S[t, n, n]_q$ for every `t` (in particular for `t ≤ n`). -/
theorem isQSteinerSystem_singleton_top {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] {t n : ℕ}
    (hn : Module.finrank F V = n) :
    IsQSteinerSystem t n ({⊤} : Set (Submodule F V)) := by
  refine ⟨fun X hX ↦ ?_, fun U _ ↦ ⟨⊤, ⟨Set.mem_singleton ⊤, le_top⟩, fun X ⟨hX, _⟩ ↦ hX⟩⟩
  rw [Set.mem_singleton_iff.mp hX, finrank_top, hn]

/-- Trivial $q$-Steiner structure $S[t, t, n]_q$: the Grassmannian `{ X : Submodule F V |
Module.finrank F X = t }` of all `t`-subspaces is an $S[t, t, n]_q$ for every `t : ℕ`. -/
theorem isQSteinerSystem_all_subspaces {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (t : ℕ) :
    IsQSteinerSystem t t { X : Submodule F V | Module.finrank F X = t } := by
  refine ⟨fun _ hX ↦ hX, fun U hUt ↦ ⟨U, ⟨hUt, le_rfl⟩, fun X ⟨hXt, hUX⟩ ↦ ?_⟩⟩
  exact (Submodule.eq_of_le_of_finrank_eq hUX (hUt.trans hXt.symm)).symm

/-- For a tower of division rings `F` and `E` acting on `L` (`[IsScalarTower F E L]`), the `F`-line
dilation map `a ↦ a • x` as an `F`-linear map `E →ₗ[F] L`. -/
@[expose]
def towerLineMap (F E L : Type*) [DivisionRing F] [DivisionRing E] [AddCommGroup L]
    [Module F E] [Module E L] [Module F L] [IsScalarTower F E L] (x : L) : E →ₗ[F] L where
  toFun a := a • x
  map_add' a b := add_smul a b x
  map_smul' c a := by simp [smul_assoc]

/-- Evaluation of `PaperLib.InformationTheory.towerLineMap` at an element `a : E`. -/
@[simp]
lemma towerLineMap_apply {F E L : Type*} [DivisionRing F] [DivisionRing E] [AddCommGroup L]
    [Module F E] [Module E L] [Module F L] [IsScalarTower F E L] (x : L) (a : E) :
    towerLineMap F E L x a = a • x :=
  rfl

/-- The Desarguesian spread of `L` over `(F, E)`, consisting of the `F`-subspaces
`LinearMap.range (towerLineMap F E L x) = E • x` for all nonzero vectors `x ≠ 0` in `L`. -/
@[expose]
def desarguesianSpread (F E L : Type*) [DivisionRing F] [DivisionRing E] [AddCommGroup L]
    [Module F E] [Module E L] [Module F L] [IsScalarTower F E L] : Set (Submodule F L) :=
  { B : Submodule F L | ∃ x : L, x ≠ 0 ∧ B = LinearMap.range (towerLineMap F E L x) }

/-- Definitional unfolding of `PaperLib.InformationTheory.desarguesianSpread`. -/
lemma desarguesianSpread_def (F E L : Type*) [DivisionRing F] [DivisionRing E] [AddCommGroup L]
    [Module F E] [Module E L] [Module F L] [IsScalarTower F E L] :
    desarguesianSpread F E L =
      { B : Submodule F L | ∃ x : L, x ≠ 0 ∧ B = LinearMap.range (towerLineMap F E L x) } := by
  rfl

/-- Membership characterization for `PaperLib.InformationTheory.desarguesianSpread`. -/
lemma mem_desarguesianSpread_iff {F E L : Type*} [DivisionRing F] [DivisionRing E]
    [AddCommGroup L] [Module F E] [Module E L] [Module F L] [IsScalarTower F E L]
    {B : Submodule F L} :
    B ∈ desarguesianSpread F E L ↔
      ∃ x : L, x ≠ 0 ∧ B = LinearMap.range (towerLineMap F E L x) :=
  Iff.rfl

/-- Over any division-ring tower `(F, E, L)` with `[NoZeroSMulDivisors E L]` and `dim_F E = l`,
`desarguesianSpread F E L` is a $q$-Steiner structure $S[1, l, \dim_F L]_q$ (i.e., an `l`-spread
partitioning the `1`-dimensional `F`-subspaces of `L`). -/
theorem isQSteinerSystem_desarguesianSpread {F E L : Type*} [DivisionRing F] [DivisionRing E]
    [AddCommGroup L] [Module F E] [Module E L] [Module F L] [IsScalarTower F E L]
    [NoZeroSMulDivisors E L] {l : ℕ} (hl : Module.finrank F E = l) :
    IsQSteinerSystem 1 l (desarguesianSpread F E L) := by
  have hinj : ∀ {x : L}, x ≠ 0 → Function.Injective (towerLineMap F E L x) := by
    intro x hx a b hab
    have hsub : (a - b) • x = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hab
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx)
  refine ⟨?_, fun U hU1 ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.finrank_range_of_inj (hinj hx), hl]
  · have : FiniteDimensional F U := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank F U)
    have hU_ne : (U : Submodule F L) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hU1
      exact one_ne_zero hU1.symm
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hU_ne with ⟨u, huU, hu0⟩
    have hspan_eq : (F ∙ u) = U := by
      have hle : (F ∙ u) ≤ U := (Submodule.span_singleton_le_iff_mem u U).mpr huU
      exact Submodule.eq_of_le_of_finrank_eq hle ((finrank_span_singleton hu0).trans hU1.symm)
    have hu_in : U ≤ LinearMap.range (towerLineMap F E L u) := by
      rw [← hspan_eq, Submodule.span_singleton_le_iff_mem]
      exact ⟨1, one_smul E u⟩
    refine ⟨LinearMap.range (towerLineMap F E L u), ⟨⟨u, hu0, rfl⟩, hu_in⟩, ?_⟩
    rintro _ ⟨⟨x, _, rfl⟩, hUX⟩
    rcases hUX huU with ⟨a, rfl⟩
    have ha0 : a ≠ 0 := fun ha ↦ hu0 (by simp [ha])
    ext z
    simp only [LinearMap.mem_range, towerLineMap_apply]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b * a⁻¹, by rw [← hb, mul_smul, inv_smul_smul₀ ha0]⟩,
      fun ⟨b, hb⟩ ↦ ⟨b * a, by rw [← hb, mul_smul]⟩⟩

/-- Cyclotomic coset $C_i = \alpha^i \langle \alpha^e \rangle \subseteq L$ of order `e` associated
to a unit `α : Lˣ` and coset index `i : ℕ`. -/
@[expose]
def cyclotomicCoset {L : Type*} [Field L] (α : Lˣ) (e i : ℕ) : Set L :=
  { z : L | ∃ j : ℤ, z = ((α ^ i * (α ^ e) ^ j : Lˣ) : L) }

/-- Membership characterization for `PaperLib.InformationTheory.cyclotomicCoset`. -/
lemma mem_cyclotomicCoset_iff {L : Type*} [Field L] {α : Lˣ} {e i : ℕ} {z : L} :
    z ∈ cyclotomicCoset α e i ↔ ∃ j : ℤ, z = ((α ^ i * (α ^ e) ^ j : Lˣ) : L) :=
  Iff.rfl

/-- Augmented cyclotomic subspace carrier $E_i = C_i \cup \{0\} \subseteq L$. -/
@[expose]
def cyclotomicBlockSet {L : Type*} [Field L] (α : Lˣ) (e i : ℕ) : Set L :=
  cyclotomicCoset α e i ∪ {0}

/-- Zero belongs to every augmented cyclotomic block set `cyclotomicBlockSet α e i`. -/
@[simp]
lemma zero_mem_cyclotomicBlockSet {L : Type*} [Field L] (α : Lˣ) (e i : ℕ) :
    (0 : L) ∈ cyclotomicBlockSet α e i :=
  Or.inr rfl

/-- Cyclotomic-coset subspace identity: for any finite-field tower
`F / E / L` with `[E : F] = l ≥ 1`, `[L : E] = k ≥ 1`, primitive element `α : Lˣ`
(`∀ u : Lˣ, u ∈ Subgroup.zpowers α`), and $e = (q^{k l} - 1) / (q^l - 1)$ (`q = Nat.card F`),
each augmented cyclotomic coset $E_i = C_i \cup \{0\}$ equals the `F`-subspace
`LinearMap.range (towerLineMap F E L ((α ^ i : Lˣ) : L))` (in particular, $E_0 = E$). -/
theorem cyclotomicBlockSet_eq_range {F E L : Type*} [Field F] [Finite F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hE : Module.finrank F E = l) (hL : Module.finrank E L = k)
    {α : Lˣ} (hprim : ∀ u : Lˣ, u ∈ Subgroup.zpowers α) (i : ℕ) :
    cyclotomicBlockSet α ((Nat.card F ^ (k * l) - 1) / (Nat.card F ^ l - 1)) i =
      (LinearMap.range (towerLineMap F E L ((α ^ i : Lˣ) : L)) : Set L) := by
  classical
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional E L := Module.finite_of_finrank_pos (by omega)
  have : Finite E := Module.finite_of_finite F
  have : Finite L := Module.finite_of_finite E
  cases nonempty_fintype E
  cases nonempty_fintype L
  set q : ℕ := Nat.card F
  have hq : 2 ≤ q := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  have hcard_E : Nat.card E = q ^ l := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hE]
  have hFL_dim : Module.finrank F L = k * l := by
    have hmul := Module.finrank_mul_finrank F E L
    rw [hE, hL, mul_comm] at hmul
    exact hmul.symm
  have hcard_L : Nat.card L = q ^ (k * l) := by
    have : FiniteDimensional F L := Module.Finite.trans E L
    rw [Module.natCard_eq_pow_finrank (K := F) (V := L), hFL_dim]
  set d : ℕ := q ^ l - 1
  set N : ℕ := q ^ (k * l) - 1
  set e : ℕ := N / d
  have hd_pos : 0 < d := by
    have : 1 < q ^ l := one_lt_pow₀ (by omega) (by omega)
    dsimp [d]; omega
  have hN_pos : 0 < N := by
    have : 1 < q ^ (k * l) := one_lt_pow₀ (by omega) (by positivity)
    dsimp [N]; omega
  have hd_dvd_N : d ∣ N := by
    dsimp [d, N]
    rw [mul_comm k l, pow_mul]
    exact nat_sub_one_dvd_pow_sub_one (q ^ l) k
  have he_pos : 0 < e := Nat.div_pos (Nat.le_of_dvd hN_pos hd_dvd_N) hd_pos
  have he_mul : e * d = N := Nat.div_mul_cancel hd_dvd_N
  have hcard_Ex : Nat.card Eˣ = d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcard_E]
  have hcard_Lx : Nat.card Lˣ = N := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcard_L]
  have hzpow_top : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun u _ ↦ hprim u
  have hord_α : orderOf α = N := by
    rw [orderOf_eq_card_of_zpowers_eq_top hzpow_top, Nat.card_eq_fintype_card,
      ← hcard_Lx, Nat.card_eq_fintype_card]
  let K_ker : Subgroup Lˣ := (powMonoidHom d : Lˣ →* Lˣ).ker
  have hker_card : Nat.card K_ker = d := by
    rw [IsCyclic.card_powMonoidHom_ker, hcard_Lx, Nat.gcd_eq_right hd_dvd_N]
  have hzpow_le : Subgroup.zpowers (α ^ e) ≤ K_ker := by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker, powMonoidHom_apply, ← pow_mul, he_mul,
      ← hord_α, pow_orderOf_eq_one]
  have hord_αe : Nat.card (Subgroup.zpowers (α ^ e)) = d := by
    have he_dvd : e ∣ N := ⟨d, he_mul.symm⟩
    rw [Nat.card_zpowers, orderOf_pow' α he_pos.ne', hord_α, Nat.gcd_eq_right he_dvd,
      Nat.div_eq_of_eq_mul_right he_pos he_mul.symm]
  have hzpow_eq_ker : Subgroup.zpowers (α ^ e) = K_ker :=
    Subgroup.eq_of_le_of_card_ge hzpow_le (by rw [hord_αe, hker_card])
  let φ_units : Eˣ →* Lˣ := Units.map (algebraMap E L).toMonoidHom
  have hφ_inj : Function.Injective φ_units :=
    Units.map_injective (RingHom.injective (algebraMap E L))
  have hrange_le : φ_units.range ≤ K_ker := by
    rintro _ ⟨u, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow, ← hcard_Ex,
      Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
  have hrange_card : Nat.card φ_units.range = d := by
    rw [← hcard_Ex]
    exact Nat.card_congr (Equiv.ofInjective φ_units hφ_inj).symm
  have hrange_eq_zpow : φ_units.range = Subgroup.zpowers (α ^ e) :=
    (Subgroup.eq_of_le_of_card_ge hrange_le (by rw [hrange_card, hker_card])).trans
      hzpow_eq_ker.symm
  ext z
  simp only [cyclotomicBlockSet, cyclotomicCoset, Set.mem_union,
    Set.mem_singleton_iff, SetLike.mem_coe, LinearMap.mem_range, towerLineMap_apply]
  refine ⟨?_, ?_⟩
  · rintro (⟨j, rfl⟩ | rfl)
    · have hmem : (α ^ e) ^ j ∈ φ_units.range := by
        rw [hrange_eq_zpow]
        exact Subgroup.zpow_mem_zpowers (α ^ e) j
      rcases hmem with ⟨u, hu⟩
      refine ⟨(u : E), ?_⟩
      rw [Algebra.smul_def, mul_comm]
      have hu' : ((φ_units u : Lˣ) : L) = (((α ^ e) ^ j : Lˣ) : L) := congrArg Units.val hu
      simpa [φ_units] using congrArg (((α ^ i : Lˣ) : L) * ·) hu'
    · exact ⟨0, zero_smul E _⟩
  · rintro ⟨a, rfl⟩
    by_cases ha0 : a = 0
    · right; simp [ha0]
    · left
      let u : Eˣ := Units.mk0 a ha0
      have hmem : φ_units u ∈ Subgroup.zpowers (α ^ e) := by
        rw [← hrange_eq_zpow]
        exact ⟨u, rfl⟩
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [Algebra.smul_def, mul_comm]
      have hj' : (((α ^ e) ^ j : Lˣ) : L) = ((φ_units u : Lˣ) : L) := congrArg Units.val hj
      simpa [φ_units, u] using (congrArg (((α ^ i : Lˣ) : L) * ·) hj').symm

/-- Under the hypotheses of `cyclotomicBlockSet_eq_range`, the `e` cyclotomic blocks
$E_0, E_1, \dots, E_{e-1}$ sweep out the entire `desarguesianSpread F E L`. -/
theorem cyclotomicBlocks_eq_desarguesianSpread {F E L : Type*} [Field F] [Finite F]
    [Field E] [Field L] [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hE : Module.finrank F E = l) (hL : Module.finrank E L = k)
    {α : Lˣ} (hprim : ∀ u : Lˣ, u ∈ Subgroup.zpowers α) :
    { B : Submodule F L | ∃ i < (Nat.card F ^ (k * l) - 1) / (Nat.card F ^ l - 1),
        (B : Set L) = cyclotomicBlockSet α
          ((Nat.card F ^ (k * l) - 1) / (Nat.card F ^ l - 1)) i } =
      desarguesianSpread F E L := by
  set q : ℕ := Nat.card F
  set d : ℕ := q ^ l - 1
  set N : ℕ := q ^ (k * l) - 1
  set e : ℕ := N / d
  have hq : 2 ≤ q := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  have hd_dvd_N : d ∣ N := by
    dsimp [d, N]
    rw [mul_comm k l, pow_mul]
    exact nat_sub_one_dvd_pow_sub_one (q ^ l) k
  have he_pos : 0 < e := by
    have hd_pos : 0 < d := by
      have : 1 < q ^ l := one_lt_pow₀ (by omega) (by omega)
      dsimp [d]; omega
    have hd_le : d ≤ N := Nat.le_of_dvd (by
      have : 1 < q ^ (k * l) := one_lt_pow₀ (by omega) (by positivity)
      dsimp [N]; omega) hd_dvd_N
    exact Nat.div_pos hd_le hd_pos
  ext B
  dsimp only [desarguesianSpread]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _, hB_set⟩
    rw [cyclotomicBlockSet_eq_range hk hl hE hL hprim i] at hB_set
    exact ⟨((α ^ i : Lˣ) : L), Units.ne_zero _, SetLike.coe_injective hB_set⟩
  · rintro ⟨x, hx0, rfl⟩
    let ux : Lˣ := Units.mk0 x hx0
    rcases Subgroup.mem_zpowers_iff.mp (hprim ux) with ⟨m, hm⟩
    have he_int : (0 : ℤ) < (e : ℤ) := by exact_mod_cast he_pos
    let r : ℕ := (m % (e : ℤ)).toNat
    set q_div : ℤ := m / (e : ℤ)
    have hr_nonneg : 0 ≤ m % (e : ℤ) := Int.emod_nonneg m he_int.ne'
    have hr_lt_int : m % (e : ℤ) < (e : ℤ) := Int.emod_lt_of_pos m he_int
    have hr_lt : r < e := by
      have : (r : ℤ) < (e : ℤ) := by rwa [Int.toNat_of_nonneg hr_nonneg]
      exact_mod_cast this
    have hm_decomp : m = (r : ℤ) + (e : ℤ) * q_div := by
      have hdiv : m % (e : ℤ) + (e : ℤ) * q_div = m := Int.emod_add_mul_ediv m (e : ℤ)
      have hr_eq : (r : ℤ) = m % (e : ℤ) := Int.toNat_of_nonneg hr_nonneg
      linarith
    refine ⟨r, hr_lt, ?_⟩
    rw [cyclotomicBlockSet_eq_range hk hl hE hL hprim r]
    apply congrArg SetLike.coe
    have hux_eq : ux = α ^ r * (α ^ e) ^ q_div := by
      rw [← hm, hm_decomp, zpow_add, zpow_natCast, zpow_mul, zpow_natCast]
    have hx_mem : x ∈ cyclotomicBlockSet α e r := by
      left
      exact ⟨q_div, congrArg Units.val hux_eq⟩
    rw [cyclotomicBlockSet_eq_range hk hl hE hL hprim r] at hx_mem
    rcases hx_mem with ⟨a, ha⟩
    rw [towerLineMap_apply] at ha
    have ha0 : a ≠ 0 := fun ha0 ↦ hx0 (by rw [← ha, ha0, zero_smul])
    ext z
    simp only [LinearMap.mem_range, towerLineMap_apply]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b * a, by rw [← hb, ← ha, mul_smul]⟩,
      fun ⟨b, hb⟩ ↦ ⟨b * a⁻¹, by rw [← hb, ← ha, mul_smul, inv_smul_smul₀ ha0]⟩⟩

private lemma exists_isQSteinerSystem_of_tower (F E L : Type*) [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hE_dim : Module.finrank F E = l) (hL_dim : Module.finrank E L = k) :
    ∃ C : Set (Submodule F (Fin (k * l) → F)), IsQSteinerSystem 1 l C := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional E L := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional F L := Module.Finite.trans E L
  have hFL_dim : Module.finrank F L = k * l := by
    have h := Module.finrank_mul_finrank F E L
    rw [hE_dim, hL_dim, mul_comm] at h
    exact h.symm
  have hspread : IsQSteinerSystem 1 l (desarguesianSpread F E L) :=
    isQSteinerSystem_desarguesianSpread hE_dim
  let e1 : L ≃ₗ[F] (Fin (Module.finrank F L) → F) := (Module.finBasis F L).equivFun
  let e2 : (Fin (Module.finrank F L) → F) ≃ₗ[F] (Fin (k * l) → F) :=
    LinearEquiv.piCongrLeft F (fun _ ↦ F) (finCongr hFL_dim)
  exact ⟨_, hspread.map (e1.trans e2)⟩

private lemma exists_isQSteinerSystem_one_mul_char (F : Type*) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ C : Set (Submodule F (Fin (k * l) → F)), IsQSteinerSystem 1 l C := by
  have : NeZero l := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  let E := FiniteField.Extension F p l
  have : CharP E p := charP_of_injective_algebraMap' F p
  let L := FiniteField.Extension E p k
  let algFL : Algebra F L := RingHom.toAlgebra ((algebraMap E L).comp (algebraMap F E))
  have hst : @IsScalarTower F E L _ _ _ :=
    @IsScalarTower.of_algebraMap_eq' F E L _ _ _ _ _ algFL rfl
  exact @exists_isQSteinerSystem_of_tower F E L _ _ _ _ _ algFL hst k l hk hl
    (FiniteField.finrank_extension F p l) (FiniteField.finrank_extension E p k)

/-- Over every finite field `F` and for all `1 ≤ k` and `1 ≤ l`, a $q$-Steiner structure
$S[1, l, k l]_q$ exists in `Fin (k * l) → F`. -/
theorem exists_isQSteinerSystem_one_mul (F : Type*) [Field F] [Finite F]
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ C : Set (Submodule F (Fin (k * l) → F)), IsQSteinerSystem 1 l C := by
  rcases CharP.exists F with ⟨p, _⟩
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  exact exists_isQSteinerSystem_one_mul_char F p hk hl

/-- Exact maximum size of spread-parameter constant-dimension codes: for every finite field `F`
of cardinality $q = |F|$ and positive integers `1 ≤ k`, `1 ≤ l`,
$A_q[k l, 2 l, l] = (q^{k l} - 1) / (q^l - 1)$. -/
theorem maxConstantDimCard_mul_eq (F : Type*) [Field F] [Finite F]
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    maxConstantDimCard F (k * l) (2 * l) l =
      (Nat.card F ^ (k * l) - 1) / (Nat.card F ^ l - 1) := by
  have hex : ∃ C : Set (Submodule F (Fin (k * l) → F)), IsQSteinerSystem (l - l + 1) l C := by
    rw [Nat.sub_self, zero_add]
    exact exists_isQSteinerSystem_one_mul F hk hl
  have hwxs :=
    (maxConstantDimCard_eq_wxsBound_iff_exists_isQSteinerSystem F hl le_rfl).mpr hex
  rw [Nat.sub_self, zero_add] at hwxs
  set q : ℕ := Nat.card F
  have hq : 2 ≤ q := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  have h1 := qBinom_one_right_mul_sub_one q (k * l)
  have h2 := qBinom_one_right_mul_sub_one q l
  have hql_pos : 0 < q ^ l - 1 := by
    have : 1 < q ^ l := one_lt_pow₀ (by omega) (by omega)
    omega
  have hden_pos : (0 : ℝ) < ((qBinom q l 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.qBinom_pos q hl
  rw [eq_div_iff hden_pos.ne'] at hwxs
  have hnat_mul : maxConstantDimCard F (k * l) (2 * l) l * qBinom q l 1 = qBinom q (k * l) 1 := by
    exact_mod_cast hwxs
  have hmul_q1 : maxConstantDimCard F (k * l) (2 * l) l * (q ^ l - 1) = q ^ (k * l) - 1 := by
    calc maxConstantDimCard F (k * l) (2 * l) l * (q ^ l - 1)
        = maxConstantDimCard F (k * l) (2 * l) l * (qBinom q l 1 * (q - 1)) := by rw [h2]
      _ = (maxConstantDimCard F (k * l) (2 * l) l * qBinom q l 1) * (q - 1) := by ring
      _ = qBinom q (k * l) 1 * (q - 1) := by rw [hnat_mul]
      _ = q ^ (k * l) - 1 := h1
  rw [← hmul_q1, Nat.mul_div_cancel _ hql_pos]

end ConstructionsAndSpreads

end

end PaperLib.InformationTheory
