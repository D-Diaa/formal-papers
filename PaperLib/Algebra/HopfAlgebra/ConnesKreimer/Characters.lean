module

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Basic

import PaperLib.Algebra.HopfAlgebra.ConnectedFiltered
import Mathlib.Algebra.BigOperators.Fin

/-!
# Characters and Infinitesimal Characters of Connected Graded Hopf Algebras

This module establishes the core Connes--Kreimer algebraic setup on connected `ℕ`-graded
commutative `R`-Hopf algebras `(H, ℬ)` with coefficients in a commutative `R`-algebra `A`.

## Main definitions

* `PaperLib.Bialgebra.gradeBound`: support degree bound exceeding every homogeneous degree of `h`.
* `PaperLib.Bialgebra.gradingDer`: canonical grading derivation acting on `ℬ n` by `(n : R)`.
* `PaperLib.ConnesKreimer.CharacterGroup`: convolution group of `A`-valued characters of `H`.
* `PaperLib.ConnesKreimer.InfinitesimalChar`: Lie algebra of `A`-valued infinitesimal characters.
* `PaperLib.ConnesKreimer.infCharEval`, `PaperLib.ConnesKreimer.mkInfinitesimalChar`: evaluation
  embedding and constructor for infinitesimal characters.
* `PaperLib.ConnesKreimer.augCharLinear`, `PaperLib.ConnesKreimer.adCharAction`: augmentation
  difference `φ - ε` and adjoint action of characters on infinitesimal characters.
* `PaperLib.ConnesKreimer.higherDegreeLieIdeal`, `PaperLib.ConnesKreimer.higherDegreeLieIdealBase`,
  `PaperLib.ConnesKreimer.TruncatedLie`: degree-truncation Lie ideals and quotient Lie algebras.
* `PaperLib.ConnesKreimer.higherDegreeNormalSubgroup`, `PaperLib.ConnesKreimer.TruncatedGroup`:
  degree-truncation normal subgroups and quotient character groups.

## Main results

* `PaperLib.Bialgebra.convProd_eq_zero_of_mem_grade`, `PaperLib.Bialgebra.convPow_eq_zero_of_le`:
  convolution nilpotency of `1`-vanishing linear maps on connected graded bialgebras.
* `PaperLib.Bialgebra.convMul_eq_of_eq_on_grade`, `PaperLib.Bialgebra.convPow_eq_of_eq_on_grade`:
  degree-localization of convolution products and powers.
* `PaperLib.Bialgebra.gradingDer_of_mem_grade`, `PaperLib.Bialgebra.comul_comp_gradingDer`:
  homogeneous action and coderivation property of the grading derivation.
* `PaperLib.ConnesKreimer.infCharEval_bracket`,
  `PaperLib.ConnesKreimer.toConv_infCharEval_adCharAction`: convolution commutator and conjugation
  formulas for the Lie bracket and adjoint action.
* `PaperLib.ConnesKreimer.mk_bracket_eq_zero_of_add_gt`,
  `PaperLib.ConnesKreimer.instNormalHigherDegreeNormalSubgroup`: vanishing of high-degree brackets
  in truncated Lie algebras and normality of degree-truncation subgroups.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag, 1995.
  DOI: `10.1007/978-1-4612-0783-2`.
* A. Connes and D. Kreimer, *Hopf Algebras, Renormalization and Noncommutative Geometry*,
  Commun. Math. Phys. 199 (1998), 203--242. DOI: `10.1007/s002200050499`.
* A. Connes and D. Kreimer, *Renormalization in Quantum Field Theory and the Riemann--Hilbert
  Problem I: The Hopf Algebra Structure of Graphs and the Main Theorem*,
  Commun. Math. Phys. 210 (2000), 249--273. DOI: `10.1007/s002200050779`.
-/

public section

open scoped TensorProduct Nat
open WithConv

namespace PaperLib

namespace Bialgebra

open _root_.Bialgebra

section GradeBound

variable {R H A : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
  (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ]

/-- Degree bound `(DirectSum.decompose ℬ h).support.sup id + 1` exceeding every degree of `h`. -/
noncomputable def gradeBound (h : H) : ℕ := by
  classical
  exact (DirectSum.decompose ℬ h).support.sup id + 1

/-- Definitional unfolding of `PaperLib.Bialgebra.gradeBound`. -/
theorem gradeBound_def (h : H) :
    gradeBound ℬ h = by classical exact (DirectSum.decompose ℬ h).support.sup id + 1 := by rfl

/-- `PaperLib.Bialgebra.gradeBound ℬ h` is always strictly positive. -/
theorem gradeBound_pos (h : H) : 0 < gradeBound ℬ h := by
  classical
  rw [gradeBound_def]; exact Nat.succ_pos _

private lemma lt_gradeBound_of_decompose_ne_zero {h : H} {n : ℕ}
    (hn : (DirectSum.decompose ℬ h n : H) ≠ 0) : n < gradeBound ℬ h := by
  classical
  rw [gradeBound_def]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id)
    (DFinsupp.mem_support_iff.mpr fun he ↦ hn (congrArg Subtype.val he)))

/-- Every degree `n` in the support of `DirectSum.decompose ℬ h` satisfies `n < gradeBound ℬ h`. -/
theorem lt_gradeBound_of_mem_support [DecidableEq H] {h : H} {n : ℕ}
    (hn : n ∈ (DirectSum.decompose ℬ h).support) : n < gradeBound ℬ h :=
  lt_gradeBound_of_decompose_ne_zero ℬ fun h0 ↦ DFinsupp.mem_support_iff.mp hn (Subtype.ext h0)

variable {ℬ}

/-- Two `R`-linear maps out of a graded algebra `(H, ℬ)` agree globally if they agree on every
homogeneous degree `ℬ n`. -/
theorem linearMap_eq_of_mem_grade {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : H →ₗ[R] M} (hfg : ∀ n : ℕ, ∀ x ∈ ℬ n, f x = g x) : f = g := by
  classical
  ext x; rw [← DirectSum.sum_support_decompose ℬ x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ hfg n _ (DirectSum.decompose ℬ x n).2

/-- A finite sum of submodules `∑ i ∈ s, F i` lies in `LinearMap.ker g` when each `F i` does. -/
theorem sum_submodule_le_ker {ι M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {s : Finset ι} {F : ι → Submodule R M} {g : M →ₗ[R] N}
    (hF : ∀ i ∈ s, F i ≤ LinearMap.ker g) : ∑ i ∈ s, F i ≤ LinearMap.ker g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup]
    exact sup_le (hF a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

variable [IsConnectedGraded R ℬ]

/-- If `L : H ⊗[R] H →ₗ[R] M` vanishes on `u ⊗ₜ v` for all homogeneous `u ∈ ℬ p`, `v ∈ ℬ q`
with `p + q = n`, then `L (Δ h) = 0` for every `h ∈ ℬ n`. -/
theorem comul_tmul_zero {M : Type*} [AddCommMonoid M] [Module R M] {n : ℕ} {h : H}
    (hh : h ∈ ℬ n) (L : H ⊗[R] H →ₗ[R] M)
    (hL : ∀ p q : ℕ, p + q = n → ∀ u ∈ ℬ p, ∀ v ∈ ℬ q, L (u ⊗ₜ[R] v) = 0) :
    L (Coalgebra.comul (R := R) h) = 0 := by
  rw [← LinearMap.mem_ker]
  refine (sum_submodule_le_ker fun pq hpq ↦ ?_) (IsConnectedGraded.comul_mem_antidiagonal hh)
  rw [Finset.mem_antidiagonal] at hpq; rintro _ ⟨t, rfl⟩; rw [LinearMap.mem_ker]
  induction t using _root_.TensorProduct.inductionOn with
  | tmul u v => exact hL pq.1 pq.2 hpq u.1 u.2 v.1 v.2
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂, add_zero]

variable [CommRing A] [Algebra R A]

/-- If `f : H →ₗ[R] A` vanishes at `1 : H`, then `f` vanishes on all of `ℬ 0`. -/
theorem apply_mem_grade_zero_of_map_one {f : H →ₗ[R] A} (hf1 : f 1 = 0)
    {u : H} (hu : u ∈ ℬ 0) : f u = 0 := by
  obtain ⟨r, rfl⟩ := IsConnectedGraded.grade_zero_le_range (ℬ := ℬ) hu
  rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul, hf1, smul_zero]

/-- Ordered convolution product of `1`-vanishing maps vanishes on `h ∈ ℬ n` when `n < k`. -/
theorem convProd_eq_zero_of_mem_grade :
    ∀ {k n : ℕ} {h : H} {f : Fin k → (H →ₗ[R] A)}, (∀ i, f i 1 = 0) → n < k → h ∈ ℬ n →
      (List.ofFn (fun i ↦ toConv (f i))).prod.ofConv h = 0 := by
  intro k; induction k with
  | zero => intro _ _ _ _ hnk _; omega
  | succ k ih =>
    intro n h f hf hnk hh; rw [List.ofFn_succ, List.prod_cons]
    let G : WithConv (H →ₗ[R] A) := (List.ofFn (fun i : Fin k ↦ toConv (f i.succ))).prod
    change (toConv (f 0) * G).ofConv h = 0
    cases n with
    | zero =>
      obtain ⟨r, rfl⟩ := IsConnectedGraded.grade_zero_le_range (ℬ := ℬ) hh
      rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul,
        LinearMap.convMul_apply]; simp [Algebra.TensorProduct.one_def, hf 0]
    | succ n' =>
      refine comul_tmul_zero hh (LinearMap.mul' R A ∘ₗ _root_.TensorProduct.map (f 0) G.ofConv)
        fun p q hpq u hu v hv ↦ ?_
      simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply]
      by_cases hp : p = 0
      · rw [apply_mem_grade_zero_of_map_one (ℬ := ℬ) (hf 0) (hp ▸ hu), zero_mul]
      · rw [ih (fun i ↦ hf i.succ) (by omega) hv, mul_zero]

/-- Ordered convolution product vanishes at `h` whenever `k ≥ gradeBound ℬ h`. -/
theorem convProd_eq_zero_of_le {k : ℕ} {h : H} {f : Fin k → (H →ₗ[R] A)}
    (hf : ∀ i, f i 1 = 0) (hk : gradeBound ℬ h ≤ k) :
    (List.ofFn (fun i ↦ toConv (f i))).prod.ofConv h = 0 := by
  classical
  rw [← DirectSum.sum_support_decompose ℬ h, map_sum]
  exact Finset.sum_eq_zero fun n hn ↦ convProd_eq_zero_of_mem_grade (ℬ := ℬ) hf
    ((lt_gradeBound_of_mem_support ℬ hn).trans_le hk) (DirectSum.decompose ℬ h n).2

/-- If `f 1 = 0`, then `(toConv f ^ k).ofConv h = 0` for `h ∈ ℬ n` with `n < k`. -/
theorem convPow_eq_zero_of_mem_grade {k n : ℕ} {h : H} {f : H →ₗ[R] A}
    (hf : f 1 = 0) (hnk : n < k) (hh : h ∈ ℬ n) : (toConv f ^ k).ofConv h = 0 := by
  rw [show (toConv f) ^ k = (List.ofFn (fun _ : Fin k ↦ toConv f)).prod from by
    rw [List.ofFn_const, List.prod_replicate]]
  exact convProd_eq_zero_of_mem_grade (ℬ := ℬ) (fun _ ↦ hf) hnk hh

/-- If `f 1 = 0`, then `(toConv f ^ k).ofConv h = 0` for every `k ≥ gradeBound ℬ h`. -/
theorem convPow_eq_zero_of_le {k : ℕ} {h : H} {f : H →ₗ[R] A}
    (hf : f 1 = 0) (hk : gradeBound ℬ h ≤ k) : (toConv f ^ k).ofConv h = 0 := by
  rw [show (toConv f) ^ k = (List.ofFn (fun _ : Fin k ↦ toConv f)).prod from by
    rw [List.ofFn_const, List.prod_replicate]]
  exact convProd_eq_zero_of_le (ℬ := ℬ) (fun _ ↦ hf) hk

/-- Degree-localization for convolution products on `ℬ d` (`d ≤ n`). -/
theorem convMul_eq_of_eq_on_grade {f₁ f₂ g₁ g₂ : H →ₗ[R] A} {n : ℕ}
    (hf : ∀ d ≤ n, ∀ u ∈ ℬ d, f₁ u = f₂ u) (hg : ∀ d ≤ n, ∀ u ∈ ℬ d, g₁ u = g₂ u)
    {d : ℕ} (hd : d ≤ n) {h : H} (hh : h ∈ ℬ d) :
    (toConv f₁ * toConv g₁).ofConv h = (toConv f₂ * toConv g₂).ofConv h := by
  have h0 := comul_tmul_zero hh (LinearMap.mul' R A ∘ₗ _root_.TensorProduct.map f₁ g₁ -
      LinearMap.mul' R A ∘ₗ _root_.TensorProduct.map f₂ g₂) fun p q hpq u hu v hv ↦ by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
      LinearMap.mul'_apply]; rw [hf p (by omega) u hu, hg q (by omega) v hv, sub_self]
  simpa [LinearMap.convMul_apply] using sub_eq_zero.mp h0

/-- Degree-localization for convolution powers on `ℬ d` (`d ≤ n`). -/
theorem convPow_eq_of_eq_on_grade {f₁ f₂ : H →ₗ[R] A} {n : ℕ}
    (hf : ∀ d ≤ n, ∀ u ∈ ℬ d, f₁ u = f₂ u) (k : ℕ) :
    ∀ d ≤ n, ∀ h ∈ ℬ d, (toConv f₁ ^ k).ofConv h = (toConv f₂ ^ k).ofConv h := by
  induction k with
  | zero => intro d _ h _; simp
  | succ k ih =>
    intro d hd h hh; rw [pow_succ, pow_succ]
    exact convMul_eq_of_eq_on_grade (ℬ := ℬ) ih hf hd hh

end GradeBound

section GradingDerivation

variable {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
  (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ]

private lemma gradingMap_of_mem {n : ℕ} {x : H} (hx : x ∈ ℬ n) :
    ((DirectSum.toModule R ℕ H (fun k ↦ (k : R) • (ℬ k).subtype)) ∘ₗ
      (DirectSum.decomposeAlgEquiv ℬ).toAlgHom.toLinearMap) x = (n : R) • x := by
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom,
    DirectSum.decomposeAlgEquiv_apply, DirectSum.decompose_of_mem ℬ hx,
    ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.coe_subtype]

/-- Canonical grading derivation `Y : Derivation R H H` on `(H, ℬ)` acting on `ℬ n` by `(n : R)`. -/
noncomputable def gradingDer : Derivation R H H :=
  Derivation.mk'
    ((DirectSum.toModule R ℕ H (fun n ↦ (n : R) • (ℬ n).subtype)) ∘ₗ
      (DirectSum.decomposeAlgEquiv ℬ).toAlgHom.toLinearMap)
    fun a b ↦ by
      classical
      let D := DirectSum.toModule R ℕ H (fun n ↦ (n : R) • (ℬ n).subtype) ∘ₗ
        (DirectSum.decomposeAlgEquiv ℬ).toAlgHom.toLinearMap
      have hL : D (a * b) = ∑ p ∈ (DirectSum.decompose ℬ a).support,
          ∑ q ∈ (DirectSum.decompose ℬ b).support,
            ((p + q : ℕ) : R) • ((DirectSum.decompose ℬ a p : H) *
              (DirectSum.decompose ℬ b q : H)) := by
        conv_lhs =>
          rw [← DirectSum.sum_support_decompose ℬ a, ← DirectSum.sum_support_decompose ℬ b]
        simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        exact gradingMap_of_mem ℬ (SetLike.GradedMul.mul_mem
          (DirectSum.decompose ℬ a p).2 (DirectSum.decompose ℬ b q).2)
      have hR1 : a • D b = ∑ p ∈ (DirectSum.decompose ℬ a).support,
          ∑ q ∈ (DirectSum.decompose ℬ b).support,
            (q : R) • ((DirectSum.decompose ℬ a p : H) *
              (DirectSum.decompose ℬ b q : H)) := by
        conv_lhs =>
          rw [← DirectSum.sum_support_decompose ℬ a, ← DirectSum.sum_support_decompose ℬ b]
        simp only [smul_eq_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [gradingMap_of_mem ℬ (DirectSum.decompose ℬ b q).2, mul_smul_comm]
      have hR2 : b • D a = ∑ p ∈ (DirectSum.decompose ℬ a).support,
          ∑ q ∈ (DirectSum.decompose ℬ b).support,
            (p : R) • ((DirectSum.decompose ℬ a p : H) *
              (DirectSum.decompose ℬ b q : H)) := by
        conv_lhs =>
          rw [← DirectSum.sum_support_decompose ℬ b, ← DirectSum.sum_support_decompose ℬ a]
        simp only [smul_eq_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [gradingMap_of_mem ℬ (DirectSum.decompose ℬ a p).2, mul_smul_comm,
          mul_comm (DirectSum.decompose ℬ b q : H)]
      change D (a * b) = a • D b + b • D a
      rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Nat.cast_add, add_smul, add_comm]

/-- Underlying linear map of `PaperLib.Bialgebra.gradingDer`. -/
theorem gradingDer_toLinearMap :
    (gradingDer ℬ).toLinearMap =
      (DirectSum.toModule R ℕ H (fun n ↦ (n : R) • (ℬ n).subtype)) ∘ₗ
        (DirectSum.decomposeAlgEquiv ℬ).toAlgHom.toLinearMap :=
  Derivation.coe_mk'_linearMap _ _

/-- On homogeneous degree-`n` elements `x ∈ ℬ n`, `gradingDer ℬ x = (n : R) • x`. -/
theorem gradingDer_of_mem_grade {n : ℕ} {x : H} (hx : x ∈ ℬ n) :
    gradingDer ℬ x = (n : R) • x := gradingMap_of_mem ℬ hx

/-- `PaperLib.Bialgebra.gradingDer ℬ` vanishes at `1 : H`. -/
theorem gradingDer_one : gradingDer ℬ (1 : H) = 0 := (gradingDer ℬ).map_one_eq_zero

variable [IsConnectedGraded R ℬ]

/-- `Coalgebra.counit` vanishes on the image of `PaperLib.Bialgebra.gradingDer ℬ`. -/
@[simp] theorem counit_gradingDer (x : H) : Coalgebra.counit (R := R) (gradingDer ℬ x) = 0 := by
  classical
  rw [← DirectSum.sum_support_decompose ℬ x, map_sum, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [gradingDer_of_mem_grade ℬ (DirectSum.decompose ℬ x n).2, map_smul]
  rcases n with _ | n
  · simp
  · rw [IsConnectedGraded.counit_eq_zero_of_mem_pos (ℬ := ℬ) (Nat.succ_pos n)
      (DirectSum.decompose ℬ x (n + 1)).2, smul_zero]

/-- Coderivation property `Δ ∘ Y = (Y ⊗ id + id ⊗ Y) ∘ Δ` of
`PaperLib.Bialgebra.gradingDer ℬ`. -/
theorem comul_comp_gradingDer :
    Coalgebra.comul (R := R) ∘ₗ (gradingDer ℬ).toLinearMap =
      (_root_.TensorProduct.map (gradingDer ℬ).toLinearMap LinearMap.id +
        _root_.TensorProduct.map LinearMap.id (gradingDer ℬ).toLinearMap) ∘ₗ
          Coalgebra.comul (R := R) := by
  let L : H ⊗[R] H →ₗ[R] H ⊗[R] H :=
    _root_.TensorProduct.map (gradingDer ℬ).toLinearMap LinearMap.id +
      _root_.TensorProduct.map LinearMap.id (gradingDer ℬ).toLinearMap
  refine linearMap_eq_of_mem_grade (ℬ := ℬ) fun n y hy ↦ ?_
  change Coalgebra.comul (R := R) (gradingDer ℬ y) = L (Coalgebra.comul (R := R) y)
  rw [gradingDer_of_mem_grade ℬ hy, map_smul]
  have hker := comul_tmul_zero hy (L - (n : R) • LinearMap.id) fun p q hpq u hu v hv ↦ by
    simp only [L, LinearMap.sub_apply, LinearMap.add_apply, _root_.TensorProduct.map_tmul,
      Derivation.coeFn_coe, LinearMap.id_apply, LinearMap.smul_apply]
    rw [gradingDer_of_mem_grade ℬ hu, gradingDer_of_mem_grade ℬ hv,
      ← _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul, ← add_smul,
      ← Nat.cast_add, hpq, sub_self]
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hker
  exact hker.symm

end GradingDerivation

end Bialgebra

namespace ConnesKreimer

section Bridge

/-- The convolution group of `A`-valued characters of a bialgebra `H` over `R`. -/
abbrev CharacterGroup (R H A : Type*) [CommSemiring R] [Semiring H] [CommSemiring A]
    [Algebra R H] [Algebra R A] := WithConv (H →ₐ[R] A)

/-- The Lie algebra of `A`-valued infinitesimal characters of `H` over `R`. -/
abbrev InfinitesimalChar (R H A : Type*) [CommSemiring R] [CommSemiring H] [Bialgebra R H]
    [CommSemiring A] [Algebra R A] :=
  Derivation R H (TauCeti.Bialgebra.CounitAlgebra R H A)

end Bridge

section InfCharEval

variable {R H A : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [CommRing A] [Algebra R A]

/-- Evaluation of `Z : InfinitesimalChar R H A` as an `R`-linear map `H →ₗ[R] A`. -/
noncomputable def infCharEval : InfinitesimalChar R H A →ₗ[A] (H →ₗ[R] A) where
  toFun Z := (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H A).toLinearMap ∘ₗ Z.toLinearMap
  map_add' Z₁ Z₂ := by
    ext h; exact map_add (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H A) (Z₁ h) (Z₂ h)
  map_smul' a Z := by ext h; exact TauCeti.algEquivSelf_derivation_smul_apply a Z h

/-- Definitional unfolding of `PaperLib.ConnesKreimer.infCharEval`. -/
theorem infCharEval_def (Z : InfinitesimalChar R H A) :
    infCharEval Z =
      (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H A).toLinearMap ∘ₗ Z.toLinearMap := by
  rfl

/-- Pointwise evaluation of `PaperLib.ConnesKreimer.infCharEval Z` at `h : H`. -/
@[simp, grind =] theorem infCharEval_apply (Z : InfinitesimalChar R H A) (h : H) :
    infCharEval Z h = TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H A (Z h) := by rfl

/-- Every infinitesimal character vanishes at `1 : H`. -/
theorem infCharEval_one (Z : InfinitesimalChar R H A) : infCharEval Z 1 = 0 := by
  rw [infCharEval_apply, Z.map_one_eq_zero, map_zero]

/-- Every infinitesimal character vanishes on base scalars `algebraMap R H r`. -/
theorem infCharEval_algebraMap (Z : InfinitesimalChar R H A) (r : R) :
    infCharEval Z (algebraMap R H r) = 0 := by
  rw [infCharEval_apply, Z.map_algebraMap, map_zero]

/-- `PaperLib.ConnesKreimer.infCharEval` is injective. -/
theorem infCharEval_injective : Function.Injective (infCharEval (R := R) (H := H) (A := A)) := by
  intro Z₁ Z₂ h; ext h₀
  exact (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H A).injective (LinearMap.congr_fun h h₀)

/-- The counit-derivation Leibniz rule for `PaperLib.ConnesKreimer.infCharEval Z`. -/
theorem infCharEval_mul (Z : InfinitesimalChar R H A) (x y : H) :
    infCharEval Z (x * y) =
      algebraMap R A (Coalgebra.counit (R := R) x) * infCharEval Z y +
        algebraMap R A (Coalgebra.counit (R := R) y) * infCharEval Z x := by
  simpa only [infCharEval_apply] using TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_apply_mul Z x y

/-- In convolution form, `infCharEval Z ∘ₗ mul' = mulTensor 1 (infCharEval Z) + ...`. -/
theorem toConv_infCharEval_comp_mul' (Z : InfinitesimalChar R H A) :
    toConv (infCharEval Z ∘ₗ LinearMap.mul' R H) =
      mulTensor 1 (toConv (infCharEval Z)) + mulTensor (toConv (infCharEval Z)) 1 := by
  refine ofConv_injective (_root_.TensorProduct.ext' fun x y ↦ ?_)
  simp only [LinearMap.comp_apply, LinearMap.mul'_apply, ofConv_add, LinearMap.add_apply,
    mulTensor_apply_tmul, LinearMap.convOne_apply]; rw [infCharEval_mul, mul_comm (infCharEval Z x)]

/-- `PaperLib.ConnesKreimer.infCharEval` maps the Lie bracket to the convolution commutator. -/
theorem infCharEval_bracket (Z₁ Z₂ : InfinitesimalChar R H A) :
    infCharEval ⁅Z₁, Z₂⁆ =
      (toConv (infCharEval Z₁) * toConv (infCharEval Z₂) -
        toConv (infCharEval Z₂) * toConv (infCharEval Z₁)).ofConv := by
  let e := (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H A).toAlgHom
  have hbr : toConv (infCharEval ⁅Z₁, Z₂⁆) =
      e.convPostcomp (toConv (↑⁅Z₁, Z₂⁆ : H →ₗ[R] TauCeti.Bialgebra.CounitAlgebra R H A)) := rfl
  rw [Derivation.coe_bracket, toConv_sub, toConv_ofConv, toConv_ofConv, map_sub, map_mul, map_mul]
    at hbr
  exact congrArg ofConv hbr

/-- Convolution-ring form of `PaperLib.ConnesKreimer.infCharEval_bracket`. -/
theorem toConv_infCharEval_bracket (Z₁ Z₂ : InfinitesimalChar R H A) :
    toConv (infCharEval ⁅Z₁, Z₂⁆) =
      toConv (infCharEval Z₁) * toConv (infCharEval Z₂) -
        toConv (infCharEval Z₂) * toConv (infCharEval Z₁) := by
  rw [infCharEval_bracket, toConv_ofConv]

/-- Construct an `InfinitesimalChar R H A` from any `R`-linear map satisfying the Leibniz rule. -/
noncomputable def mkInfinitesimalChar (f : H →ₗ[R] A)
    (hf : ∀ x y : H, f (x * y) =
      algebraMap R A (Coalgebra.counit (R := R) x) * f y +
        algebraMap R A (Coalgebra.counit (R := R) y) * f x) :
    InfinitesimalChar R H A :=
  Derivation.mk' ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H A).symm.toLinearMap ∘ₗ f)
    fun a b ↦ by
      apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H A).injective
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
        map_add, TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul]; exact hf a b

/-- `PaperLib.ConnesKreimer.infCharEval` inverts `PaperLib.ConnesKreimer.mkInfinitesimalChar`. -/
@[simp] theorem infCharEval_mkInfinitesimalChar (f : H →ₗ[R] A)
    (hf : ∀ x y : H, f (x * y) =
      algebraMap R A (Coalgebra.counit (R := R) x) * f y +
        algebraMap R A (Coalgebra.counit (R := R) y) * f x) :
    infCharEval (mkInfinitesimalChar f hf) = f := by
  ext h; exact AlgEquiv.apply_symm_apply _ _

end InfCharEval

section AdjointAction

variable {R H A : Type*} [CommRing R] [CommRing H] [CommRing A] [Algebra R A]

section AugLinear

variable [Bialgebra R H]

/-- The augmentation difference `φ - ε` of a character `φ : CharacterGroup R H A`. -/
noncomputable def augCharLinear (φ : CharacterGroup R H A) : H →ₗ[R] A :=
  φ.ofConv.toLinearMap - (1 : WithConv (H →ₗ[R] A)).ofConv

/-- Definitional unfolding of `PaperLib.ConnesKreimer.augCharLinear`. -/
theorem augCharLinear_def (φ : CharacterGroup R H A) :
    augCharLinear φ = φ.ofConv.toLinearMap - (1 : WithConv (H →ₗ[R] A)).ofConv := by rfl

/-- Pointwise evaluation of `PaperLib.ConnesKreimer.augCharLinear`. -/
@[simp, grind =] theorem augCharLinear_apply (φ : CharacterGroup R H A) (h : H) :
    augCharLinear φ h = φ.ofConv h - algebraMap R A (Coalgebra.counit (R := R) h) := by rfl

/-- Convolution form `toConv (augCharLinear φ) = toConv φ.ofConv.toLinearMap - 1`. -/
@[simp] theorem toConv_augCharLinear (φ : CharacterGroup R H A) :
    toConv (augCharLinear φ) = toConv φ.ofConv.toLinearMap - 1 := by
  rw [augCharLinear_def, toConv_sub, toConv_ofConv]

/-- `augCharLinear φ` vanishes at `1 : H`. -/
theorem augCharLinear_one (φ : CharacterGroup R H A) : augCharLinear φ 1 = 0 := by
  simp [augCharLinear_apply]

end AugLinear

variable [HopfAlgebra R H]

/-- Adjoint action of `CharacterGroup R H A` on `InfinitesimalChar R H A`. -/
noncomputable def adCharAction (φ : CharacterGroup R H A) (Z : InfinitesimalChar R H A) :
    InfinitesimalChar R H A :=
  Derivation.adDerivation A
    (AlgHom.mapValue (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H A).symm.toAlgHom φ) Z

/-- Definitional unfolding of `PaperLib.ConnesKreimer.adCharAction`. -/
theorem adCharAction_def (φ : CharacterGroup R H A) (Z : InfinitesimalChar R H A) :
    adCharAction φ Z = Derivation.adDerivation A
      (AlgHom.mapValue (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H A).symm.toAlgHom φ) Z := by
  rfl

/-- The identity character acts trivially under `PaperLib.ConnesKreimer.adCharAction`. -/
@[simp] theorem adCharAction_one (Z : InfinitesimalChar R H A) :
    adCharAction (1 : CharacterGroup R H A) Z = Z := by
  rw [adCharAction_def, map_one, ← Derivation.adRepresentation_apply, map_one, one_apply_eq_self]

/-- `PaperLib.ConnesKreimer.adCharAction` is a left group action. -/
theorem adCharAction_mul (φ ψ : CharacterGroup R H A) (Z : InfinitesimalChar R H A) :
    adCharAction (φ * ψ) Z = adCharAction φ (adCharAction ψ Z) := by
  rw [adCharAction_def, adCharAction_def, adCharAction_def, map_mul,
    ← Derivation.adRepresentation_apply, map_mul, mul_apply_eq_comp,
    Derivation.adRepresentation_apply, Derivation.adRepresentation_apply]

/-- `PaperLib.ConnesKreimer.adCharAction` acts by Lie-algebra automorphisms. -/
@[simp] theorem adCharAction_lie (φ : CharacterGroup R H A) (Z₁ Z₂ : InfinitesimalChar R H A) :
    adCharAction φ ⁅Z₁, Z₂⁆ = ⁅adCharAction φ Z₁, adCharAction φ Z₂⁆ := by
  rw [adCharAction_def, adCharAction_def, adCharAction_def, Derivation.adDerivation_lie]

/-- `PaperLib.ConnesKreimer.adCharAction` is `A`-linear. -/
@[simp] theorem adCharAction_smul (φ : CharacterGroup R H A) (a : A) (Z : InfinitesimalChar R H A) :
    adCharAction φ (a • Z) = a • adCharAction φ Z := by
  rw [adCharAction_def, adCharAction_def, ← Derivation.adRepresentation_apply,
    ← Derivation.adRepresentation_apply, map_smul]

/-- `PaperLib.ConnesKreimer.adCharAction` is additive. -/
@[simp] theorem adCharAction_add (φ : CharacterGroup R H A) (Z₁ Z₂ : InfinitesimalChar R H A) :
    adCharAction φ (Z₁ + Z₂) = adCharAction φ Z₁ + adCharAction φ Z₂ := by
  rw [adCharAction_def, adCharAction_def, adCharAction_def, ← Derivation.adRepresentation_apply,
    ← Derivation.adRepresentation_apply, ← Derivation.adRepresentation_apply, map_add]

/-- Convolution formula for `infCharEval (adCharAction φ Z)`. -/
theorem toConv_infCharEval_adCharAction (φ : CharacterGroup R H A) (Z : InfinitesimalChar R H A) :
    toConv (infCharEval (adCharAction φ Z)) =
      toConv φ.ofConv.toLinearMap * toConv (infCharEval Z) * toConv (φ⁻¹).ofConv.toLinearMap := by
  let eEquiv := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H A
  let g := AlgHom.mapValue (H := H) eEquiv.symm.toAlgHom φ
  have h2 := congrArg eEquiv.toAlgHom.convPostcomp (Derivation.toConv_coe_adDerivation g Z)
  simp only [map_mul] at h2
  have hg : eEquiv.toAlgHom.convPostcomp (toConv g.ofConv.toLinearMap) =
      toConv φ.ofConv.toLinearMap := by ext x; simp [g, AlgHom.mapValue_apply]
  have hginv : eEquiv.toAlgHom.convPostcomp (toConv (g⁻¹).ofConv.toLinearMap) =
      toConv (φ⁻¹).ofConv.toLinearMap := by
    have hinv : g⁻¹ = AlgHom.mapValue (H := H) eEquiv.symm.toAlgHom (φ⁻¹) :=
      (map_inv (AlgHom.mapValue (H := H) eEquiv.symm.toAlgHom) φ).symm
    ext x; simp [hinv, AlgHom.mapValue_apply]
  rw [hg, hginv] at h2; exact h2

end AdjointAction

section Truncated

variable {R H A : Type*} [CommRing R] [CommRing H] [CommRing A] [Algebra R A]

section LieTrunc

variable [Bialgebra R H] (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ] [Bialgebra.IsConnectedGraded R ℬ]

/-- The `A`-Lie ideal of infinitesimal characters vanishing on all degrees `n ≤ k`. -/
noncomputable def higherDegreeLieIdeal (k : ℕ) : LieIdeal A (InfinitesimalChar R H A) where
  carrier := { Z | ∀ n ≤ k, ∀ h ∈ ℬ n, Z h = 0 }
  zero_mem' _ _ _ _ := rfl
  add_mem' hx hy n hn h hh := by simp [hx n hn h hh, hy n hn h hh]
  smul_mem' a _ hx n hn h hh := by
    apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H A).injective
    rw [TauCeti.algEquivSelf_derivation_smul_apply, hx n hn h hh, map_zero, mul_zero]
  lie_mem {Z₁ Z₂} hZ₂ n hn h hh := by
    apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H A).injective
    rw [map_zero, ← infCharEval_apply, infCharEval_bracket, ofConv_sub, LinearMap.sub_apply]
    have h1 : (toConv (infCharEval Z₁) * toConv (infCharEval Z₂)).ofConv h = 0 := by
      change (LinearMap.mul' R A ∘ₗ _root_.TensorProduct.map (infCharEval Z₁) (infCharEval Z₂))
        (Coalgebra.comul (R := R) h) = 0
      refine Bialgebra.comul_tmul_zero hh _ fun _ q hpq _ _ v hv ↦ ?_
      simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
        infCharEval_apply, hZ₂ q (by omega) v hv, map_zero, mul_zero]
    have h2 : (toConv (infCharEval Z₂) * toConv (infCharEval Z₁)).ofConv h = 0 := by
      change (LinearMap.mul' R A ∘ₗ _root_.TensorProduct.map (infCharEval Z₂) (infCharEval Z₁))
        (Coalgebra.comul (R := R) h) = 0
      refine Bialgebra.comul_tmul_zero hh _ fun p _ hpq u hu _ _ ↦ ?_
      simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
        infCharEval_apply, hZ₂ p (by omega) u hu, map_zero, zero_mul]
    rw [h1, h2, sub_zero]

/-- Membership criterion for `PaperLib.ConnesKreimer.higherDegreeLieIdeal`. -/
@[grind =]
theorem mem_higherDegreeLieIdeal_iff (k : ℕ) (Z : InfinitesimalChar R H A) :
    Z ∈ higherDegreeLieIdeal ℬ k ↔ ∀ n ≤ k, ∀ h ∈ ℬ n, Z h = 0 := Iff.rfl

/-- The `R`-Lie ideal of infinitesimal characters vanishing on all degrees `n ≤ k`. -/
noncomputable def higherDegreeLieIdealBase (k : ℕ) : LieIdeal R (InfinitesimalChar R H A) where
  carrier := { Z | ∀ n ≤ k, ∀ h ∈ ℬ n, Z h = 0 }
  zero_mem' _ _ _ _ := rfl
  add_mem' hx hy n hn h hh := by simp [hx n hn h hh, hy n hn h hh]
  smul_mem' r _ hx n hn h hh := by simp [hx n hn h hh]
  lie_mem {Z₁ Z₂} hZ₂ := (higherDegreeLieIdeal ℬ k).lie_mem hZ₂

/-- Membership criterion for `PaperLib.ConnesKreimer.higherDegreeLieIdealBase`. -/
@[grind =]
theorem mem_higherDegreeLieIdealBase_iff (k : ℕ) (Z : InfinitesimalChar R H A) :
    Z ∈ higherDegreeLieIdealBase ℬ k ↔ ∀ n ≤ k, ∀ h ∈ ℬ n, Z h = 0 := Iff.rfl

/-- Truncated Lie algebra `𝔤^{(k)} := InfinitesimalChar R H A ⧸ higherDegreeLieIdeal ℬ k`. -/
abbrev TruncatedLie (k : ℕ) := InfinitesimalChar R H A ⧸ higherDegreeLieIdeal ℬ k

/-- If `Z₁` is supported on `ℬ p` and `Z₂` is supported on `ℬ q` with `p + q > k`, then
`⁅Z₁, Z₂⁆ ∈ higherDegreeLieIdeal ℬ k`. -/
theorem bracket_mem_higherDegreeLieIdeal_of_add_gt {k p q : ℕ}
    {Z₁ Z₂ : InfinitesimalChar R H A}
    (hZ₁ : ∀ m ≠ p, ∀ x ∈ ℬ m, Z₁ x = 0) (hZ₂ : ∀ m ≠ q, ∀ y ∈ ℬ m, Z₂ y = 0)
    (hgt : k < p + q) : ⁅Z₁, Z₂⁆ ∈ higherDegreeLieIdeal ℬ k := by
  rw [mem_higherDegreeLieIdeal_iff]; intro n hn h hh
  apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H A).injective
  rw [map_zero, ← infCharEval_apply, infCharEval_bracket, ofConv_sub, LinearMap.sub_apply]
  have hvan : ∀ {r s : ℕ}, k < r + s → ∀ (X Y : InfinitesimalChar R H A),
      (∀ m ≠ r, ∀ u ∈ ℬ m, X u = 0) → (∀ m ≠ s, ∀ v ∈ ℬ m, Y v = 0) →
      (toConv (infCharEval X) * toConv (infCharEval Y)).ofConv h = 0 := by
    intro r s hrs X Y hX hY
    change (LinearMap.mul' R A ∘ₗ _root_.TensorProduct.map (infCharEval X) (infCharEval Y))
      (Coalgebra.comul (R := R) h) = 0
    refine Bialgebra.comul_tmul_zero hh _ fun a b hab u hu v hv ↦ ?_
    simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
      infCharEval_apply]
    by_cases ha : a = r
    · simp only [hY b (by omega) v hv, map_zero, mul_zero]
    · simp only [hX a ha u hu, map_zero, zero_mul]
  rw [hvan hgt Z₁ Z₂ hZ₁ hZ₂, hvan (by omega) Z₂ Z₁ hZ₂ hZ₁, sub_zero]

/-- In `TruncatedLie ℬ k`, the quotient bracket vanishes when `p + q > k`. -/
theorem mk_bracket_eq_zero_of_add_gt {k p q : ℕ}
    {Z₁ Z₂ : InfinitesimalChar R H A}
    (hZ₁ : ∀ m ≠ p, ∀ x ∈ ℬ m, Z₁ x = 0) (hZ₂ : ∀ m ≠ q, ∀ y ∈ ℬ m, Z₂ y = 0)
    (hgt : k < p + q) :
    LieIdeal.mkQ (higherDegreeLieIdeal ℬ k) ⁅Z₁, Z₂⁆ = 0 :=
  (LieIdeal.mkQ_eq_zero _).mpr (bracket_mem_higherDegreeLieIdeal_of_add_gt ℬ hZ₁ hZ₂ hgt)

end LieTrunc

section GroupTrunc

variable [HopfAlgebra R H] (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ]
  [Bialgebra.IsConnectedGraded R ℬ]

/-- The subgroup of characters agreeing with the counit `ε` on all degrees `n ≤ k`. -/
noncomputable def higherDegreeNormalSubgroup (k : ℕ) : Subgroup (CharacterGroup R H A) where
  carrier := { φ | ∀ n ≤ k, ∀ h ∈ ℬ n, φ.ofConv h = algebraMap R A (Coalgebra.counit (R := R) h) }
  one_mem' _ _ _ _ := AlgHom.convOne_apply _
  mul_mem' {φ ψ} hφ hψ n hn h hh := by
    have h1 : ∀ d ≤ n, ∀ u ∈ ℬ d, φ.ofConv.toLinearMap u = (1 : WithConv (H →ₗ[R] A)).ofConv u :=
      fun d hd u hu ↦ hφ d (hd.trans hn) u hu
    have h2 : ∀ d ≤ n, ∀ u ∈ ℬ d, ψ.ofConv.toLinearMap u = (1 : WithConv (H →ₗ[R] A)).ofConv u :=
      fun d hd u hu ↦ hψ d (hd.trans hn) u hu
    change (toConv φ.ofConv.toLinearMap * toConv ψ.ofConv.toLinearMap).ofConv h = _
    rw [Bialgebra.convMul_eq_of_eq_on_grade (ℬ := ℬ) h1 h2 le_rfl hh, mul_one]; rfl
  inv_mem' {φ} hφ n hn h hh := by
    cases n with
    | zero =>
      obtain ⟨r, rfl⟩ := Bialgebra.IsConnectedGraded.grade_zero_le_range (ℬ := ℬ) hh; simp
    | succ n' =>
      have hcounit : Coalgebra.counit (R := R) h = 0 :=
        Bialgebra.IsConnectedGraded.counit_eq_zero_of_mem_pos (ℬ := ℬ) (Nat.succ_pos n') hh
      rw [hcounit, map_zero]
      have hmul : (φ⁻¹ * φ).ofConv h = 0 := by
        rw [inv_mul_cancel, AlgHom.convOne_apply, hcounit, map_zero]
      let F : ℕ → Submodule R H := fun m ↦ ∑ i ∈ Finset.range (m + 1), ℬ i
      let _ : Bialgebra.IsConnectedFiltration R F :=
        Bialgebra.IsConnectedGraded.isConnectedFiltration ℬ
      have hFh : h ∈ F (n' + 1) := (Finset.single_le_sum (f := fun i ↦ ℬ i) (fun _ _ ↦ bot_le)
        (Finset.mem_range.mpr (Nat.lt_succ_self (n' + 1)))) hh
      have hφ_F : ∀ {m : ℕ} {x : H}, m ≤ k → x ∈ F m →
          φ.ofConv x = algebraMap R A (Coalgebra.counit (R := R) x) := fun {m x} hm hx ↦ by
        have hFker : F m ≤ LinearMap.ker (φ.ofConv.toLinearMap -
            (1 : WithConv (H →ₗ[R] A)).ofConv) :=
          Bialgebra.sum_submodule_le_ker fun i hi u hu ↦ by
            rw [Finset.mem_range] at hi
            rw [LinearMap.mem_ker, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
              LinearMap.convOne_apply, hφ i (by omega) u hu, sub_self]
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hFker hx))
      let g : H ⊗[R] H →ₗ[R] A :=
        LinearMap.mul' R A ∘ₗ _root_.TensorProduct.map (φ⁻¹).ofConv.toLinearMap φ.ofConv.toLinearMap
      have haug0 : g ((_root_.TensorProduct.map (Bialgebra.augEnd R H) (Bialgebra.augEnd R H))
          (Coalgebra.comul (R := R) h)) = 0 := by
        rw [← LinearMap.mem_ker]
        refine (Bialgebra.sum_submodule_le_ker fun pq hpq ↦ ?_)
          (Bialgebra.map_augEnd_comul_mem_augFiltration F hFh)
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hpq
        rintro _ ⟨t, rfl⟩; rw [LinearMap.mem_ker]
        induction t using _root_.TensorProduct.inductionOn with
        | tmul u v =>
          simp only [g, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
            Submodule.subtype_apply, LinearMap.mul'_apply, AlgHom.toLinearMap_apply]
          obtain ⟨hvF, hvε⟩ := Bialgebra.mem_augFiltration_iff.mp v.2
          rw [hφ_F (by omega) hvF, hvε, map_zero, mul_zero]
        | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂, add_zero]
      have hdec := Bialgebra.comul_eq_tmul_one_add_one_tmul_add_map_augEnd_of_counit_eq_zero
        hcounit
      have hlhs : (φ⁻¹ * φ).ofConv h = (φ⁻¹).ofConv h := by
        change g (Coalgebra.comul (R := R) h) = _
        rw [hdec, map_add, map_add, haug0, add_zero]
        simp only [g, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
          LinearMap.mul'_apply, AlgHom.toLinearMap_apply, map_one, mul_one, one_mul]
        rw [hφ (n' + 1) hn h hh, hcounit, map_zero, add_zero]
      exact hlhs.symm.trans hmul

/-- Membership criterion for `PaperLib.ConnesKreimer.higherDegreeNormalSubgroup`. -/
@[grind =]
theorem mem_higherDegreeNormalSubgroup_iff (k : ℕ) (φ : CharacterGroup R H A) :
    φ ∈ higherDegreeNormalSubgroup (A := A) ℬ k ↔
      ∀ n ≤ k, ∀ h ∈ ℬ n, φ.ofConv h = algebraMap R A (Coalgebra.counit (R := R) h) := Iff.rfl

instance instNormalHigherDegreeNormalSubgroup (k : ℕ) :
    (higherDegreeNormalSubgroup (A := A) ℬ k).Normal where
  conj_mem φ hφ ψ n hn h hh := by
    have hφ1 : ∀ d ≤ n, ∀ u ∈ ℬ d, φ.ofConv.toLinearMap u = (1 : WithConv (H →ₗ[R] A)).ofConv u :=
      fun d hd u hu ↦ hφ d (hd.trans hn) u hu
    have hmul1 : ∀ d ≤ n, ∀ u ∈ ℬ d,
        (ψ * φ).ofConv.toLinearMap u = ψ.ofConv.toLinearMap u := fun d hd u hu ↦ by
      change (toConv ψ.ofConv.toLinearMap * toConv φ.ofConv.toLinearMap).ofConv u = _
      rw [Bialgebra.convMul_eq_of_eq_on_grade (ℬ := ℬ) (f₁ := ψ.ofConv.toLinearMap)
        (f₂ := ψ.ofConv.toLinearMap) (fun _ _ _ _ ↦ rfl) hφ1 hd hu, mul_one]
    change (toConv (ψ * φ).ofConv.toLinearMap * toConv (ψ⁻¹).ofConv.toLinearMap).ofConv h = _
    rw [Bialgebra.convMul_eq_of_eq_on_grade (ℬ := ℬ) hmul1 (g₁ := (ψ⁻¹).ofConv.toLinearMap)
        (g₂ := (ψ⁻¹).ofConv.toLinearMap) (fun _ _ _ _ ↦ rfl) le_rfl hh,
      ← AlgHom.toLinearMap_convMul, mul_inv_cancel ψ, AlgHom.toLinearMap_convOne]; rfl

/-- Truncated character group `G^{(k)} := CharacterGroup R H A ⧸ higherDegreeNormalSubgroup ℬ k`. -/
abbrev TruncatedGroup (k : ℕ) := CharacterGroup R H A ⧸ higherDegreeNormalSubgroup (A := A) ℬ k

end GroupTrunc

end Truncated

end ConnesKreimer

end PaperLib
