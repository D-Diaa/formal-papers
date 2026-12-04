module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
public import PaperLib.NumberTheory.ModularForms.PuncturedSiegelDistribution.PuncturedKubertDistrib
public import PaperLib.RepresentationTheory.Character.GroupDeterminant.Basic
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.LValues

/-!
# Odd/Even Bernoulli Regulators, Dedekind–Frobenius Determinants, and Nonsplit Cartan Subgroups

Character-theoretic determinant theory and unconditional nonvanishing of 1D and 2D second
Bernoulli (`B₂`) regulators at prime-power levels, following Kubert and Lang (*Modular Units*,
Chapter 3). All constructions and proofs use standard Lean axioms.
-/

public section

namespace PaperLib.PuncturedSiegelDistribution

open scoped BigOperators Matrix Real
local instance (priority := low) instNeZeroPrimeBCR {p : ℕ} [hp : Fact p.Prime] : NeZero p :=
  ⟨hp.out.ne_zero⟩

/-! ### Section 1: Dedekind–Frobenius Augmentation Determinant Theory -/
section DedekindFrobenius
/-- The augmentation hyperplane `I_G = { v : G → ℂ | ∑ x : G, v x = 0 }`. -/
def augmentationSubmodule (G : Type*) [Fintype G] : Submodule ℂ (G → ℂ) where
  carrier := { v | ∑ x : G, v x = 0 }
  add_mem' {u v} hu hv := by
    change ∑ x : G, (u x + v x) = 0; rw [Finset.sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' c {v} hv := by change ∑ x : G, c * v x = 0; rw [← Finset.mul_sum, hv, mul_zero]
@[simp, grind =]
theorem mem_augmentationSubmodule {G : Type*} [Fintype G] {v : G → ℂ} :
    v ∈ augmentationSubmodule G ↔ ∑ x : G, v x = 0 := by rfl
variable {G : Type*} [CommGroup G]
/-- The character Fourier transform `∑ x : G, ψ x * f x` of `f : G → ℂ` at `ψ : G →* ℂˣ`. -/
def charTransform [Fintype G] (ψ : G →* ℂˣ) (f : G → ℂ) : ℂ := ∑ x : G, (ψ x : ℂ) * f x
@[simp, grind =]
theorem charTransform_apply [Fintype G] (ψ : G →* ℂˣ) (f : G → ℂ) :
    charTransform ψ f = ∑ x : G, (ψ x : ℂ) * f x := by rfl
/-- Any finite abelian group `G` is noncanonically isomorphic to `G →* ℂˣ`. -/
theorem nonempty_monoidHom_complexUnits_mulEquiv [Finite G] : Nonempty ((G →* ℂˣ) ≃* G) :=
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ
/-- The complex character group `G →* ℂˣ` of a finite abelian group `G` is finite. -/
theorem finite_monoidHom_complexUnits [Finite G] : Finite (G →* ℂˣ) :=
  let ⟨e⟩ := nonempty_monoidHom_complexUnits_mulEquiv (G := G); Finite.of_equiv G e.symm.toEquiv
/-- Cardinality equality `Nat.card (G →* ℂˣ) = Nat.card G` for finite abelian `G`. -/
theorem natCard_monoidHom_complexUnits [Finite G] : Nat.card (G →* ℂˣ) = Nat.card G :=
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
/-- Character orthogonality sum: `∑ x : G, (ψ x : ℂ) = 0` for `ψ ≠ 1`. -/
theorem sum_char_eq_zero_of_ne_one [Fintype G] {ψ : G →* ℂˣ} (hψ : ψ ≠ 1) :
    ∑ x : G, (ψ x : ℂ) = 0 := by
  have hex : ∃ g : G, ψ g ≠ 1 := by by_contra h; push Not at h; exact hψ (MonoidHom.ext h)
  rcases hex with ⟨g, hg⟩
  have hshift : (ψ g : ℂ) * ∑ x : G, (ψ x : ℂ) = ∑ x : G, (ψ x : ℂ) := by
    rw [Finset.mul_sum]; simp_rw [← Units.val_mul, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  exact (mul_eq_zero.mp (by linear_combination hshift : ((ψ g : ℂ) - 1) * _ = 0)).resolve_left
    fun h0 => hg (Units.ext (sub_eq_zero.mp h0))
/-- Full character orthogonality `∑ x : G, ψ₁ x * (ψ₂ x)⁻¹ = |G|` if `ψ₁ = ψ₂` else `0`. -/
theorem sum_char_mul_inv [Fintype G] [DecidableEq (G →* ℂˣ)] (ψ₁ ψ₂ : G →* ℂˣ) :
    ∑ x : G, (ψ₁ x : ℂ) * (ψ₂ x : ℂ)⁻¹ = if ψ₁ = ψ₂ then (Fintype.card G : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · simp_rw [show ∀ x : G, (ψ₁ x : ℂ) * (ψ₂ x : ℂ)⁻¹ = ((ψ₁ * ψ₂⁻¹) x : ℂ) from fun _ => by
      simp [MonoidHom.mul_apply, Units.val_mul, Units.val_inv_eq_inv_val]]
    exact sum_char_eq_zero_of_ne_one fun h1 => h (mul_inv_eq_one.mp h1)
/-- Each character vector `x ↦ (ψ x : ℂ)⁻¹` is an eigenvector of `Group.groupMatrix f`. -/
theorem groupMatrix_mulVec_char [Fintype G] (f : G → ℂ) (ψ : G →* ℂˣ) :
    Group.groupMatrix f *ᵥ (fun x : G => (ψ x : ℂ)⁻¹) =
      charTransform ψ f • (fun x : G => (ψ x : ℂ)⁻¹) := by
  ext x; simp only [Matrix.mulVec, dotProduct, Group.groupMatrix_apply, Pi.smul_apply, smul_eq_mul,
    charTransform_apply, Finset.sum_mul]
  let σ : G ≃ G := ⟨fun y => x * y⁻¹, fun z => z⁻¹ * x, fun _ => by group, fun _ => by group⟩
  refine Fintype.sum_equiv σ _ _ fun y => ?_
  have hy : (ψ (x * y⁻¹) : ℂ) * (ψ x : ℂ)⁻¹ = (ψ y : ℂ)⁻¹ := by
    rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]; field_simp [Units.ne_zero (ψ x)]
  simp only [Equiv.coe_fn_mk, σ]; rw [← hy]; ring
/-- `Group.groupMatrix f` preserves the augmentation hyperplane `augmentationSubmodule G`. -/
theorem groupMatrix_mapsTo_augmentation [Fintype G] (f : G → ℂ) :
    augmentationSubmodule G ≤
      (augmentationSubmodule G).comap (Matrix.mulVecLin (Group.groupMatrix f)) := by
  intro v hv; rw [Submodule.mem_comap, mem_augmentationSubmodule]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Group.groupMatrix_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ y : G, ∑ x : G, f (x * y⁻¹) * v y = (∑ z : G, f z) * v y := fun y => by
    rw [← Finset.sum_mul]; congr 1; exact Fintype.sum_equiv (Equiv.mulRight y⁻¹) _ _ (fun _ => rfl)
  simp_rw [hinner, ← Finset.mul_sum]; rw [mem_augmentationSubmodule.mp hv, mul_zero]
/-- Restricted linear endomorphism of `augmentationSubmodule G` induced by `Group.groupMatrix f`. -/
def groupMatrixAugLin [Fintype G] (f : G → ℂ) : Module.End ℂ (augmentationSubmodule G) :=
  (Matrix.mulVecLin (Group.groupMatrix f)).restrict (groupMatrix_mapsTo_augmentation f)
@[simp, grind =]
theorem groupMatrixAugLin_apply [Fintype G] (f : G → ℂ) (v : augmentationSubmodule G) :
    (groupMatrixAugLin f v : G → ℂ) = Group.groupMatrix f *ᵥ (v : G → ℂ) := by rfl
/-- Dimension of the augmentation hyperplane is `Fintype.card G - 1`. -/
theorem finrank_augmentationSubmodule [Fintype G] :
    Module.finrank ℂ (augmentationSubmodule G) = Fintype.card G - 1 := by
  classical
  let φ : (G → ℂ) →ₗ[ℂ] ℂ :=
    ⟨⟨fun v => ∑ x : G, v x, fun _ _ => Finset.sum_add_distrib⟩,
      fun _ _ => by simp [Finset.mul_sum]⟩
  have hker : LinearMap.ker φ = augmentationSubmodule G := Submodule.ext fun _ => Iff.rfl
  have hrng : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun c _ =>
    ⟨fun x => if x = 1 then c else 0, by simp [φ]⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrng, hker, finrank_top, Module.finrank_self, Module.finrank_pi] at hdim; omega
private noncomputable def augmentationCharBasis [Fintype G] [Fintype (G →* ℂˣ)]
    [DecidableEq (G →* ℂˣ)] :
    Module.Basis { ψ : G →* ℂˣ // ψ ≠ 1 } ℂ (augmentationSubmodule G) := by
  classical
  let v : { ψ : G →* ℂˣ // ψ ≠ 1 } → augmentationSubmodule G := fun ψ =>
    ⟨fun x => (ψ.1 x : ℂ)⁻¹, by
      rw [mem_augmentationSubmodule]; simpa [Units.val_inv_eq_inv_val] using
        sum_char_eq_zero_of_ne_one (ψ := ψ.1⁻¹) (fun h =>
          ψ.2 (MonoidHom.ext fun x => inv_eq_one.mp (congrArg (fun f : G →* ℂˣ => f x) h)))⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc ψ₀
    have hpair : ∑ x : G, (ψ₀.1 x : ℂ) *
        (∑ ψ : { ψ : G →* ℂˣ // ψ ≠ 1 }, c ψ * (ψ.1 x : ℂ)⁻¹) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [show ∑ ψ : { ψ : G →* ℂˣ // ψ ≠ 1 }, c ψ * (ψ.1 x : ℂ)⁻¹ = 0 by
          simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
            congrFun (congrArg Subtype.val hc) x, mul_zero]
    simp_rw [Finset.mul_sum] at hpair; rw [Finset.sum_comm] at hpair
    simp_rw [show ∀ ψ : { ψ : G →* ℂˣ // ψ ≠ 1 },
        ∑ x : G, (ψ₀.1 x : ℂ) * (c ψ * (ψ.1 x : ℂ)⁻¹) =
          c ψ * (if ψ₀.1 = ψ.1 then (Fintype.card G : ℂ) else 0) from fun ψ => by
      simp_rw [show ∀ x : G, (ψ₀.1 x : ℂ) * (c ψ * (ψ.1 x : ℂ)⁻¹) =
        c ψ * ((ψ₀.1 x : ℂ) * (ψ.1 x : ℂ)⁻¹) from fun _ => by ring,
        ← Finset.mul_sum, sum_char_mul_inv]] at hpair
    rw [Finset.sum_eq_single ψ₀ (fun ψ _ hne => by
      simp [show ψ₀.1 ≠ ψ.1 from fun h => hne (Subtype.ext h.symm)])
      (fun h => absurd (Finset.mem_univ ψ₀) h)] at hpair
    simp only [↓reduceIte] at hpair
    exact (mul_eq_zero.mp hpair).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli, finrank_augmentationSubmodule, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, natCard_monoidHom_complexUnits,
      Nat.card_eq_fintype_card])).ge
/-- **Dedekind–Frobenius on `I_G`**: `det (groupMatrixAugLin f) = ∏ᶠ ψ ≠ 1, charTransform ψ f`. -/
theorem det_groupMatrixAugLin [Fintype G] (f : G → ℂ) :
    LinearMap.det (groupMatrixAugLin f) =
      ∏ᶠ ψ : { ψ : G →* ℂˣ // ψ ≠ 1 }, charTransform ψ.1 f := by
  classical
  have : Finite (G →* ℂˣ) := finite_monoidHom_complexUnits
  have : Fintype (G →* ℂˣ) := Fintype.ofFinite (G →* ℂˣ)
  rw [finprod_eq_prod_of_fintype]
  let b := augmentationCharBasis (G := G)
  rw [← LinearMap.det_toMatrix b, show LinearMap.toMatrix b b (groupMatrixAugLin f) =
      Matrix.diagonal (fun ψ : { ψ : G →* ℂˣ // ψ ≠ 1 } => charTransform ψ.1 f) from by
    ext ψ₁ ψ₂; rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hbv : groupMatrixAugLin f (b ψ₂) = charTransform ψ₂.1 f • b ψ₂ := Subtype.ext (by
      rw [groupMatrixAugLin_apply, Submodule.coe_smul,
        show (b ψ₂ : G → ℂ) = fun x => (ψ₂.1 x : ℂ)⁻¹ by simp [b, augmentationCharBasis]]
      exact groupMatrix_mulVec_char f ψ₂.1)
    rw [hbv, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply]
    by_cases h : ψ₁ = ψ₂
    · subst h; simp
    · simp [h, Ne.symm h], Matrix.det_diagonal]
/-- Nonvanishing of `LinearMap.det (groupMatrixAugLin f)` when all nontrivial transforms ≠ 0. -/
theorem det_groupMatrixAugLin_ne_zero [Fintype G] (f : G → ℂ)
    (h : ∀ ψ : G →* ℂˣ, ψ ≠ 1 → charTransform ψ f ≠ 0) :
    LinearMap.det (groupMatrixAugLin f) ≠ 0 := by
  classical
  have : Finite (G →* ℂˣ) := finite_monoidHom_complexUnits
  have : Fintype (G →* ℂˣ) := Fintype.ofFinite (G →* ℂˣ)
  rw [det_groupMatrixAugLin, finprod_eq_prod_of_fintype]
  exact Finset.prod_ne_zero_iff.mpr fun ψ _ => h ψ.1 ψ.2
/-- Bijectivity of `groupMatrixAugLin f` on `I_G` when all nontrivial transforms are nonzero. -/
theorem bijective_groupMatrixAugLin [Fintype G] (f : G → ℂ)
    (h : ∀ ψ : G →* ℂˣ, ψ ≠ 1 → charTransform ψ f ≠ 0) :
    Function.Bijective (groupMatrixAugLin f) :=
  (LinearMap.equivOfDetNeZero (groupMatrixAugLin f) (det_groupMatrixAugLin_ne_zero f h)).bijective
end DedekindFrobenius

/-! ### Section 2: Unconditional Nonvanishing of Generalized `B_{2, χ}` at Prime Powers -/
section GeneralizedBernoulliTwo
private theorem castHom_zmod_eq_val_cast {N M : ℕ} [NeZero M] (h : N ∣ M) (x : ZMod M) :
    ZMod.castHom h (ZMod N) x = (x.val : ZMod N) := by
  rw [← map_natCast (ZMod.castHom h (ZMod N)), ZMod.natCast_zmod_val]
private theorem rat_periodicBernoulli_two_zmod {N : ℕ} [NeZero N] (a : ZMod N) :
    Rat.periodicBernoulli 2 ((a.val : ℚ) / N) =
      (Polynomial.bernoulli 2).eval ((a.val : ℚ) / N) := by
  have hlt : (a.val : ℚ) / N < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))]
    exact_mod_cast ZMod.val_lt a
  rw [Rat.periodicBernoulli_eq_eval_fract (by simp), Int.fract_eq_self.mpr ⟨by positivity, hlt⟩]
private theorem rat_periodicBernoulli_two_neg_zmod {N : ℕ} [NeZero N] (a : ZMod N) :
    Rat.periodicBernoulli 2 (((-a).val : ℚ) / N) =
      Rat.periodicBernoulli 2 ((a.val : ℚ) / N) := by
  by_cases hN : N = 1
  · subst hN; rw [Subsingleton.elim (-a) a]
  · have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN
    simpa [bernoulliTwoDistrib_apply] using (PuncturedDistribution.isEven_def _).mp
      (bernoulliTwoDistrib_isEven N) ⟨![a, 1], fun h0 => one_ne_zero (congrFun h0 1)⟩
private theorem sum_periodicBernoulli_two_castHom_fiber {N M : ℕ} [NeZero N] [NeZero M]
    (h : N ∣ M) (x : ZMod N) :
    ∑ y ∈ Finset.univ.filter (fun y : ZMod M => ZMod.castHom h (ZMod N) y = x),
      Rat.periodicBernoulli 2 ((y.val : ℚ) / M) =
    ((M / N : ℕ) : ℚ)⁻¹ * Rat.periodicBernoulli 2 ((x.val : ℚ) / N) := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hq0 : 0 < M / N := Nat.div_pos (Nat.le_of_dvd hM0 h) hN0
  have hMN : M = M / N * N := (Nat.div_mul_cancel h).symm
  have hMN_q : (M : ℚ) = ((M / N : ℕ) : ℚ) * (N : ℚ) := by exact_mod_cast hMN
  have hmod : ∀ y : ZMod M, ZMod.castHom h (ZMod N) y = x → y.val % N = x.val := fun y hy => by
    rw [castHom_zmod_eq_val_cast] at hy; rw [← hy, ZMod.val_natCast]
  have hbij : ∑ y ∈ Finset.univ.filter (fun y : ZMod M => ZMod.castHom h (ZMod N) y = x),
      Rat.periodicBernoulli 2 ((y.val : ℚ) / M) =
      ∑ a ∈ Finset.range (M / N), Rat.periodicBernoulli 2 ((x.val : ℚ) / M +
        (a : ℚ) / (M / N : ℕ)) :=
    Finset.sum_bij (fun y _ => y.val / N)
      (fun y _ => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul
        (by rw [mul_comm, ← hMN]; exact ZMod.val_lt y)))
      (fun y₁ hy₁ y₂ hy₂ heq => ZMod.val_injective M (by
        rw [← Nat.div_add_mod y₁.val N, ← Nat.div_add_mod y₂.val N, heq,
          hmod y₁ (Finset.mem_filter.mp hy₁).2, hmod y₂ (Finset.mem_filter.mp hy₂).2]))
      (fun a ha => by
        have hlt : x.val + a * N < M := by
          calc x.val + a * N < N + a * N := Nat.add_lt_add_right (ZMod.val_lt x) _
            _ = (a + 1) * N := by ring
            _ ≤ M / N * N := Nat.mul_le_mul_right N (Finset.mem_range.mp ha)
            _ = M := hMN.symm
        refine ⟨((x.val + a * N : ℕ) : ZMod M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
            ZMod.natCast_zmod_val]
        · rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_right _ _ hN0,
            Nat.div_eq_of_lt (ZMod.val_lt x), zero_add])
      (fun y hy => by
        have hyq : (y.val : ℚ) = (x.val : ℚ) + ((y.val / N : ℕ) : ℚ) * (N : ℚ) := by
          exact_mod_cast (by
            rw [← hmod y (Finset.mem_filter.mp hy).2, add_comm, mul_comm, Nat.div_add_mod] :
            y.val = x.val + y.val / N * N)
        congr 1; rw [hyq, hMN_q]; field_simp [Nat.cast_ne_zero.mpr hN0.ne',
          Nat.cast_ne_zero.mpr hq0.ne'])
  rw [hbij, Rat.periodicBernoulli_raabe 2 (M / N) hq0 ((x.val : ℚ) / M),
    show (1 - ((2 : ℕ) : ℤ)) = -1 by norm_num, zpow_neg_one, hMN_q]
  congr 2; field_simp [Nat.cast_ne_zero.mpr hN0.ne', Nat.cast_ne_zero.mpr hq0.ne']
/-- Exact formula for `B_{2, 1}` modulo a prime power `p ^ n` (`n ≥ 1`): `(1 - p) / 6`. -/
theorem generalizedBernoulli_two_one_primePow {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n) :
    (1 : DirichletCharacter ℂ (p ^ n)).generalizedBernoulli 2 = (1 - (p : ℂ)) / 6 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩; have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ le_rfl]
  simp only [Nat.reduceSub, pow_one, eq_ratCast]
  have hterm : ∀ a : ZMod (p ^ n), (1 : DirichletCharacter ℂ (p ^ n)) a *
      (((Polynomial.bernoulli 2).eval ((a.val : ℚ) / (p ^ n : ℕ)) : ℚ) : ℂ) =
      ((if ¬ (p ∣ a.val) then Rat.periodicBernoulli 2 ((a.val : ℚ) / (p ^ n : ℕ))
        else 0 : ℚ) : ℂ) := fun a => by
    rw [← rat_periodicBernoulli_two_zmod,
      show (1 : DirichletCharacter ℂ (p ^ n)) a = if a.val.Coprime (p ^ n) then 1 else 0 by
        simpa [ZMod.natCast_zmod_val] using
          DirichletCharacter.one_natCast (R := ℂ) (N := p ^ n) a.val]
    simp only [Nat.coprime_pow_right_iff (Nat.succ_le_iff.mp hn), Nat.coprime_comm,
      hp.out.coprime_iff_not_dvd]; split_ifs <;> simp
  simp_rw [hterm, ← Rat.cast_sum]
  have hb2 : Rat.periodicBernoulli 2 0 = 1 / 6 := by
    rw [Rat.periodicBernoulli_eval_zero]; norm_num [bernoulli]
  have hpn : p ^ n = p * p ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have htotal : ∑ a : ZMod (p ^ n), Rat.periodicBernoulli 2 ((a.val : ℚ) / (p ^ n : ℕ)) =
      (p ^ n : ℚ)⁻¹ * (1 / 6) := by
    simpa [Subsingleton.elim _ (0 : ZMod 1), hb2] using
      sum_periodicBernoulli_two_castHom_fiber (one_dvd (p ^ n)) (0 : ZMod 1)
  have hdiv : ∑ a ∈ Finset.univ.filter (fun a : ZMod (p ^ n) => p ∣ a.val),
      Rat.periodicBernoulli 2 ((a.val : ℚ) / (p ^ n : ℕ)) = (p ^ (n - 1) : ℚ)⁻¹ * (1 / 6) := by
    have hfib := sum_periodicBernoulli_two_castHom_fiber
      (dvd_pow_self p (by omega : n ≠ 0)) (0 : ZMod p)
    have hfeq : Finset.univ.filter (fun y : ZMod (p ^ n) =>
        ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) y = 0) =
        Finset.univ.filter (fun a : ZMod (p ^ n) => p ∣ a.val) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        castHom_zmod_eq_val_cast, ZMod.natCast_eq_zero_iff]
    rw [hfeq, show p ^ n / p = p ^ (n - 1) from
      Nat.div_eq_of_eq_mul_left hp.out.pos (by rw [mul_comm, ← hpn])] at hfib
    simpa [hb2] using hfib
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ZMod (p ^ n))))
    (p := fun a : ZMod (p ^ n) => p ∣ a.val)
    (f := fun a : ZMod (p ^ n) => Rat.periodicBernoulli 2 ((a.val : ℚ) / (p ^ n : ℕ)))
  have hsum_q : ∑ a : ZMod (p ^ n),
      (if ¬ (p ∣ a.val) then Rat.periodicBernoulli 2 ((a.val : ℚ) / (p ^ n : ℕ)) else 0) =
      ((1 - (p : ℚ)) / 6) / (p ^ n : ℚ) := by
    have hpn_q : (p ^ n : ℚ) = (p : ℚ) * (p ^ (n - 1) : ℚ) := by exact_mod_cast hpn
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [← Finset.sum_filter, show ∑ a ∈ Finset.univ.filter (fun a : ZMod (p ^ n) => ¬ p ∣ a.val),
        Rat.periodicBernoulli 2 ((a.val : ℚ) / (p ^ n : ℕ)) =
        (p ^ n : ℚ)⁻¹ * (1 / 6) - (p ^ (n - 1) : ℚ)⁻¹ * (1 / 6) by linarith [hsplit, htotal, hdiv],
      hpn_q]; field_simp [hp0, pow_ne_zero (n - 1) hp0]
  rw [hsum_q]; push_cast
  field_simp [pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℂ) ≠ 0)]
/-- For nontrivial `χ` mod `p ^ n` (`n ≥ 1`), `B_{2, χ} = B_{2, χ.primitiveCharacter}`. -/
theorem generalizedBernoulli_two_eq_primitive_primePow {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    {χ : DirichletCharacter ℂ (p ^ n)} [NeZero χ.conductor] (hχ : χ ≠ 1) :
    χ.generalizedBernoulli 2 = χ.primitiveCharacter.generalizedBernoulli 2 := by
  have hcdvd : χ.conductor ∣ p ^ n := χ.conductor_dvd_level
  rcases (Nat.dvd_prime_pow hp.out).mp hcdvd with ⟨m, _, hcm⟩
  have hpdvd_c : p ∣ χ.conductor := by
    have : 1 ≤ m := by
      by_contra hm0; rw [show m = 0 by omega, pow_zero] at hcm
      exact hχ (χ.eq_one_iff_conductor_eq_one.mpr hcm)
    rw [hcm]; exact dvd_pow_self p (by omega)
  have hchi_eq : ∀ a : ZMod (p ^ n),
      χ a = χ.primitiveCharacter (ZMod.castHom hcdvd (ZMod χ.conductor) a) := fun a => by
    by_cases hu : IsUnit a
    · rcases hu with ⟨u, rfl⟩; conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]; rfl
    · have hdiv : p ∣ a.val := by_contra fun hndiv => hu (by
        rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
        exact (Nat.coprime_pow_right_iff (by omega : 0 < n) a.val p).mpr
          (hp.out.coprime_iff_not_dvd.mpr hndiv).symm)
      have hdiv_c : p ∣ (ZMod.castHom hcdvd (ZMod χ.conductor) a).val := by
        rw [castHom_zmod_eq_val_cast, ZMod.val_natCast]; exact (Nat.dvd_mod_iff hpdvd_c).mpr hdiv
      have hnu_c : ¬ IsUnit (ZMod.castHom hcdvd (ZMod χ.conductor) a) := by
        rw [← ZMod.natCast_zmod_val (ZMod.castHom hcdvd (ZMod χ.conductor) a),
          ZMod.isUnit_iff_coprime]
        exact fun hcop => hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdiv_c hpdvd_c)
      rw [χ.map_nonunit hu, χ.primitiveCharacter.map_nonunit hnu_c]
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ le_rfl,
    DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval
      χ.primitiveCharacter le_rfl]
  simp only [Nat.reduceSub, pow_one, eq_ratCast]; simp_rw [← rat_periodicBernoulli_two_zmod,
    hchi_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := ZMod.castHom hcdvd (ZMod χ.conductor)) (fun _ _ => Finset.mem_univ _)]
  have hfiber : ∀ x : ZMod χ.conductor,
      ∑ y ∈ Finset.univ.filter
        (fun y : ZMod (p ^ n) => ZMod.castHom hcdvd (ZMod χ.conductor) y = x),
        χ.primitiveCharacter (ZMod.castHom hcdvd (ZMod χ.conductor) y) *
          (Rat.periodicBernoulli 2 ((y.val : ℚ) / (p ^ n : ℕ)) : ℂ) =
      χ.primitiveCharacter x * ((((p ^ n / χ.conductor : ℕ) : ℚ)⁻¹ *
          Rat.periodicBernoulli 2 ((x.val : ℚ) / (χ.conductor : ℕ)) : ℚ) : ℂ) := fun x => by
    rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),
      ← Finset.mul_sum, ← Rat.cast_sum, sum_periodicBernoulli_two_castHom_fiber hcdvd x]
  simp_rw [hfiber]; push_cast
  have hprod_c : (p : ℂ) ^ n = (χ.conductor : ℂ) * ((p ^ n / χ.conductor : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' hcdvd).symm
  have hq0 : ((p ^ n / χ.conductor : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt
    (Nat.div_pos (Nat.le_of_dvd (pow_pos hp.out.pos n) hcdvd)
      (Nat.pos_of_ne_zero χ.conductor_ne_zero)))
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [hprod_c]; field_simp [hq0]
private theorem tsum_int_dirichlet_zpow_neg_two {N : ℕ} (χ : DirichletCharacter ℂ N)
    (heven : χ.Even) :
    ∑' n : ℤ, χ (n : ZMod N) * (n : ℂ) ^ (-2 : ℤ) = 2 * LSeries (fun m : ℕ => χ m) 2 := by
  have hterm_L : ∀ m : ℕ, LSeries.term (fun k : ℕ => χ k) 2 m =
      χ (m : ZMod N) * (m : ℂ) ^ (-2 : ℤ) := fun m => by
    rw [LSeries.term]; split_ifs with hm <;> [subst hm; skip] <;> simp [zpow_neg, div_eq_mul_inv]
  have hsum_nat : Summable (fun m : ℕ => χ (m : ZMod N) * (m : ℂ) ^ (-2 : ℤ)) :=
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ (s := 2) (by norm_num)).congr hterm_L
  have hterm_neg : ∀ m : ℕ, χ ((-(m : ℤ) : ℤ) : ZMod N) * ((-(m : ℤ) : ℤ) : ℂ) ^ (-2 : ℤ) =
      χ (m : ZMod N) * (m : ℂ) ^ (-2 : ℤ) := fun m => by
    have h1 : χ (-(m : ZMod N)) = χ (m : ZMod N) := by rw [← neg_one_mul, map_mul, heven, one_mul]
    simpa [Int.cast_neg, Int.cast_natCast, zpow_neg, sq] using congrArg (· * (m : ℂ) ^ (-2 : ℤ)) h1
  have hsum_neg : Summable (fun m : ℕ =>
      χ (((-((m : ℤ) + 1) : ℤ) : ZMod N)) * ((-((m : ℤ) + 1) : ℤ) : ℂ) ^ (-2 : ℤ)) :=
    (hsum_nat.comp_injective Nat.succ_injective).congr fun m => by
      simpa [Nat.cast_add, Nat.cast_one] using (hterm_neg (m + 1)).symm
  rw [tsum_of_nat_of_neg_add_one (by simpa using hsum_nat) hsum_neg]
  have hneg_eq : (∑' m : ℕ, χ (((-((m : ℤ) + 1) : ℤ) : ZMod N)) *
      ((-((m : ℤ) + 1) : ℤ) : ℂ) ^ (-2 : ℤ)) = ∑' m : ℕ, χ (m : ZMod N) * (m : ℂ) ^ (-2 : ℤ) := by
    rw [tsum_congr fun m => by simpa [Nat.cast_add, Nat.cast_one] using hterm_neg (m + 1)]
    have h0 := hsum_nat.tsum_eq_zero_add
    rw [show χ ((0 : ℕ) : ZMod N) * ((0 : ℕ) : ℂ) ^ (-2 : ℤ) = 0 by simp, zero_add] at h0
    simpa [Nat.cast_add, Nat.cast_one] using h0.symm
  rw [hneg_eq, LSeries, tsum_congr hterm_L]; simp [two_mul]
/-- Unconditional nonvanishing of `B_{2, χ}` for every primitive even Dirichlet character `χ`. -/
theorem generalizedBernoulli_two_ne_zero_of_isPrimitive_even {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (heven : χ.Even) :
    χ.generalizedBernoulli 2 ≠ 0 := by
  have hval := DirichletCharacter.gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli χ hprim le_rfl
  have htsum : (∑' n : ℤ, χ⁻¹ (n : ZMod N) * (n : ℂ) ^ (-(2 : ℕ) : ℤ)) =
      2 * LSeries (fun m : ℕ => χ⁻¹ m) 2 := by
    simpa using tsum_int_dirichlet_zpow_neg_two χ⁻¹ ((DirichletCharacter.even_inv_iff χ).mpr heven)
  intro h0; rw [h0, mul_zero, htsum] at hval
  exact mul_ne_zero
    (DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hprim (ZMod.isPrimitive_stdAddChar N))
    (mul_ne_zero two_ne_zero
      (DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ⁻¹ (by norm_num))) hval
/-- Unconditional nonvanishing: `B_{2, χ} ≠ 0` for every even `χ` mod `p ^ n` (`n ≥ 1`). -/
theorem generalizedBernoulli_two_ne_zero_of_even_primePow {p n : ℕ} [hp : Fact p.Prime]
    (hn : 1 ≤ n) {χ : DirichletCharacter ℂ (p ^ n)} (hχ : χ.Even) :
    χ.generalizedBernoulli 2 ≠ 0 := by
  by_cases h1 : χ = 1
  · subst h1; rw [generalizedBernoulli_two_one_primePow hn]
    have hp2 : (2 : ℕ) ≤ p := hp.out.two_le
    exact div_ne_zero (fun heq => by
      have : p = 1 := Nat.cast_injective (show (p : ℂ) = (1 : ℕ) by
        push_cast; linear_combination -heq)
      omega) (by norm_num)
  · have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    rw [generalizedBernoulli_two_eq_primitive_primePow hn h1]
    have h := DirichletCharacter.even_changeLevel_iff χ.conductor_dvd_level χ.primitiveCharacter
    rw [χ.changeLevel_primitiveCharacter] at h
    exact generalizedBernoulli_two_ne_zero_of_isPrimitive_even
      χ.primitiveCharacter_isPrimitive (h.mp hχ)
end GeneralizedBernoulliTwo

/-! ### Section 3: 1D Bernoulli–Cartan Regulator on `(ZMod (p ^ n))ˣ / {±1}` -/
section Regulator1D
/-- The decidable two-element subgroup `{1, s}` generated by an involution `s * s = 1`. -/
def involutionSubgroup {G : Type*} [CommGroup G] (s : G) (hs : s * s = 1) : Subgroup G where
  carrier := { g | g = 1 ∨ g = s }
  mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hs]
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl) <;> [exact Or.inl inv_one; exact Or.inr (inv_eq_of_mul_eq_one_right hs)]
@[simp, grind =]
theorem mem_involutionSubgroup {G : Type*} [CommGroup G] {s : G} (hs : s * s = 1) (g : G) :
    g ∈ involutionSubgroup s hs ↔ g = 1 ∨ g = s := by rfl
instance instDecidablePredInvolutionSubgroup {G : Type*} [CommGroup G] [DecidableEq G]
    (s : G) (hs : s * s = 1) : DecidablePred (· ∈ involutionSubgroup s hs) :=
  fun g => inferInstanceAs (Decidable (g = 1 ∨ g = s))
/-- `involutionSubgroup s hs` coincides with `Subgroup.zpowers s`. -/
theorem involutionSubgroup_eq_zpowers {G : Type*} [CommGroup G] (s : G) (hs : s * s = 1) :
    involutionSubgroup s hs = Subgroup.zpowers s := by
  ext g; simp only [mem_involutionSubgroup, Subgroup.mem_zpowers_iff]
  refine ⟨fun h => h.elim (fun hg => ⟨0, by simp [hg]⟩) (fun hg => ⟨1, by simp [hg]⟩),
    fun ⟨k, hk⟩ => ?_⟩
  subst hk
  have hpow : ∀ m : ℕ, s ^ m = 1 ∨ s ^ m = s := fun m => by
    induction m with
    | zero => exact Or.inl (pow_zero s)
    | succ m ih => rcases ih with h | h <;>
        [exact Or.inr (by simp [pow_succ, h]); exact Or.inl (by simp [pow_succ, h, hs])]
  cases k with
  | ofNat m => simpa using hpow m
  | negSucc m => rcases hpow (m + 1) with h | h <;>
      [exact Or.inl (by rw [zpow_negSucc, h, inv_one]);
       exact Or.inr (by rw [zpow_negSucc, h, inv_eq_of_mul_eq_one_right hs])]
private theorem sum_eq_two_mul_sum_quotient {G : Type*} [CommGroup G] [Fintype G]
    {s : G} (hs : s * s = 1) (hne : s ≠ 1) [Fintype (G ⧸ involutionSubgroup s hs)]
    (f : G → ℂ) (hf : ∀ g, f (g * s) = f g) (fbar : G ⧸ involutionSubgroup s hs → ℂ)
    (hfbar : ∀ g : G, fbar (QuotientGroup.mk g) = f g) :
    ∑ g : G, f g = 2 * ∑ u : G ⧸ involutionSubgroup s hs, fbar u := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := (QuotientGroup.mk : G → G ⧸ involutionSubgroup s hs)) (fun _ _ => Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rcases QuotientGroup.mk_surjective u with ⟨g₀, rfl⟩
  have hinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have hfib : Finset.univ.filter (fun g : G => (QuotientGroup.mk g :
      G ⧸ involutionSubgroup s hs) = QuotientGroup.mk g₀) = {g₀, g₀ * s} := by
    ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, QuotientGroup.eq, mem_involutionSubgroup]
    exact ⟨fun h => h.elim (fun h1 => Or.inl (eq_of_inv_mul_eq_one h1))
        (fun h2 => Or.inr (by simpa [mul_assoc, hs] using (congrArg (fun x => g * x * s) h2).symm)),
      fun h => h.elim (fun hg => Or.inl (by rw [hg, inv_mul_cancel]))
        (fun hg => Or.inr (by rw [hg, mul_inv_rev, hinv, mul_assoc, inv_mul_cancel, mul_one]))⟩
  rw [hfib, Finset.sum_pair (fun h => hne (mul_left_cancel (a := g₀) (by rw [mul_one, ← h]))),
    hf g₀, hfbar g₀, two_mul]
/-- The quotient group `(ZMod N)ˣ / {±1}` of units modulo sign. -/
abbrev EvenUnitQuot (N : ℕ) := (ZMod N)ˣ ⧸ involutionSubgroup (-1 : (ZMod N)ˣ) (by simp)
/-- Canonical projection `(ZMod N)ˣ →* EvenUnitQuot N`. -/
def evenUnitQuotMk (N : ℕ) : (ZMod N)ˣ →* EvenUnitQuot N :=
  QuotientGroup.mk' (involutionSubgroup (-1 : (ZMod N)ˣ) (by simp))
/-- The rational `B₂`-function on `EvenUnitQuot N`: `u ↦ B₂({u / N})`. -/
noncomputable def bernoulliTwoEvenUnit (N : ℕ) [NeZero N] : EvenUnitQuot N → ℚ :=
  fun q => Quotient.liftOn' q
    (fun u : (ZMod N)ˣ => Rat.periodicBernoulli 2 (((u : ZMod N).val : ℚ) / N))
    (fun a b hab => by
      rcases (mem_involutionSubgroup _ _).mp (QuotientGroup.leftRel_apply.mp hab) with h1 | h2
      · rw [(inv_mul_eq_one.mp h1).symm]
      · have hba : b = -a := by simpa [← mul_assoc] using congrArg (a * ·) h2
        rw [hba, Units.val_neg, rat_periodicBernoulli_two_neg_zmod])
@[simp, grind =]
theorem bernoulliTwoEvenUnit_mk (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    bernoulliTwoEvenUnit N (evenUnitQuotMk N u) =
      Rat.periodicBernoulli 2 (((u : ZMod N).val : ℚ) / N) := by rfl
/-- The 1D rational Bernoulli–Cartan regulator matrix on `EvenUnitQuot N`. -/
noncomputable def bernoulliRegulator1D (N : ℕ) [NeZero N] :
    Matrix (EvenUnitQuot N) (EvenUnitQuot N) ℚ :=
  Group.groupMatrix (bernoulliTwoEvenUnit N)
@[simp, grind =]
theorem bernoulliRegulator1D_apply (N : ℕ) [NeZero N] (u v : EvenUnitQuot N) :
    bernoulliRegulator1D N u v = bernoulliTwoEvenUnit N (u * v⁻¹) := by rfl
/-- Canonical bijection between `(EvenUnitQuot N →* ℂˣ)` and even Dirichlet characters mod `N`. -/
noncomputable def evenCharEquiv (N : ℕ) :
    (EvenUnitQuot N →* ℂˣ) ≃ { χ : DirichletCharacter ℂ N // χ.Even } where
  toFun ψ := ⟨MulChar.ofUnitHom (ψ.comp (evenUnitQuotMk N)), by
    change MulChar.ofUnitHom (ψ.comp (evenUnitQuotMk N)) (-1 : (ZMod N)ˣ) = 1
    rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      show evenUnitQuotMk N (-1) = 1 from (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl),
      map_one, Units.val_one]⟩
  invFun χ := QuotientGroup.lift (involutionSubgroup (-1 : (ZMod N)ˣ) (by simp)) χ.1.toUnitHom
    (fun g hg => by rcases (mem_involutionSubgroup _ _).mp hg with rfl | rfl <;>
      [exact map_one _; exact χ.2.toUnitHom_eval_neg_one])
  left_inv ψ := MonoidHom.ext fun u => by
    rcases QuotientGroup.mk_surjective u with ⟨g, rfl⟩; exact Units.ext (MulChar.ofUnitHom_coe _ g)
  right_inv χ := by apply Subtype.ext; apply MulChar.ext; intro g; simp [evenUnitQuotMk]
private theorem groupDet_eq_prod_charTransform {G : Type*} [CommGroup G] [Fintype G]
    [Fintype (G →* ℂˣ)] (f : G → ℂ) :
    Group.groupDet f = ∏ ψ : G →* ℂˣ, charTransform ψ f := by
  classical
  rw [Group.groupDet_eq_det]; rcases nonempty_monoidHom_complexUnits_mulEquiv (G := G) with ⟨e⟩
  let e' : G ≃ (G →* ℂˣ) := e.symm.toEquiv
  let U : Matrix G G ℂ := Matrix.of fun x y => ((e' y x : ℂ)⁻¹)
  let V : Matrix G G ℂ := Matrix.of fun x y => (e' x y : ℂ)
  have hVU : V * U = (Fintype.card G : ℂ) • (1 : Matrix G G ℂ) := by
    ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Matrix.of_apply, V, U]
    rw [sum_char_mul_inv (e' i) (e' j)]; simp [e'.injective.eq_iff]
  have hdetU : U.det ≠ 0 := fun h0 => by
    have h := congrArg Matrix.det hVU
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at h
    exact pow_ne_zero (Fintype.card G) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h.symm
  have hdiag : Group.groupMatrix f * U = U * Matrix.diagonal (fun y => charTransform (e' y) f) := by
    ext x y; rw [Matrix.mul_diagonal]
    have hcol := congrFun (groupMatrix_mulVec_char f (e' y)) x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcol
    simpa [Matrix.mul_apply, Matrix.of_apply, U, mul_comm] using hcol
  have hd := congrArg Matrix.det hdiag
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hd
  have hprod : (Group.groupMatrix f).det = ∏ y : G, charTransform (e' y) f :=
    mul_right_cancel₀ hdetU (by rw [hd, mul_comm])
  rw [hprod]; exact Fintype.prod_equiv e' _ _ fun _ => rfl
/-- Exact Dirichlet-character product formula for `(bernoulliRegulator1D N).det` (`N > 2`). -/
theorem det_bernoulliRegulator1D_eq_prod {N : ℕ} [NeZero N] (hN : 2 < N)
    [DecidablePred (fun χ : DirichletCharacter ℂ N => χ.Even)] :
    ((bernoulliRegulator1D N).det : ℂ) =
      ∏ χ : { χ : DirichletCharacter ℂ N // χ.Even },
        (1 / (2 * (N : ℂ))) * χ.1.generalizedBernoulli 2 := by
  classical
  have : Finite (EvenUnitQuot N →* ℂˣ) := finite_monoidHom_complexUnits
  have : Fintype (EvenUnitQuot N →* ℂˣ) := Fintype.ofFinite (EvenUnitQuot N →* ℂˣ)
  have hcast : ((bernoulliRegulator1D N).det : ℂ) =
      Group.groupDet (fun u : EvenUnitQuot N => (bernoulliTwoEvenUnit N u : ℂ)) := by
    rw [Group.groupDet_eq_det]
    change Rat.castHom ℂ (bernoulliRegulator1D N).det = _
    rw [(Rat.castHom ℂ).map_det (bernoulliRegulator1D N)]; rfl
  rw [hcast, groupDet_eq_prod_charTransform]
  refine Fintype.prod_equiv (evenCharEquiv N) _ _ fun ψ => ?_
  have hneg_ne : (-1 : (ZMod N)ˣ) ≠ 1 := fun h => by
    have h1 : (-1 : ZMod N) = 1 := congrArg Units.val h
    have h2 : (2 : ZMod N) = 0 := by linear_combination -h1
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h2)); omega
  let χ : DirichletCharacter ℂ N := (evenCharEquiv N ψ).1
  have hχ : χ.Even := (evenCharEquiv N ψ).2
  have hdouble : 2 * charTransform ψ (fun u => (bernoulliTwoEvenUnit N u : ℂ)) =
      ∑ u : (ZMod N)ˣ, (χ u : ℂ) * (Rat.periodicBernoulli 2 (((u : ZMod N).val : ℚ) / N) : ℂ) :=
    (sum_eq_two_mul_sum_quotient (s := (-1 : (ZMod N)ˣ)) (by simp) hneg_ne
      (fun u => (χ u : ℂ) * (Rat.periodicBernoulli 2 (((u : ZMod N).val : ℚ) / N) : ℂ))
      (fun u => by
        rw [show χ ((u * (-1 : (ZMod N)ˣ) : (ZMod N)ˣ) : ZMod N) = χ (u : ZMod N) by
          rw [Units.val_mul, Units.val_neg, Units.val_one, mul_neg, mul_one, ← neg_one_mul,
            map_mul, hχ, one_mul],
          show Rat.periodicBernoulli 2
            ((((u * (-1 : (ZMod N)ˣ) : (ZMod N)ˣ) : ZMod N).val : ℚ) / N) =
            Rat.periodicBernoulli 2 (((u : ZMod N).val : ℚ) / N) by
          rw [Units.val_mul, Units.val_neg, Units.val_one, mul_neg, mul_one]
          exact rat_periodicBernoulli_two_neg_zmod (u : ZMod N)])
      (fun u => (ψ u : ℂ) * (bernoulliTwoEvenUnit N u : ℂ))
      (fun u => by simp only [χ, evenCharEquiv, Equiv.coe_fn_mk, MulChar.ofUnitHom_coe,
        MonoidHom.comp_apply]; rfl)).symm
  have hsum_zmod : ∑ u : (ZMod N)ˣ, (χ u : ℂ) *
        (Rat.periodicBernoulli 2 (((u : ZMod N).val : ℚ) / N) : ℂ) =
      ∑ a : ZMod N, χ a * (((Polynomial.bernoulli 2).eval ((a.val : ℚ) / N) : ℚ) : ℂ) := by
    simp_rw [rat_periodicBernoulli_two_zmod]; symm
    rw [← Finset.sum_subset
      (Finset.subset_univ (Finset.univ.image (Units.val : (ZMod N)ˣ → ZMod N)))]
    · exact Finset.sum_image (fun _ _ _ _ h => Units.ext h)
    · exact fun a _ ha => by
        rw [χ.map_nonunit (fun ⟨u, hu⟩ => ha (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)),
          zero_mul]
  have hgen := DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ le_rfl
  simp only [Nat.reduceSub, pow_one, eq_ratCast] at hgen; rw [hsum_zmod] at hdouble
  change charTransform ψ (fun u => (bernoulliTwoEvenUnit N u : ℂ)) =
    (1 / (2 * (N : ℂ))) * χ.generalizedBernoulli 2
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]; linear_combination (N : ℂ) * hdouble - hgen
/-- Unconditional nonvanishing of `(bernoulliRegulator1D (p ^ n)).det` for odd `p`, `n ≥ 1`. -/
theorem det_bernoulliRegulator1D_ne_zero {p n : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2)
    (hn : 1 ≤ n) : (bernoulliRegulator1D (p ^ n)).det ≠ 0 := by
  classical
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hgt2 : 2 < p ^ n := lt_of_lt_of_le (by omega) (le_trans hp3 (Nat.le_self_pow (by omega) p))
  intro h0; have hc : ((bernoulliRegulator1D (p ^ n)).det : ℂ) = 0 := by simp [h0]
  rw [det_bernoulliRegulator1D_eq_prod hgt2] at hc
  exact Finset.prod_ne_zero_iff.mpr (fun χ _ => mul_ne_zero
    (one_div_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne (p ^ n)))))
    (generalizedBernoulli_two_ne_zero_of_even_primePow hn χ.2)) hc
end Regulator1D

/-! ### Section 4: 2D Nonsplit Cartan Subgroup & Full Bernoulli–Cartan Regulator -/
section NonsplitCartan
/-- Scoped `Fintype` instance on `QuadraticAlgebra R a b` via `QuadraticAlgebra.equivProd`. -/
scoped instance instFintypeQuadraticAlgebra {R : Type*} [Fintype R] {a b : R} :
    Fintype (QuadraticAlgebra R a b) :=
  Fintype.ofEquiv (R × R) (QuadraticAlgebra.equivProd a b).symm
/-- Right-regular matrix representation `QuadraticAlgebra R a b →+* Matrix (Fin 2) (Fin 2) R`. -/
def quadToMatrix {R : Type*} [CommRing R] {a b : R} :
    QuadraticAlgebra R a b →+* Matrix (Fin 2) (Fin 2) R where
  toFun z := !![z.re, z.im; a * z.im, z.re + b * z.im]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one]
  map_mul' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,
    Fin.sum_univ_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
theorem quadToMatrix_injective {R : Type*} [CommRing R] {a b : R} :
    Function.Injective (quadToMatrix (R := R) (a := a) (b := b)) := fun _ _ h =>
  QuadraticAlgebra.ext (by simpa [quadToMatrix] using congrFun (congrFun h 0) 0)
    (by simpa [quadToMatrix] using congrFun (congrFun h 0) 1)
theorem vecMul_quadToMatrix {R : Type*} [CommRing R] {a b : R} (w z : QuadraticAlgebra R a b) :
    ![w.re, w.im] ᵥ* quadToMatrix z = ![(w * z).re, (w * z).im] := by
  ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, quadToMatrix, Fin.sum_univ_two,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
private def quadMapHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a b : R} {a' b' : S}
    (ha : f a = a') (hb : f b = b') : QuadraticAlgebra R a b →+* QuadraticAlgebra S a' b' :=
  ha ▸ hb ▸ QuadraticAlgebra.mapRingHom f a b
private theorem quadMapHom_re {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a b : R}
    {a' b' : S} (ha : f a = a') (hb : f b = b') (z : QuadraticAlgebra R a b) :
    (quadMapHom f ha hb z).re = f z.re := by subst ha; subst hb; rfl
private theorem quadMapHom_im {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a b : R}
    {a' b' : S} (ha : f a = a') (hb : f b = b') (z : QuadraticAlgebra R a b) :
    (quadMapHom f ha hb z).im = f z.im := by subst ha; subst hb; rfl
/-- Nonsplitness of `X² - t X + d` modulo `p`: `a₀² + t a₀ a₁ + d a₁² = 0` only at `(0, 0)`. -/
def IsNonsplitQuad (p : ℕ) (t d : ℤ) : Prop :=
  ∀ a₀ a₁ : ZMod p, a₀ ^ 2 + (t : ZMod p) * a₀ * a₁ + (d : ZMod p) * a₁ ^ 2 = 0 →
    a₀ = 0 ∧ a₁ = 0
/-- Nonsplit Cartan subgroup `(QuadraticAlgebra (ZMod (p ^ n)) (-d) t)ˣ`. -/
abbrev CartanGroup (p n : ℕ) (t d : ℤ) :=
  (QuadraticAlgebra (ZMod (p ^ n)) (-(d : ZMod (p ^ n))) (t : ZMod (p ^ n)))ˣ
/-- Injective group homomorphism `CartanGroup p n t d →* GL (Fin 2) (ZMod (p ^ n))`. -/
def cartanToGL {p n : ℕ} {t d : ℤ} : CartanGroup p n t d →* GL (Fin 2) (ZMod (p ^ n)) :=
  Units.map quadToMatrix.toMonoidHom
theorem cartanToGL_injective {p n : ℕ} {t d : ℤ} :
    Function.Injective (cartanToGL (p := p) (n := n) (t := t) (d := d)) := fun _ _ h =>
  Units.ext (quadToMatrix_injective (congrArg Units.val h))
/-- Reduction homomorphism `CartanGroup p n t d →* CartanGroup p m t d` for `m ≤ n`. -/
def cartanCastHom {p m n : ℕ} (hmn : m ≤ n) (t d : ℤ) :
    CartanGroup p n t d →* CartanGroup p m t d :=
  Units.map (quadMapHom (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)))
    (by rw [map_neg, map_intCast]) (map_intCast _ t)).toMonoidHom
private theorem dvd_zmod_primePow_iff {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    (x : ZMod (p ^ n)) :
    (p : ZMod (p ^ n)) ∣ x ↔ ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) x = 0 := by
  rw [castHom_zmod_eq_val_cast, ZMod.natCast_eq_zero_iff]
  refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨q, hq⟩ =>
    ⟨(q : ZMod (p ^ n)), by rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]⟩⟩
  have h1 : ((p * c.val : ℕ) : ZMod (p ^ n)) = (x.val : ZMod (p ^ n)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hc]
  have hp_dvd : (p : ℤ) ∣ (p * c.val : ℤ) - (x.val : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega : n ≠ 0)))
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [← Nat.cast_mul, h1, sub_self]))
  exact Int.natCast_dvd_natCast.mp (by simpa using dvd_sub (dvd_mul_right (p : ℤ) c.val) hp_dvd)
private theorem isUnit_zmod_primePow_iff {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    (x : ZMod (p ^ n)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) x ≠ 0 := by
  rw [castHom_zmod_eq_val_cast, ne_eq, ZMod.natCast_eq_zero_iff]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < n), Nat.coprime_comm,
    hp.out.coprime_iff_not_dvd]
/-- Characterization of units in `QuadraticAlgebra (ZMod (p ^ n)) (-d) t` under nonsplitness. -/
theorem isUnit_quadraticAlgebra_primePow_iff {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    {t d : ℤ} (hns : IsNonsplitQuad p t d)
    (a : QuadraticAlgebra (ZMod (p ^ n)) (-(d : ZMod (p ^ n))) (t : ZMod (p ^ n))) :
    IsUnit a ↔ ¬ ((p : ZMod (p ^ n)) ∣ a.re ∧ (p : ZMod (p ^ n)) ∣ a.im) := by
  let πp := ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p)
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, isUnit_zmod_primePow_iff hn,
    dvd_zmod_primePow_iff hn, dvd_zmod_primePow_iff hn,
    show πp a.norm = (πp a.re) ^ 2 + (t : ZMod p) * (πp a.re) * (πp a.im) +
      (d : ZMod p) * (πp a.im) ^ 2 by
      simp only [QuadraticAlgebra.norm_def, map_sub, map_add, map_mul, map_neg, map_intCast]; ring]
  exact ⟨fun hne ⟨h0, h1⟩ => hne (by simp [πp, h0, h1]), fun hnot h0 => hnot (hns _ _ h0)⟩
/-- Under nonsplitness mod `p`, `a` is a unit iff `![a.re, a.im]` is primitive mod `p ^ n`. -/
theorem isUnit_quadraticAlgebra_iff_isPrimitive {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    {t d : ℤ} (hns : IsNonsplitQuad p t d)
    (a : QuadraticAlgebra (ZMod (p ^ n)) (-(d : ZMod (p ^ n))) (t : ZMod (p ^ n)))
    (ha : ![a.re, a.im] ≠ 0) :
    IsUnit a ↔ (⟨![a.re, a.im], ha⟩ : PuncturedTorsion (p ^ n)).IsPrimitive := by
  rw [isUnit_quadraticAlgebra_primePow_iff hn hns,
    PuncturedTorsion.isPrimitive_primePow_iff hp.out hn]
  rfl
private theorem isUnit_quadraticAlgebra_of_castHom {p m n : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    (hmn : m ≤ n) {t d : ℤ} (hns : IsNonsplitQuad p t d)
    {y : QuadraticAlgebra (ZMod (p ^ n)) (-(d : ZMod (p ^ n))) (t : ZMod (p ^ n))}
    (hu : IsUnit (quadMapHom (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)))
      (by rw [map_neg, map_intCast]) (map_intCast _ t) y)) : IsUnit y := by
  rw [isUnit_quadraticAlgebra_primePow_iff (le_trans hm hmn) hns]; intro ⟨h0, h1⟩
  rw [dvd_zmod_primePow_iff (le_trans hm hmn)] at h0 h1
  have hc : ∀ z : ZMod (p ^ n), ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)
      (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) z) =
      ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) z :=
    RingHom.congr_fun (ZMod.castHom_comp (dvd_pow_self p (by omega : m ≠ 0)) (pow_dvd_pow p hmn))
  exact ((isUnit_quadraticAlgebra_primePow_iff hm hns _).mp hu)
    ⟨(dvd_zmod_primePow_iff hm _).mpr (by rw [quadMapHom_re]; exact (hc _).trans h0),
     (dvd_zmod_primePow_iff hm _).mpr (by rw [quadMapHom_im]; exact (hc _).trans h1)⟩
private def nonUnitQuadEquiv {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n) {t d : ℤ}
    (hns : IsNonsplitQuad p t d) :
    { a : QuadraticAlgebra (ZMod (p ^ n)) (-(d : ZMod (p ^ n))) (t : ZMod (p ^ n)) //
        ¬ IsUnit a } ≃ ZMod (p ^ (n - 1)) × ZMod (p ^ (n - 1)) :=
  have hpn : p ^ n = p * p ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  { toFun := fun a => ((a.1.re.val / p : ℕ), (a.1.im.val / p : ℕ))
    invFun := fun q => ⟨⟨((p * q.1.val : ℕ) : ZMod (p ^ n)), ((p * q.2.val : ℕ) : ZMod (p ^ n))⟩,
      by rw [isUnit_quadraticAlgebra_primePow_iff hn hns, not_not]
         exact ⟨⟨q.1.val, by push_cast; rfl⟩, ⟨q.2.val, by push_cast; rfl⟩⟩⟩
    left_inv := fun a => by
      have ha := not_not.mp ((isUnit_quadraticAlgebra_primePow_iff hn hns a.1).not.mp a.2)
      have hrec : ∀ x : ZMod (p ^ n), (p : ZMod (p ^ n)) ∣ x →
          (((p * ((x.val / p : ℕ) : ZMod (p ^ (n - 1))).val : ℕ)) : ZMod (p ^ n)) = x := by
        intro x hx
        have hd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp
          (castHom_zmod_eq_val_cast (dvd_pow_self p (by omega : n ≠ 0)) x ▸
            (dvd_zmod_primePow_iff hn x).mp hx)
        rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (hpn ▸ ZMod.val_lt _)),
          Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]
      exact Subtype.ext (QuadraticAlgebra.ext (hrec _ ha.1) (hrec _ ha.2))
    right_inv := fun q => by
      have hrec : ∀ x : ZMod (p ^ (n - 1)),
          (((((p * x.val : ℕ) : ZMod (p ^ n)).val / p : ℕ)) : ZMod (p ^ (n - 1))) = x := fun x => by
        rw [ZMod.val_natCast_of_lt
            (hpn.symm ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hp.out.pos),
          Nat.mul_div_cancel_left _ hp.out.pos, ZMod.natCast_zmod_val]
      exact Prod.ext (hrec q.1) (hrec q.2) }
/-- Exact cardinality `p ^ (2 * n) - p ^ (2 * (n - 1))` of `CartanGroup p n t d`. -/
theorem card_cartanGroup {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    {t d : ℤ} (hns : IsNonsplitQuad p t d) :
    Fintype.card (CartanGroup p n t d) = p ^ (2 * n) - p ^ (2 * (n - 1)) := by
  classical
  let Q := QuadraticAlgebra (ZMod (p ^ n)) (-(d : ZMod (p ^ n))) (t : ZMod (p ^ n))
  have hcardQ : Fintype.card Q = Fintype.card (ZMod (p ^ n)) ^ 2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-(d : ZMod (p ^ n))) (t : ZMod (p ^ n))),
      Fintype.card_prod, sq]
  have hcard_u : Fintype.card (CartanGroup p n t d) =
      (Finset.univ.filter (fun a : Q => IsUnit a)).card :=
    (Finset.card_univ).symm.trans (Finset.card_bij (fun (u : CartanGroup p n t d) _ => (u : Q))
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
      (fun _ _ _ _ h => Units.ext h)
      (fun _ ha => let ⟨u, hu⟩ := (Finset.mem_filter.mp ha).2; ⟨u, Finset.mem_univ _, hu⟩))
  have hnonu : (Finset.univ.filter (fun a : Q => ¬ IsUnit a)).card = p ^ (2 * (n - 1)) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (nonUnitQuadEquiv hn hns),
      Fintype.card_prod, ZMod.card, ← pow_two, ← pow_mul, mul_comm]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Q)) (p := IsUnit)
  rw [Finset.card_univ, hcardQ, ZMod.card, ← pow_mul, mul_comm n 2, hnonu] at hsum
  exact hcard_u.trans (Nat.eq_sub_of_add_eq hsum)
/-- Simple transitivity of `CartanGroup p n t d` on primitive elements of `PuncturedTorsion`. -/
theorem cartanGroup_simplyTransitive_primitive {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    {t d : ℤ} (hns : IsNonsplitQuad p t d)
    {a b : PuncturedTorsion (p ^ n)} (ha : a.IsPrimitive) (hb : b.IsPrimitive) :
    ∃! g : CartanGroup p n t d, a.actMat (cartanToGL g) = b := by
  have toU : ∀ c : PuncturedTorsion (p ^ n), c.IsPrimitive →
      ∃ u : CartanGroup p n t d, c.val = ![u.val.re, u.val.im] := fun c hc => by
    have hne : ![c.val 0, c.val 1] ≠ 0 := by
      rw [show ![c.val 0, c.val 1] = c.val from by ext i; fin_cases i <;> rfl]; exact c.ne_zero
    rcases (isUnit_quadraticAlgebra_iff_isPrimitive hn hns ⟨c.val 0, c.val 1⟩ hne).mpr (by
      convert hc using 1; apply PuncturedTorsion.ext; ext i; fin_cases i <;> rfl) with ⟨u, hu⟩
    exact ⟨u, by ext i; fin_cases i <;> simp [hu]⟩
  rcases toU a ha with ⟨ua, ha_vec⟩; rcases toU b hb with ⟨ub, hb_vec⟩
  refine ⟨ua⁻¹ * ub, PuncturedTorsion.ext ?_, fun g hg => ?_⟩
  · rw [PuncturedTorsion.val_actMat, ha_vec, hb_vec]
    change ![ua.val.re, ua.val.im] ᵥ* quadToMatrix (ua⁻¹ * ub).val = _
    rw [vecMul_quadToMatrix, show ua.val * (ua⁻¹ * ub).val = ub.val by
      rw [← Units.val_mul, mul_inv_cancel_left]]
  · have hval := congrArg PuncturedTorsion.val hg
    rw [PuncturedTorsion.val_actMat, ha_vec, hb_vec] at hval
    change ![ua.val.re, ua.val.im] ᵥ* quadToMatrix g.val = ![ub.val.re, ub.val.im] at hval
    rw [vecMul_quadToMatrix] at hval
    rw [← (Units.ext (QuadraticAlgebra.ext (congrFun hval 0) (congrFun hval 1)) : ua * g = ub),
      inv_mul_cancel_left]
/-- Surjectivity of `cartanCastHom` between nonsplit Cartan levels `1 ≤ m ≤ n`. -/
theorem cartanCastHom_surjective {p m n : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m) (hmn : m ≤ n)
    {t d : ℤ} (hns : IsNonsplitQuad p t d) :
    Function.Surjective (cartanCastHom (p := p) hmn t d) := fun x => by
  let y : QuadraticAlgebra (ZMod (p ^ n)) (-(d : ZMod (p ^ n))) (t : ZMod (p ^ n)) :=
    ⟨(x.val.re.val : ZMod (p ^ n)), (x.val.im.val : ZMod (p ^ n))⟩
  have hy_map : quadMapHom (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)))
      (by rw [map_neg, map_intCast]) (map_intCast _ t) y = x.val :=
    QuadraticAlgebra.ext
      (by rw [quadMapHom_re]; exact by rw [map_natCast, ZMod.natCast_zmod_val])
      (by rw [quadMapHom_im]; exact by rw [map_natCast, ZMod.natCast_zmod_val])
  rcases isUnit_quadraticAlgebra_of_castHom hm hmn hns (hy_map.symm ▸ x.isUnit) with ⟨u, hu⟩
  exact ⟨u, Units.ext (by change quadMapHom _ _ _ u.val = x.val; rw [hu, hy_map])⟩
/-- The `B₂`-character sum `∑_{x ∈ CartanGroup p n t d} ψ(x) B₂({x₀ / p^n})`. -/
noncomputable def cartanCharSum {p n : ℕ} [Fact p.Prime] {t d : ℤ}
    (ψ : CartanGroup p n t d →* ℂˣ) : ℂ :=
  ∑ x : CartanGroup p n t d,
    (ψ x : ℂ) * (Rat.periodicBernoulli 2 ((x.val.re.val : ℚ) / (p ^ n : ℕ)) : ℂ)
/-- The Cartan Gauss sum `G₁(ψ) = ∑_{x ∈ CartanGroup p m t d} ψ(x) exp(2πi x₀ / p^m)`. -/
noncomputable def cartanGaussSum {p m : ℕ} [Fact p.Prime] {t d : ℤ}
    (ψ : CartanGroup p m t d →* ℂˣ) : ℂ :=
  ∑ x : CartanGroup p m t d, (ψ x : ℂ) * ZMod.stdAddChar x.val.re
/-- Scalar restriction `cartanScalarChar ψ : DirichletCharacter ℂ (p ^ m)`. -/
noncomputable def cartanScalarChar {p m : ℕ} {t d : ℤ}
    (ψ : CartanGroup p m t d →* ℂˣ) : DirichletCharacter ℂ (p ^ m) :=
  MulChar.ofUnitHom (ψ.comp (Units.map
    (algebraMap (ZMod (p ^ m))
      (QuadraticAlgebra (ZMod (p ^ m)) (-(d : ZMod (p ^ m))) (t : ZMod (p ^ m)))).toMonoidHom))
/-- Primitivity of a Cartan character `ψ` at level `p ^ m` (`m ≥ 1`). -/
def IsPrimitiveCartanChar {p m : ℕ} {t d : ℤ} (ψ : CartanGroup p m t d →* ℂˣ) : Prop :=
  ψ ≠ 1 ∧ ∀ (_ : 2 ≤ m), ¬ (cartanCastHom (Nat.sub_le m 1) t d).ker ≤ ψ.ker
/-- Cross-level Raabe invariance of `cartanCharSum` via `bernoulliTwoDistrib_levelFiber`. -/
theorem cartanCharSum_comp_cartanCastHom {p m n : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m) (hmn : m ≤ n)
    {t d : ℤ} (hns : IsNonsplitQuad p t d) (ψ₀ : CartanGroup p m t d →* ℂˣ) :
    cartanCharSum (ψ₀.comp (cartanCastHom hmn t d)) = cartanCharSum ψ₀ := by
  classical
  have : Nontrivial (ZMod (p ^ m)) :=
    ZMod.nontrivial_iff.mpr (ne_of_gt (lt_of_lt_of_le hp.out.one_lt (Nat.le_self_pow (by omega) p)))
  have : Nontrivial (ZMod (p ^ n)) :=
    ZMod.nontrivial_iff.mpr (ne_of_gt (lt_of_lt_of_le hp.out.one_lt (Nat.le_self_pow (by omega) p)))
  unfold cartanCharSum
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := cartanCastHom hmn t d)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl (fun y hy => by rw [MonoidHom.comp_apply, (Finset.mem_filter.mp hy).2]),
    ← Finset.mul_sum, ← Rat.cast_sum]; congr 2
  have hunit_ne : ∀ {k : ℕ} [Nontrivial (ZMod (p ^ k))] (z : CartanGroup p k t d),
      ![z.val.re, z.val.im] ≠ 0 := fun z h0 => by
    have hu := z.val_inv; rw [(QuadraticAlgebra.ext (congrFun h0 0) (congrFun h0 1) : z.val = 0),
      zero_mul] at hu; exact one_ne_zero (congrArg QuadraticAlgebra.re hu.symm)
  let ax : PuncturedTorsion (p ^ m) := ⟨![x.val.re, x.val.im], hunit_ne x⟩
  have hfib_eq : ∑ y ∈ Finset.univ.filter (fun y => cartanCastHom hmn t d y = x),
      Rat.periodicBernoulli 2 ((y.val.re.val : ℚ) / (p ^ n : ℕ)) =
      ∑ b ∈ levelFiber (pow_dvd_pow p hmn) ax, bernoulliTwoDistrib (p ^ n) b :=
    Finset.sum_bij (fun y _ => ⟨![y.val.re, y.val.im], hunit_ne y⟩)
      (fun y hy => by
        rw [mem_levelFiber]; have hm' := congrArg Units.val (Finset.mem_filter.mp hy).2
        ext i; fin_cases i
        · simpa [levelProj_apply, ax, cartanCastHom, quadMapHom_re] using
            congrArg QuadraticAlgebra.re hm'
        · simpa [levelProj_apply, ax, cartanCastHom, quadMapHom_im] using
            congrArg QuadraticAlgebra.im hm')
      (fun _ _ _ _ h => Units.ext (QuadraticAlgebra.ext
        (congrFun (congrArg PuncturedTorsion.val h) 0)
        (congrFun (congrArg PuncturedTorsion.val h) 1)))
      (fun b hb => by
        rw [mem_levelFiber] at hb
        have hmap : quadMapHom (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)))
            (by rw [map_neg, map_intCast]) (map_intCast _ t) ⟨b.val 0, b.val 1⟩ = x.val :=
          QuadraticAlgebra.ext
            (by rw [quadMapHom_re]; simpa [levelProj_apply, ax] using congrFun hb 0)
            (by rw [quadMapHom_im]; simpa [levelProj_apply, ax] using congrFun hb 1)
        rcases isUnit_quadraticAlgebra_of_castHom hm hmn hns (hmap.symm ▸ x.isUnit) with ⟨u, hu⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Units.ext (by change quadMapHom _ _ _ u.val = x.val; rw [hu, hmap])⟩,
          PuncturedTorsion.ext (by ext i; fin_cases i <;> simp [hu])⟩)
      (fun _ _ => by rw [bernoulliTwoDistrib_apply]; rfl)
  rw [hfib_eq, bernoulliTwoDistrib_levelFiber, bernoulliTwoDistrib_apply]; rfl
private theorem exists_primitive_cartanChar {p : ℕ} [hp : Fact p.Prime] {t d : ℤ}
    (hns : IsNonsplitQuad p t d) :
    ∀ n : ℕ, 1 ≤ n → ∀ {ψ : CartanGroup p n t d →* ℂˣ}, ψ ≠ 1 → ψ (-1) = 1 →
      ∃ (m : ℕ) (_ : 1 ≤ m) (hmn : m ≤ n) (ψ₀ : CartanGroup p m t d →* ℂˣ),
        IsPrimitiveCartanChar ψ₀ ∧ ψ₀ (-1) = 1 ∧ ψ = ψ₀.comp (cartanCastHom hmn t d) := by
  have hcast_id : ∀ {k : ℕ}, cartanCastHom (p := p) (le_refl k) t d = MonoidHom.id _ := fun {k} =>
    MonoidHom.ext fun _ => Units.ext (QuadraticAlgebra.ext
      (by change (quadMapHom _ _ _ _).re = _; rw [quadMapHom_re]; simp)
      (by change (quadMapHom _ _ _ _).im = _; rw [quadMapHom_im]; simp))
  intro n; induction n with
  | zero => intro hn; omega
  | succ k ih =>
    intro hn ψ hψ1 hψev
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨1, le_rfl, le_rfl, ψ, ⟨hψ1, fun h2 => by omega⟩, hψev, by rw [hcast_id]; rfl⟩
    · have hk1 : 1 ≤ k := by omega
      by_cases hker : (cartanCastHom (Nat.sub_le (k + 1) 1) t d).ker ≤ ψ.ker
      · let f := cartanCastHom (p := p) (Nat.sub_le (k + 1) 1) t d
        let e := QuotientGroup.quotientKerEquivOfSurjective f (cartanCastHom_surjective hk1 _ hns)
        let ψ' := (QuotientGroup.lift f.ker ψ hker).comp e.symm.toMonoidHom
        have hcomp : ψ'.comp f = ψ := MonoidHom.ext fun x => by
          have hx : e (QuotientGroup.mk x) = f x := rfl
          change QuotientGroup.lift f.ker ψ hker (e.symm (f x)) = ψ x
          rw [← hx, e.symm_apply_apply]; rfl
        have hψ'1 : ψ' ≠ 1 := fun h1 => hψ1 (by rw [← hcomp, h1]; exact MonoidHom.ext fun _ => rfl)
        have hψ'ev : ψ' (-1) = 1 := by
          have hfneg : f (-1) = -1 := Units.ext (by
            change quadMapHom _ _ _ (-1) = -1; rw [map_neg, map_one])
          simpa [hfneg, hψev] using congrArg (fun g => g (-1)) hcomp
        rcases ih hk1 hψ'1 hψ'ev with ⟨m, hm, hmk, ψ₀, hprim, hψ0ev, hfac⟩
        refine ⟨m, hm, le_trans hmk (Nat.sub_le (k + 1) 1), ψ₀, hprim, hψ0ev, ?_⟩
        rw [← hcomp, hfac]; refine MonoidHom.ext fun x => ?_
        simp only [MonoidHom.comp_apply]; congr 1; apply Units.ext; apply QuadraticAlgebra.ext
        · change (quadMapHom _ _ _ (quadMapHom _ _ _ x.val)).re = (quadMapHom _ _ _ x.val).re
          rw [quadMapHom_re, quadMapHom_re, quadMapHom_re]
          exact RingHom.congr_fun
            (ZMod.castHom_comp (pow_dvd_pow p hmk) (pow_dvd_pow p (Nat.sub_le (k + 1) 1))) x.val.re
        · change (quadMapHom _ _ _ (quadMapHom _ _ _ x.val)).im = (quadMapHom _ _ _ x.val).im
          rw [quadMapHom_im, quadMapHom_im, quadMapHom_im]
          exact RingHom.congr_fun
            (ZMod.castHom_comp (pow_dvd_pow p hmk) (pow_dvd_pow p (Nat.sub_le (k + 1) 1))) x.val.im
      · exact ⟨k + 1, hn, le_rfl, ψ, ⟨hψ1, fun _ => hker⟩, hψev, by rw [hcast_id]; rfl⟩
private theorem mul_p_eq_zero_iff {p m : ℕ} [hp : Fact p.Prime] [NeZero (p ^ m)]
    (hm : 1 ≤ m) (w : ZMod (p ^ m)) :
    (p : ZMod (p ^ m)) * w = 0 ↔
      ZMod.castHom (pow_dvd_pow p (Nat.sub_le m 1)) (ZMod (p ^ (m - 1))) w = 0 := by
  have hpm : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [castHom_zmod_eq_val_cast, ZMod.natCast_eq_zero_iff,
    show (p : ZMod (p ^ m)) * w = ((p * w.val : ℕ) : ZMod (p ^ m)) by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val], ZMod.natCast_eq_zero_iff]
  generalize w.val = k; rw [hpm, Nat.mul_dvd_mul_iff_left hp.out.pos]
private def mulPAddHom {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m) :
    ZMod (p ^ (m - 1)) →+ ZMod (p ^ m) where
  toFun q := ((p * q.val : ℕ) : ZMod (p ^ m))
  map_zero' := by simp
  map_add' a b := by
    have hpm : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
    rw [ZMod.val_add, ← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff, hpm,
      Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
private theorem cartanGaussSum_twist_eq {p m : ℕ} [hp : Fact p.Prime] [NeZero (p ^ m)]
    (hm : 1 ≤ m) {t d : ℤ} {ψ₀ : CartanGroup p m t d →* ℂˣ}
    (hprim : IsPrimitiveCartanChar ψ₀) (k : ℤ) :
    ∑ x : CartanGroup p m t d, (ψ₀ x : ℂ) * ZMod.stdAddChar ((k : ZMod (p ^ m)) * x.val.re) =
      (cartanScalarChar ψ₀)⁻¹ (k : ZMod (p ^ m)) * cartanGaussSum ψ₀ := by
  by_cases hu : IsUnit (k : ZMod (p ^ m))
  · rcases hu with ⟨uk, huk⟩
    let sk : CartanGroup p m t d := Units.map
      (algebraMap (ZMod (p ^ m))
        (QuadraticAlgebra (ZMod (p ^ m)) (-(d : ZMod (p ^ m))) (t : ZMod (p ^ m)))).toMonoidHom uk
    rw [cartanGaussSum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft sk) _ _ fun x => ?_
    dsimp only [Equiv.coe_mulLeft]
    rw [show (k : ZMod (p ^ m)) * x.val.re = (sk * x).val.re by
        rw [← huk, Units.val_mul, QuadraticAlgebra.re_mul]
        simp [sk, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im],
      show (cartanScalarChar ψ₀)⁻¹ (k : ZMod (p ^ m)) = ((ψ₀ sk)⁻¹ : ℂˣ) by
        rw [← huk, MulChar.inv_apply_eq_inv', cartanScalarChar, MulChar.ofUnitHom_coe]; simp [sk]]
    simp only [map_mul, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp [Units.ne_zero (ψ₀ sk)]
  · rw [(cartanScalarChar ψ₀)⁻¹.map_nonunit hu, zero_mul]
    by_cases hm1 : m = 1
    · subst hm1
      have hdiv : p ∣ (k : ZMod (p ^ 1)).val := (ZMod.natCast_eq_zero_iff _ _).mp
        (castHom_zmod_eq_val_cast (dvd_pow_self p (by decide : 1 ≠ 0)) _ ▸
          by_contra fun hne => hu ((isUnit_zmod_primePow_iff le_rfl _).mpr hne))
      have hk0 : (k : ZMod (p ^ 1)) = 0 := ZMod.val_injective (p ^ 1) (by
        rw [Nat.eq_zero_of_dvd_of_lt hdiv (by simpa [pow_one] using ZMod.val_lt (k : ZMod (p ^ 1))),
          ZMod.val_zero])
      simp [hk0, sum_char_eq_zero_of_ne_one hprim.1]
    · have hex : ∃ u ∈ (cartanCastHom (Nat.sub_le m 1) t d).ker, ψ₀ u ≠ 1 := by
        by_contra h; push Not at h; exact hprim.2 (by omega) fun u hu => h u hu
      rcases hex with ⟨u, huker, hu_ne⟩
      rcases (dvd_zmod_primePow_iff hm _).mpr (by_contra fun hne =>
        hu ((isUnit_zmod_primePow_iff hm _).mpr hne)) with ⟨k', hk'⟩
      have hshift : (ψ₀ u : ℂ) * ∑ x : CartanGroup p m t d,
          (ψ₀ x : ℂ) * ZMod.stdAddChar ((k : ZMod (p ^ m)) * x.val.re) =
          ∑ x : CartanGroup p m t d,
            (ψ₀ x : ℂ) * ZMod.stdAddChar ((k : ZMod (p ^ m)) * x.val.re) := by
        rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x => ?_
        have hpm : (p : ZMod (p ^ m)) * ((u * x).val.re - x.val.re) = 0 :=
          (mul_p_eq_zero_iff hm _).mpr (by
            rw [map_sub, sub_eq_zero]
            have hux : cartanCastHom (Nat.sub_le m 1) t d (u * x) =
                cartanCastHom (Nat.sub_le m 1) t d x := by rw [map_mul, huker, one_mul]
            have hre := congrArg (fun g => g.val.re) hux
            change (quadMapHom _ _ _ (u * x).val).re = (quadMapHom _ _ _ x.val).re at hre
            rwa [quadMapHom_re, quadMapHom_re] at hre)
        dsimp only [Equiv.coe_mulLeft]
        rw [show (k : ZMod (p ^ m)) * (u * x).val.re = (k : ZMod (p ^ m)) * x.val.re from
          sub_eq_zero.mp (by rw [← mul_sub, hk', mul_comm (p : ZMod (p ^ m)) k', mul_assoc, hpm,
            mul_zero]), map_mul ψ₀, Units.val_mul, mul_assoc]
      exact (mul_eq_zero.mp (by linear_combination hshift :
        ((ψ₀ u : ℂ) - 1) * _ = 0)).resolve_left fun h0 => hu_ne (Units.ext (sub_eq_zero.mp h0))
/-- Fourier–L-value identity: `cartanCharSum ψ₀ = (cartanGaussSum ψ₀ / π²) * L(2, χ₀⁻¹)`. -/
theorem cartanCharSum_eq_gaussSum_mul_LSeries {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {t d : ℤ} {ψ₀ : CartanGroup p m t d →* ℂˣ}
    (hprim : IsPrimitiveCartanChar ψ₀) (heven : ψ₀ (-1) = 1) :
    cartanCharSum ψ₀ =
      (cartanGaussSum ψ₀ / (π : ℂ) ^ 2) * LSeries (fun k : ℕ => (cartanScalarChar ψ₀)⁻¹ k) 2 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : (2 : ℂ) * (π : ℂ) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hpi)
  have hterm : ∀ x : CartanGroup p m t d,
      HasSum (fun k : ℤ => (2 * (π : ℂ) ^ 2)⁻¹ * (k : ℂ) ^ (-2 : ℤ) *
          ((ψ₀ x : ℂ) * ZMod.stdAddChar ((k : ZMod (p ^ m)) * x.val.re)))
        ((ψ₀ x : ℂ) * (Rat.periodicBernoulli 2 ((x.val.re.val : ℚ) / (p ^ m : ℕ)) : ℂ)) := by
    intro x; let a : ZMod (p ^ m) := x.val.re
    have ht : ((a.val : ℝ) / (p ^ m : ℕ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, le_of_lt ((div_lt_one (Nat.cast_pos.mpr (pow_pos hp.out.pos m))).mpr
        (by exact_mod_cast ZMod.val_lt a))⟩
    have hf := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2) le_rfl ht
    have hq : Rat.periodicBernoulli 2 ((a.val : ℚ) / (p ^ m : ℕ)) =
        ((a.val : ℚ) / (p ^ m : ℕ)) ^ 2 - ((a.val : ℚ) / (p ^ m : ℕ)) + 1 / 6 := by
      rw [rat_periodicBernoulli_two_zmod, Polynomial.bernoulli_def]
      norm_num [Finset.sum_range_succ, bernoulli]; ring
    rw [show -(2 * (π : ℂ) * Complex.I) ^ 2 / ((2 : ℕ).factorial : ℂ) = 2 * (π : ℂ) ^ 2 by
        rw [show (2 : ℕ).factorial = 2 from rfl]; ring_nf; rw [Complex.I_sq]; ring,
      show (bernoulliFun 2 ((a.val : ℝ) / (p ^ m : ℕ)) : ℂ) =
          (Rat.periodicBernoulli 2 ((a.val : ℚ) / (p ^ m : ℕ)) : ℂ) by
        rw [bernoulliFun_two, hq]; push_cast; ring] at hf
    have hf' := hf.mul_left ((ψ₀ x : ℂ) * (2 * (π : ℂ) ^ 2)⁻¹)
    rw [show (ψ₀ x : ℂ) * (2 * (π : ℂ) ^ 2)⁻¹ *
        (2 * (π : ℂ) ^ 2 * (Rat.periodicBernoulli 2 ((a.val : ℚ) / (p ^ m : ℕ)) : ℂ)) =
        (ψ₀ x : ℂ) * (Rat.periodicBernoulli 2 ((a.val : ℚ) / (p ^ m : ℕ)) : ℂ) by
      field_simp [h2pi]] at hf'
    refine hf'.congr_fun fun k => ?_
    rw [show fourier k ((((a.val : ℝ) / (p ^ m : ℕ)) : ℝ) : AddCircle (1 : ℝ)) =
        ZMod.stdAddChar ((k : ZMod (p ^ m)) * a) by
      rw [fourier_coe_apply, show (k : ZMod (p ^ m)) * a = ((k * (a.val : ℤ) : ℤ) : ZMod (p ^ m)) by
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val], ZMod.stdAddChar_coe]
      congr 1; push_cast; ring,
      show (1 : ℂ) / (k : ℂ) ^ 2 = (k : ℂ) ^ (-2 : ℤ) by rw [one_div, zpow_neg, zpow_ofNat]]; ring
  have htsum : ∑' k : ℤ, ((2 * (π : ℂ) ^ 2)⁻¹ * cartanGaussSum ψ₀) *
      ((cartanScalarChar ψ₀)⁻¹ (k : ZMod (p ^ m)) * (k : ℂ) ^ (-2 : ℤ)) = cartanCharSum ψ₀ :=
    ((hasSum_sum fun x (_ : x ∈ Finset.univ) => hterm x).congr_fun fun k => by
      rw [← Finset.mul_sum, cartanGaussSum_twist_eq hm hprim k]; ring).tsum_eq
  have hev_sc : (cartanScalarChar ψ₀)⁻¹.Even := by
    rw [DirichletCharacter.even_inv_iff]; change cartanScalarChar ψ₀ (-1 : (ZMod (p ^ m))ˣ) = 1
    rw [cartanScalarChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      show Units.map (algebraMap (ZMod (p ^ m))
          (QuadraticAlgebra (ZMod (p ^ m)) (-(d : ZMod (p ^ m))) (t : ZMod (p ^ m)))).toMonoidHom
          (-1 : (ZMod (p ^ m))ˣ) = (-1 : CartanGroup p m t d) from
        Units.ext (by simp),
      heven, Units.val_one]
  rw [tsum_mul_left, tsum_int_dirichlet_zpow_neg_two _ hev_sc] at htsum
  rw [← htsum]; field_simp [hpi]
private theorem sum_stdAddChar_addHom {N : ℕ} [NeZero N] {A : Type*} [AddCommGroup A] [Fintype A]
    (φ : A →+ ZMod N) :
    ∑ y : A, ZMod.stdAddChar (φ y) = if (∀ y : A, φ y = 0) then (Fintype.card A : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · push Not at h; rcases h with ⟨y₀, hy₀⟩
    have hshift : ZMod.stdAddChar (φ y₀) * ∑ y : A, ZMod.stdAddChar (φ y) =
        ∑ y : A, ZMod.stdAddChar (φ y) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.addLeft y₀) _ _ fun _ => by simp [map_add,
        AddChar.map_add_eq_mul]
    exact (mul_eq_zero.mp (by linear_combination hshift)).resolve_left (sub_ne_zero.mpr fun h1 =>
      hy₀ (ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)))
private theorem cartanGaussSum_mul_conj {p m : ℕ} [hp : Fact p.Prime] [NeZero (p ^ m)]
    {t d : ℤ} (ψ₀ : CartanGroup p m t d →* ℂˣ) :
    cartanGaussSum ψ₀ * starRingEnd ℂ (cartanGaussSum ψ₀) =
      ∑ z : CartanGroup p m t d, (ψ₀ z : ℂ) *
        ∑ y : CartanGroup p m t d, ZMod.stdAddChar (((z.val - 1) * y.val).re) := by
  have hstar_psi : ∀ x : CartanGroup p m t d, starRingEnd ℂ (ψ₀ x : ℂ) = (ψ₀ x⁻¹ : ℂ) := fun x => by
    have hnorm1 : ‖(ψ₀ x : ℂ)‖ = 1 :=
      (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.ne_of_gt Fintype.card_pos)).mp (by
        rw [one_pow, ← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one,
          Units.val_one, norm_one])
    have hmc := Complex.mul_conj (ψ₀ x : ℂ)
    rw [Complex.normSq_eq_norm_sq, hnorm1, one_pow, Complex.ofReal_one] at hmc
    rw [map_inv, Units.val_inv_eq_inv_val]; exact eq_inv_of_mul_eq_one_right hmc
  have hstar_e : ∀ a : ZMod (p ^ m), starRingEnd ℂ (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) :=
    fun a => by
      conv_lhs => rw [show a = ((a.val : ℤ) : ZMod (p ^ m)) by simp, ZMod.stdAddChar_coe]
      conv_rhs => rw [show -a = ((-(a.val : ℤ) : ℤ) : ZMod (p ^ m)) by simp, ZMod.stdAddChar_coe]
      rw [← Complex.exp_conj]; congr 1
      simp only [Int.cast_neg, Int.cast_natCast, map_div₀, map_mul, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal, map_natCast, mul_neg, neg_mul]
  rw [cartanGaussSum, map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  have hstep : ∀ y : CartanGroup p m t d, ∑ x : CartanGroup p m t d,
      (ψ₀ x : ℂ) * ZMod.stdAddChar x.val.re *
        starRingEnd ℂ ((ψ₀ y : ℂ) * ZMod.stdAddChar y.val.re) =
      ∑ z : CartanGroup p m t d, (ψ₀ z : ℂ) * ZMod.stdAddChar (((z.val - 1) * y.val).re) :=
    fun y => Fintype.sum_equiv (Equiv.mulRight y⁻¹) _ _ fun x => by
      dsimp only [Equiv.coe_mulRight]
      rw [map_mul, hstar_psi y, hstar_e y.val.re, map_mul, Units.val_mul,
        show ((x * y⁻¹).val - 1) * y.val = x.val - y.val by
          rw [sub_mul, one_mul, ← Units.val_mul, inv_mul_cancel_right],
        QuadraticAlgebra.re_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
  rw [Finset.sum_congr rfl fun y _ => hstep y, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
private theorem quad_mul_re_eq_zero_iff {R : Type*} [CommRing R] {a b : R} (ha : IsUnit a)
    (w : QuadraticAlgebra R a b) : (∀ y : QuadraticAlgebra R a b, (w * y).re = 0) ↔ w = 0 :=
  ⟨fun h => QuadraticAlgebra.ext (by simpa [QuadraticAlgebra.re_mul] using h ⟨1, 0⟩) (by
    have h01 : a * w.im = 0 := by simpa [QuadraticAlgebra.re_mul] using h ⟨0, 1⟩
    rcases ha with ⟨u, rfl⟩
    simpa [← mul_assoc] using congrArg (u⁻¹.val * ·) h01),
   fun h y => by rw [h, zero_mul, QuadraticAlgebra.re_zero]⟩
private theorem sum_nonUnit_quadraticAlgebra_zero {p m : ℕ} [hp : Fact p.Prime] [NeZero (p ^ m)]
    (hm : 1 ≤ m) {t d : ℤ} (hns : IsNonsplitQuad p t d) {ψ₀ : CartanGroup p m t d →* ℂˣ}
    (hprim : IsPrimitiveCartanChar ψ₀) (hd_unit : IsUnit (d : ZMod (p ^ m)))
    [DecidablePred (IsUnit :
      QuadraticAlgebra (ZMod (p ^ m)) (-(d : ZMod (p ^ m))) (t : ZMod (p ^ m)) → Prop)] :
    ∑ z : CartanGroup p m t d, (ψ₀ z : ℂ) *
      ∑ y ∈ Finset.univ.filter (fun a :
        QuadraticAlgebra (ZMod (p ^ m)) (-(d : ZMod (p ^ m))) (t : ZMod (p ^ m)) => ¬ IsUnit a),
        ZMod.stdAddChar (((z.val - 1) * y).re) = 0 := by
  classical
  let Q := QuadraticAlgebra (ZMod (p ^ m)) (-(d : ZMod (p ^ m))) (t : ZMod (p ^ m))
  let A := ZMod (p ^ (m - 1)) × ZMod (p ^ (m - 1))
  have hmain : ∑ z : CartanGroup p m t d, (ψ₀ z : ℂ) *
      ∑ y ∈ Finset.univ.filter (fun a : Q => ¬ IsUnit a), ZMod.stdAddChar (((z.val - 1) * y).re) =
      ∑ z : CartanGroup p m t d, (ψ₀ z : ℂ) *
        ∑ q : A, ZMod.stdAddChar (((z.val - 1) * ⟨mulPAddHom hm q.1, mulPAddHom hm q.2⟩).re) :=
    Finset.sum_congr rfl fun z _ => congrArg ((ψ₀ z : ℂ) * ·) <| by
      rw [Finset.sum_subtype (Finset.univ.filter fun a : Q => ¬ IsUnit a)
        (p := fun a : Q => ¬ IsUnit a) (fun _ => by simp)
        (fun y => ZMod.stdAddChar (((z.val - 1) * y).re))]
      exact (Fintype.sum_equiv (nonUnitQuadEquiv hm hns).symm _ _ fun _ => rfl).symm
  rw [hmain]
  by_cases hm1 : m = 1
  · subst hm1
    have : Subsingleton A := inferInstanceAs (Subsingleton (ZMod 1 × ZMod 1))
    simp_rw [show ∀ z : CartanGroup p 1 t d, ∑ q : A, ZMod.stdAddChar
        (((z.val - 1) * ⟨mulPAddHom hm q.1, mulPAddHom hm q.2⟩).re) = 1 from fun z => by
      rw [Fintype.sum_subsingleton _ 0, Prod.fst_zero, Prod.snd_zero, map_zero]; simp, mul_one]
    exact sum_char_eq_zero_of_ne_one hprim.1
  · have hm2 : 2 ≤ m := by omega
    have : Fact (1 < p ^ (m - 1)) :=
      ⟨lt_of_lt_of_le hp.out.one_lt (Nat.le_self_pow (by omega) p)⟩
    have heval : ∀ z : CartanGroup p m t d,
        ∑ q : A, ZMod.stdAddChar (((z.val - 1) * ⟨mulPAddHom hm q.1, mulPAddHom hm q.2⟩).re) =
        if z ∈ (cartanCastHom (Nat.sub_le m 1) t d).ker then (p : ℂ) ^ (2 * (m - 1)) else 0 := by
      intro z
      let φ : A →+ ZMod (p ^ m) :=
        ⟨⟨fun q => ((z.val - 1) * ⟨mulPAddHom hm q.1, mulPAddHom hm q.2⟩).re, by simp⟩,
         fun a b => by
          change ((z.val - 1) * ⟨mulPAddHom hm (a.1 + b.1), mulPAddHom hm (a.2 + b.2)⟩).re = _
          simp only [map_add, QuadraticAlgebra.re_mul]; ring⟩
      change ∑ q : A, ZMod.stdAddChar (φ q) = _; rw [sum_stdAddChar_addHom φ]
      have hker_iff : (∀ q : A, φ q = 0) ↔ z ∈ (cartanCastHom (Nat.sub_le m 1) t d).ker := by
        let w : Q := ⟨(p : ZMod (p ^ m)) * (z.val - 1).re, (p : ZMod (p ^ m)) * (z.val - 1).im⟩
        have hq_eq : ∀ q : A, φ q =
          (w * ⟨(q.1.val : ZMod (p ^ m)), (q.2.val : ZMod (p ^ m))⟩).re := fun q => by
            change ((z.val - 1) * ⟨((p * q.1.val : ℕ) : ZMod (p ^ m)),
              ((p * q.2.val : ℕ) : ZMod (p ^ m))⟩).re = _
            rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_mul]
            simp only [w, Nat.cast_mul]; ring
        have hw0 : (∀ q : A, φ q = 0) ↔ w = 0 :=
          ⟨fun h => (quad_mul_re_eq_zero_iff hd_unit.neg w).mp fun y => by
            have h10 := h (1, 0); have h01 := h (0, 1)
            rw [hq_eq, ZMod.val_one, ZMod.val_zero, QuadraticAlgebra.re_mul] at h10 h01
            rw [QuadraticAlgebra.re_mul]; simp only [Nat.cast_one, Nat.cast_zero] at h10 h01
            linear_combination y.re * h10 + y.im * h01,
           fun h q => by rw [hq_eq, h, zero_mul, QuadraticAlgebra.re_zero]⟩
        rw [hw0, MonoidHom.mem_ker, Units.ext_iff, QuadraticAlgebra.ext_iff,
          QuadraticAlgebra.ext_iff]
        change ((p : ZMod (p ^ m)) * (z.val - 1).re = 0 ∧ (p : ZMod (p ^ m)) * (z.val - 1).im = 0) ↔
          (quadMapHom _ _ _ z.val).re = (1 : QuadraticAlgebra _ _ _).re ∧
          (quadMapHom _ _ _ z.val).im = (1 : QuadraticAlgebra _ _ _).im
        rw [quadMapHom_re, quadMapHom_im, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
          mul_p_eq_zero_iff hm, mul_p_eq_zero_iff hm]
        simp [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_one,
          QuadraticAlgebra.im_one, map_sub, map_one, sub_eq_zero]
      rw [if_congr hker_iff rfl rfl, Fintype.card_prod, ZMod.card, ← pow_two, ← pow_mul, mul_comm]
      push_cast; rfl
    simp_rw [heval]; let K := (cartanCastHom (p := p) (Nat.sub_le m 1) t d).ker
    have hsum_ker : ∑ z : CartanGroup p m t d,
        (ψ₀ z : ℂ) * (if z ∈ K then (p : ℂ) ^ (2 * (m - 1)) else 0) =
        (p : ℂ) ^ (2 * (m - 1)) * ∑ u : K, ((ψ₀.comp K.subtype) u : ℂ) := by
      rw [Finset.mul_sum]; simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
      rw [← Finset.sum_subtype (Finset.univ.filter fun z => z ∈ K) (fun _ => by simp)
        (fun z => (p : ℂ) ^ (2 * (m - 1)) * (ψ₀ z : ℂ)), Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hsum_ker, sum_char_eq_zero_of_ne_one (fun h1 => hprim.2 hm2 fun u hu =>
      MonoidHom.mem_ker.mpr (congrArg (fun f : K →* ℂˣ => f ⟨u, hu⟩) h1)), mul_zero]
/-- Exact Gauss sum norm for primitive `ψ₀`: `‖cartanGaussSum ψ₀‖ ^ 2 = p ^ (2 * m)`. -/
theorem norm_cartanGaussSum_sq {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {t d : ℤ} (hns : IsNonsplitQuad p t d) {ψ₀ : CartanGroup p m t d →* ℂˣ}
    (hprim : IsPrimitiveCartanChar ψ₀) :
    ‖cartanGaussSum ψ₀‖ ^ 2 = (p : ℝ) ^ (2 * m) := by
  classical
  have hd_unit : IsUnit (d : ZMod (p ^ m)) := (isUnit_zmod_primePow_iff hm _).mpr fun hd0 =>
    one_ne_zero (hns 0 1 (by simpa [map_intCast] using hd0)).2
  let Q := QuadraticAlgebra (ZMod (p ^ m)) (-(d : ZMod (p ^ m))) (t : ZMod (p ^ m))
  have hcardQ : Fintype.card Q = Fintype.card (ZMod (p ^ m)) ^ 2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-(d : ZMod (p ^ m))) (t : ZMod (p ^ m))),
      Fintype.card_prod, sq]
  have hinner_split : ∀ z : CartanGroup p m t d,
      ∑ y : CartanGroup p m t d, ZMod.stdAddChar (((z.val - 1) * y.val).re) =
        (∑ y : Q, ZMod.stdAddChar (((z.val - 1) * y).re)) -
        (∑ y ∈ Finset.univ.filter (fun a : Q => ¬ IsUnit a),
          ZMod.stdAddChar (((z.val - 1) * y).re)) := fun z => by
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset Q))
      (p := IsUnit) (f := fun y : Q => ZMod.stdAddChar (((z.val - 1) * y).re))
    have hu_eq : ∑ y ∈ Finset.univ.filter (fun y : Q => IsUnit y),
        ZMod.stdAddChar (((z.val - 1) * y).re) =
        ∑ y : CartanGroup p m t d, ZMod.stdAddChar (((z.val - 1) * y.val).re) :=
      (Finset.sum_bij (fun (y : CartanGroup p m t d) _ => (y : Q))
        (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isUnit⟩)
        (fun _ _ _ _ h => Units.ext h)
        (fun _ ha => let ⟨u, hu⟩ := (Finset.mem_filter.mp ha).2; ⟨u, Finset.mem_univ _, hu⟩)
        (fun _ _ => rfl)).symm
    linear_combination hpart - hu_eq
  have hall : ∀ z : CartanGroup p m t d, ∑ y : Q, ZMod.stdAddChar (((z.val - 1) * y).re) =
      if z = 1 then (p : ℂ) ^ (2 * m) else 0 := fun z => by
    let φ : Q →+ ZMod (p ^ m) := ⟨⟨fun y => ((z.val - 1) * y).re, by simp⟩,
      fun a b => by change ((z.val - 1) * (a + b)).re = _; rw [mul_add, QuadraticAlgebra.re_add]⟩
    change ∑ y : Q, ZMod.stdAddChar (φ y) = _; rw [sum_stdAddChar_addHom φ]
    have hiff : (∀ y : Q, φ y = 0) ↔ z = 1 :=
      (quad_mul_re_eq_zero_iff hd_unit.neg (z.val - 1)).trans
        ⟨fun h => Units.ext (sub_eq_zero.mp h), fun h => by rw [h, Units.val_one, sub_self]⟩
    rw [if_congr hiff rfl rfl, hcardQ, ZMod.card]; simp [← pow_mul, mul_comm]
  have htotal : cartanGaussSum ψ₀ * starRingEnd ℂ (cartanGaussSum ψ₀) = (p : ℂ) ^ (2 * m) := by
    rw [cartanGaussSum_mul_conj]; simp_rw [hinner_split, mul_sub]
    rw [Finset.sum_sub_distrib, sum_nonUnit_quadraticAlgebra_zero hm hns hprim hd_unit, sub_zero]
    simp_rw [hall]; rw [Finset.sum_eq_single 1 (fun _ _ hne => by simp [hne]) (by simp)]; simp
  exact Complex.ofReal_injective (by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, htotal]; push_cast; rfl)
/-- Nonvanishing of `cartanGaussSum ψ₀` for every primitive Cartan character `ψ₀`. -/
theorem cartanGaussSum_ne_zero {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {t d : ℤ} (hns : IsNonsplitQuad p t d) {ψ₀ : CartanGroup p m t d →* ℂˣ}
    (hprim : IsPrimitiveCartanChar ψ₀) : cartanGaussSum ψ₀ ≠ 0 := fun h0 => by
  have hsq := norm_cartanGaussSum_sq hm hns hprim; rw [h0, norm_zero, zero_pow (by decide)] at hsq
  exact (pow_pos (Nat.cast_pos.mpr hp.out.pos) (2 * m)).ne hsq
/-- **Unified Cartan Eigenvalue Nonvanishing**: `cartanCharSum ψ ≠ 0` for nontrivial even `ψ`. -/
theorem cartanCharSum_ne_zero {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    {t d : ℤ} (hns : IsNonsplitQuad p t d) {ψ : CartanGroup p n t d →* ℂˣ}
    (hψ1 : ψ ≠ 1) (hψev : ψ (-1) = 1) : cartanCharSum ψ ≠ 0 := by
  rcases exists_primitive_cartanChar hns n hn hψ1 hψev with ⟨m, hm, hmn, ψ₀, hprim, hψ0ev, rfl⟩
  rw [cartanCharSum_comp_cartanCastHom hm hmn hns ψ₀,
    cartanCharSum_eq_gaussSum_mul_LSeries hm hprim hψ0ev]
  exact mul_ne_zero (div_ne_zero (cartanGaussSum_ne_zero hm hns hprim)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (DirichletCharacter.LSeries_ne_zero_of_one_lt_re _ (by norm_num))
/-- The quotient `EvenCartanQuot p n t d := CartanGroup p n t d ⧸ {±1}`. -/
abbrev EvenCartanQuot (p n : ℕ) (t d : ℤ) :=
  CartanGroup p n t d ⧸ involutionSubgroup (-1 : CartanGroup p n t d) (by simp)
/-- Canonical projection `CartanGroup p n t d →* EvenCartanQuot p n t d`. -/
def evenCartanQuotMk (p n : ℕ) (t d : ℤ) : CartanGroup p n t d →* EvenCartanQuot p n t d :=
  QuotientGroup.mk' (involutionSubgroup (-1 : CartanGroup p n t d) (by simp))
/-- The rational `B₂`-function on `EvenCartanQuot p n t d`. -/
noncomputable def bernoulliTwoEvenCartan {p n : ℕ} [hp : Fact p.Prime] {t d : ℤ} :
    EvenCartanQuot p n t d → ℚ :=
  fun q => Quotient.liftOn' q
    (fun x : CartanGroup p n t d => Rat.periodicBernoulli 2 ((x.val.re.val : ℚ) / (p ^ n : ℕ)))
    (fun a b hab => by
      rcases (mem_involutionSubgroup _ _).mp (QuotientGroup.leftRel_apply.mp hab) with h1 | h2
      · rw [(inv_mul_eq_one.mp h1).symm]
      · have hba : b = -a := by simpa [← mul_assoc] using congrArg (a * ·) h2
        rw [hba, Units.val_neg, QuadraticAlgebra.re_neg, rat_periodicBernoulli_two_neg_zmod])
/-- The 2D rational Bernoulli–Cartan regulator matrix on `EvenCartanQuot p n t d`. -/
noncomputable def bernoulliRegulator2D (p n : ℕ) [Fact p.Prime] (t d : ℤ) :
    Matrix (EvenCartanQuot p n t d) (EvenCartanQuot p n t d) ℚ :=
  Group.groupMatrix (bernoulliTwoEvenCartan (p := p) (n := n) (t := t) (d := d))
@[simp, grind =]
theorem bernoulliRegulator2D_apply (p n : ℕ) [Fact p.Prime] (t d : ℤ)
    (u v : EvenCartanQuot p n t d) :
    bernoulliRegulator2D p n t d u v = bernoulliTwoEvenCartan (u * v⁻¹) := by rfl
/-- Complexification of `bernoulliRegulator2D` equals `Group.groupMatrix` on `ℂ`. -/
theorem bernoulliRegulator2D_map_ratCast (p n : ℕ) [Fact p.Prime] (t d : ℤ) :
    (bernoulliRegulator2D p n t d).map (Rat.castHom ℂ) =
      Group.groupMatrix (fun x : EvenCartanQuot p n t d => (bernoulliTwoEvenCartan x : ℂ)) :=
  Group.groupMatrix_map (Rat.castHom ℂ) bernoulliTwoEvenCartan
/-- Augmentation-hyperplane endomorphism of `(bernoulliRegulator2D p n t d).map (Rat.castHom ℂ)`. -/
noncomputable def bernoulliRegulator2DAugLin (p n : ℕ) [Fact p.Prime] (t d : ℤ) :
    Module.End ℂ (augmentationSubmodule (EvenCartanQuot p n t d)) :=
  (Matrix.mulVecLin ((bernoulliRegulator2D p n t d).map (Rat.castHom ℂ))).restrict
    (by rw [bernoulliRegulator2D_map_ratCast]; exact groupMatrix_mapsTo_augmentation _)
@[simp, grind =]
theorem bernoulliRegulator2DAugLin_apply (p n : ℕ) [Fact p.Prime] (t d : ℤ)
    (v : augmentationSubmodule (EvenCartanQuot p n t d)) :
    (bernoulliRegulator2DAugLin p n t d v : EvenCartanQuot p n t d → ℂ) =
      (bernoulliRegulator2D p n t d).map (Rat.castHom ℂ) *ᵥ (v : EvenCartanQuot p n t d → ℂ) := by
  rfl
/-- Identification of `bernoulliRegulator2DAugLin` with `groupMatrixAugLin`. -/
theorem bernoulliRegulator2DAugLin_eq_groupMatrixAugLin (p n : ℕ) [Fact p.Prime] (t d : ℤ) :
    bernoulliRegulator2DAugLin p n t d =
      groupMatrixAugLin (fun u : EvenCartanQuot p n t d => (bernoulliTwoEvenCartan u : ℂ)) := by
  ext v x
  rw [bernoulliRegulator2DAugLin_apply, groupMatrixAugLin_apply, bernoulliRegulator2D_map_ratCast]
private theorem neg_one_ne_one_cartan {p n : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) (hn : 1 ≤ n)
    (t d : ℤ) : (-1 : CartanGroup p n t d) ≠ 1 := fun h => by
  have hval : (-1 : ZMod (p ^ n)) = 1 := by
    simpa [QuadraticAlgebra.re_one] using congrArg (fun g => g.val.re) h
  have h2 : (2 : ZMod (p ^ n)) = 0 := by linear_combination -hval
  have hdvd : p ∣ 2 := dvd_trans (dvd_pow_self p (by omega : n ≠ 0))
    ((ZMod.natCast_eq_zero_iff 2 (p ^ n)).mp (by simpa using h2))
  have := Nat.le_of_dvd (by decide) hdvd; have := hp.out.two_le; omega
/-- Dimension `(p ^ (2 * n) - p ^ (2 * (n - 1))) / 2 - 1` of `I_G` for `EvenCartanQuot`. -/
theorem finrank_evenCartanQuot_augmentation {p n : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2)
    (hn : 1 ≤ n) {t d : ℤ} (hns : IsNonsplitQuad p t d) :
    Module.finrank ℂ (augmentationSubmodule (EvenCartanQuot p n t d)) =
      (p ^ (2 * n) - p ^ (2 * (n - 1))) / 2 - 1 := by
  have h2nat : Fintype.card (CartanGroup p n t d) = 2 * Fintype.card (EvenCartanQuot p n t d) := by
    exact_mod_cast (by
      simpa using sum_eq_two_mul_sum_quotient (s := (-1 : CartanGroup p n t d)) (by simp)
        (neg_one_ne_one_cartan hodd hn t d) (fun _ => (1 : ℂ)) (fun _ => rfl) (fun _ => (1 : ℂ))
        (fun _ => rfl) :
      (Fintype.card (CartanGroup p n t d) : ℂ) = 2 * (Fintype.card (EvenCartanQuot p n t d) : ℂ))
  rw [finrank_augmentationSubmodule, ← card_cartanGroup hn hns, h2nat,
    Nat.mul_div_cancel_left _ (by decide)]
/-- **2D Cartan Regulator Nonvanishing**: nonzero determinant of `bernoulliRegulator2D` on `I_G`. -/
theorem det_bernoulliRegulator2D_aug_ne_zero {p n : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2)
    (hn : 1 ≤ n) {t d : ℤ} (hns : IsNonsplitQuad p t d) :
    LinearMap.det (bernoulliRegulator2DAugLin p n t d) ≠ 0 := by
  rw [bernoulliRegulator2DAugLin_eq_groupMatrixAugLin]
  refine det_groupMatrixAugLin_ne_zero _ fun φ hφ1 => ?_
  let ψ : CartanGroup p n t d →* ℂˣ := φ.comp (evenCartanQuotMk p n t d)
  have hψ1 : ψ ≠ 1 := fun h1 => hφ1 (MonoidHom.ext fun u => by
    rcases QuotientGroup.mk_surjective u with ⟨g, rfl⟩; exact congrArg (fun f => f g) h1)
  have hψev : ψ (-1) = 1 := by
    change φ (evenCartanQuotMk p n t d (-1)) = 1
    rw [show evenCartanQuotMk p n t d (-1) = 1 from (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl),
      map_one]
  have hdouble : cartanCharSum ψ =
      2 * charTransform φ (fun u => (bernoulliTwoEvenCartan u : ℂ)) :=
    sum_eq_two_mul_sum_quotient (s := (-1 : CartanGroup p n t d)) (by simp)
      (neg_one_ne_one_cartan hodd hn t d)
      (fun x => (ψ x : ℂ) * (Rat.periodicBernoulli 2 ((x.val.re.val : ℚ) / (p ^ n : ℕ)) : ℂ))
      (fun x => by
        rw [map_mul, hψev, mul_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg, mul_one,
          QuadraticAlgebra.re_neg, rat_periodicBernoulli_two_neg_zmod])
      (fun u => (φ u : ℂ) * (bernoulliTwoEvenCartan u : ℂ)) (fun _ => rfl)
  intro h0; rw [h0, mul_zero] at hdouble; exact cartanCharSum_ne_zero hn hns hψ1 hψev hdouble
/-- **2D Cartan Regulator Bijectivity**: bijective action of `bernoulliRegulator2D` on `I_G`. -/
theorem bijective_bernoulliRegulator2D_aug {p n : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (hn : 1 ≤ n) {t d : ℤ} (hns : IsNonsplitQuad p t d) :
    Function.Bijective (bernoulliRegulator2DAugLin p n t d) :=
  (LinearMap.equivOfDetNeZero _ (det_bernoulliRegulator2D_aug_ne_zero hodd hn hns)).bijective
end NonsplitCartan

/-! ### Section 5: Exact `B₂`-Regulator Determinant Computations & 2D Cartan Witnesses -/
section SanityWitnesses
private theorem evenUnitQuotMk_eq_iff {N : ℕ} (u v : (ZMod N)ˣ) :
    evenUnitQuotMk N u = evenUnitQuotMk N v ↔ u⁻¹ * v = 1 ∨ u⁻¹ * v = -1 := by
  simp [evenUnitQuotMk, QuotientGroup.eq, mem_involutionSubgroup]
private theorem evenUnitQuot_bijective {N : ℕ} {α : Type*} (u : (ZMod N)ˣ) (f : α → ℕ)
    (hinj : ∀ a b, (u ^ f a)⁻¹ * u ^ f b = 1 ∨ (u ^ f a)⁻¹ * u ^ f b = -1 → a = b)
    (hsurj : ∀ v : (ZMod N)ˣ, ∃ a, (u ^ f a)⁻¹ * v = 1 ∨ (u ^ f a)⁻¹ * v = -1) :
    Function.Bijective (fun a => (evenUnitQuotMk N u) ^ f a) :=
  ⟨fun a b h => hinj a b ((evenUnitQuotMk_eq_iff _ _).mp (by simpa [← map_pow] using h)),
   fun q => let ⟨v, hv⟩ := QuotientGroup.mk_surjective q; let ⟨a, ha⟩ := hsurj v
     ⟨a, by dsimp only; rw [← hv, ← map_pow]; exact (evenUnitQuotMk_eq_iff _ _).mpr ha⟩⟩
private theorem bernoulliTwoEvenUnit_val {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    bernoulliTwoEvenUnit N (evenUnitQuotMk N u) =
      (((u : ZMod N).val : ℚ) / N) ^ 2 - (((u : ZMod N).val : ℚ) / N) + 1 / 6 := by
  rw [bernoulliTwoEvenUnit_mk, rat_periodicBernoulli_two_zmod, Polynomial.bernoulli_def]
  norm_num [Finset.sum_range_succ, bernoulli]; ring
/-- Exact rational determinant at `N = 5`: `(bernoulliRegulator1D 5).det = -2 / 375`. -/
theorem det_bernoulliRegulator1D_five : (bernoulliRegulator1D 5).det = -2 / 375 := by
  let u2 : (ZMod 5)ˣ := Units.mkOfMulEqOne 2 3 (by decide)
  let g2 : EvenUnitQuot 5 := evenUnitQuotMk 5 u2
  have hbij : Function.Bijective (fun i : Fin 2 => g2 ^ i.val) :=
    evenUnitQuot_bijective u2 Fin.val (by decide) (by decide)
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective _ hbij), Matrix.det_fin_two]
  have h0 : bernoulliTwoEvenUnit 5 1 = 1 / 150 := by
    change bernoulliTwoEvenUnit 5 (evenUnitQuotMk 5 1) = _
    rw [bernoulliTwoEvenUnit_val]; norm_num [show (1 : ZMod 5).val = 1 by decide]
  have h1 : bernoulliTwoEvenUnit 5 g2 = -11 / 150 := by
    rw [bernoulliTwoEvenUnit_val]; norm_num [u2, show (2 : ZMod 5).val = 2 by decide]
  have hg2 : g2 * g2 = 1 := by
    rw [← map_mul, show (1 : EvenUnitQuot 5) = evenUnitQuotMk 5 1 from rfl, evenUnitQuotMk_eq_iff]
    decide
  simp only [Matrix.submatrix_apply, bernoulliRegulator1D_apply, Equiv.ofBijective_apply,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, inv_one, one_mul, mul_one,
    inv_eq_of_mul_eq_one_right hg2, hg2, h0, h1]; norm_num
/-- Exact rational determinant at `N = 7`: `(bernoulliRegulator1D 7).det = -2 / 2401`. -/
theorem det_bernoulliRegulator1D_seven : (bernoulliRegulator1D 7).det = -2 / 2401 := by
  let u2 : (ZMod 7)ˣ := Units.mkOfMulEqOne 2 4 (by decide)
  let g2 : EvenUnitQuot 7 := evenUnitQuotMk 7 u2
  have hbij : Function.Bijective (fun i : Fin 3 => g2 ^ i.val) :=
    evenUnitQuot_bijective u2 Fin.val (by decide) (by decide)
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective _ hbij), Matrix.det_fin_three]
  have h0 : bernoulliTwoEvenUnit 7 1 = 13 / 294 := by
    change bernoulliTwoEvenUnit 7 (evenUnitQuotMk 7 1) = _
    rw [bernoulliTwoEvenUnit_val]; norm_num [show (1 : ZMod 7).val = 1 by decide]
  have h1 : bernoulliTwoEvenUnit 7 g2 = -11 / 294 := by
    rw [bernoulliTwoEvenUnit_val]; norm_num [u2, show (2 : ZMod 7).val = 2 by decide]
  have h2 : bernoulliTwoEvenUnit 7 (g2 ^ 2) = -23 / 294 := by
    change bernoulliTwoEvenUnit 7 (evenUnitQuotMk 7 (u2 ^ 2)) = _
    rw [bernoulliTwoEvenUnit_val]; norm_num [u2, show (4 : ZMod 7).val = 4 by decide]
  have hg3 : g2 * g2 ^ 2 = 1 := by
    rw [← map_pow, ← map_mul, show (1 : EvenUnitQuot 7) = evenUnitQuotMk 7 1 from rfl,
      evenUnitQuotMk_eq_iff]; decide
  have hg3' : g2 ^ 2 * g2 = 1 := by rw [mul_comm]; exact hg3
  have hg22 : g2 ^ 2 * g2 ^ 2 = g2 := by
    rw [← map_pow, ← map_mul, evenUnitQuotMk_eq_iff]; decide
  simp only [Matrix.submatrix_apply, bernoulliRegulator1D_apply, Equiv.ofBijective_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, inv_one, one_mul, mul_one,
    inv_eq_of_mul_eq_one_right hg3, inv_eq_of_mul_eq_one_right hg3', hg3, hg3', hg22,
    show g2 * g2 = g2 ^ 2 from (sq g2).symm, h0, h1, h2]; norm_num
private theorem det_lower_fin {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j : Fin n, i < j → M i j = 0) : M.det = ∏ i : Fin n, M i i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Matrix.det_succ_row_zero, Fin.prod_univ_succ,
      Finset.sum_eq_single 0 (fun j _ hj => by simp [h 0 j (Fin.pos_of_ne_zero hj)]) (by simp)]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    exact congrArg (M 0 0 * ·) (ih _ fun i j hij => h i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
private theorem det_of_lu_smul {n : ℕ} (k : ℤ) (L M U : Matrix (Fin n) (Fin n) ℤ)
    (hLM : L * M = k • U) (hL : ∀ i j : Fin n, i < j → L i j = 0)
    (hU : ∀ i j : Fin n, i < j → U j i = 0) :
    (∏ i : Fin n, L i i) * M.det = k ^ n * ∏ i : Fin n, U i i := by
  have h := congrArg Matrix.det hLM
  rwa [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, det_lower_fin L hL,
    ← Matrix.det_transpose U, det_lower_fin Uᵀ hU] at h
/-- Exact value at `N = 25`: `(bernoulliRegulator1D 25).det = -23301632 / 7152557373046875`. -/
theorem det_bernoulliRegulator1D_twentyFive :
    (bernoulliRegulator1D 25).det = -23301632 / 7152557373046875 := by
  let u2 : (ZMod 25)ˣ := Units.mkOfMulEqOne 2 13 (by decide)
  let g2 : EvenUnitQuot 25 := evenUnitQuotMk 25 u2
  let idx : Fin 5 ⊕ Fin 5 → Fin 10 := Sum.elim (fun i => ⟨i.val, by omega⟩)
    (fun i => ⟨i.val + 5, by omega⟩)
  let e : Fin 5 ⊕ Fin 5 ≃ EvenUnitQuot 25 := Equiv.ofBijective _
    (evenUnitQuot_bijective u2 (fun s => (idx s).val) (by decide) (by decide))
  let c : Fin 10 → ℤ := ![481, 349, 121, -191, -239, -131, -299, 229, -59, -311]
  have hv : ∀ k : Fin 10, ((u2 ^ k.val : (ZMod 25)ˣ) : ZMod 25).val =
      (![1, 2, 4, 8, 16, 7, 14, 3, 6, 12] : Fin 10 → ℕ) k := by decide
  have hc : ∀ k : Fin 10, 3750 * bernoulliTwoEvenUnit 25 (g2 ^ k.val) = (c k : ℚ) := fun k => by
    change 3750 * bernoulliTwoEvenUnit 25 (evenUnitQuotMk 25 (u2 ^ k.val)) = (c k : ℚ)
    rw [bernoulliTwoEvenUnit_val, hv k]; fin_cases k <;> norm_num [c]
  have hsub : ∀ a b : Fin 10,
      g2 ^ a.val * (g2 ^ b.val)⁻¹ = g2 ^ (⟨(a.val + 10 - b.val) % 10, by omega⟩ : Fin 10).val := by
    intro a b; rw [← map_pow, ← map_pow, ← map_inv, ← map_mul, ← map_pow, evenUnitQuotMk_eq_iff]
    revert a b; decide
  let X : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => c ⟨(i.val + 10 - j.val) % 10, by omega⟩
  let Y : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => c ⟨(i.val + 5 - j.val) % 10, by omega⟩
  have hblk : (3750 : ℚ) • (bernoulliRegulator1D 25).submatrix e e =
      (Matrix.fromBlocks X Y Y X).map (Int.castRingHom ℚ) := by
    ext s t
    change 3750 * bernoulliTwoEvenUnit 25 (g2 ^ (idx s).val * (g2 ^ (idx t).val)⁻¹) =
      ((Matrix.fromBlocks X Y Y X s t : ℤ) : ℚ)
    rw [hsub, hc]; cases s <;> cases t <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, X, Y, Matrix.of_apply, idx, Sum.elim_inl, Sum.elim_inr] <;>
      exact congrArg (fun k : Fin 10 => (c k : ℚ)) (Fin.ext (by dsimp; omega))
  have hdet_blk : (Matrix.fromBlocks X Y Y X).det = (X + Y).det * (X - Y).det := by
    let P : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ := Matrix.fromBlocks 1 1 0 1
    let Q : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ := Matrix.fromBlocks 1 (-1) 0 1
    have hmul : P * Matrix.fromBlocks X Y Y X * Q = Matrix.fromBlocks (X + Y) 0 Y (X - Y) := by
      simp only [P, Q, Matrix.fromBlocks_multiply, one_mul, mul_one, zero_mul, mul_zero,
        Matrix.mul_neg, add_zero, zero_add]; congr 1 <;> abel
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one] at hd; simpa using hd
  let LA : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; -1, 7, 0, 0, 0; -4, -7, 5, 0, 0;
    13, -2, 3, 22, 0; 86, 75, 91, 100, 74]
  let UA : Matrix (Fin 5) (Fin 5) ℤ := !![7, -11, -5, 7, 1; 0, 60, -72, -42, 48;
    0, 0, 132, -48, -78; 0, 0, 0, 222, -258; 0, 0, 0, 0, -426]
  let LB : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; -18, 17, 0, 0, 0; 15, -12, 13, 0, 0;
    -93, 96, -83, 108, 0; 519, -600, 664, -675, 747]
  let UB : Matrix (Fin 5) (Fin 5) ℤ := !![51, -6, 11, 9, -54; 0, 975, -300, 25, 1125;
    0, 0, 900, -75, -775; 0, 0, 0, 6225, 4325; 0, 0, 0, 0, 16025]
  have hdetA : (X + Y).det = -28755000000000 := by
    have h := det_of_lu_smul 50 LA (X + Y) UA (by decide)
      (fun i j => by fin_cases i <;> fin_cases j <;> decide)
      (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    norm_num [LA, UA, Fin.prod_univ_five] at h; linarith
  have hdetB : (X - Y).det = 62305200000000 := by
    have h := det_of_lu_smul 12 LB (X - Y) UB (by decide)
      (fun i j => by fin_cases i <;> fin_cases j <;> decide)
      (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    norm_num [LB, UB, Fin.prod_univ_five] at h; linarith
  have hscale := congrArg Matrix.det hblk
  have hmap_det : ((Matrix.fromBlocks X Y Y X).map (Int.castRingHom ℚ)).det =
      ((Matrix.fromBlocks X Y Y X).det : ℚ) := ((Int.castRingHom ℚ).map_det _).symm
  rw [Matrix.det_smul, Matrix.det_submatrix_equiv_self e, hmap_det, hdet_blk,
    hdetA, hdetB] at hscale
  simp only [Fintype.card_sum, Fintype.card_fin] at hscale; norm_num at hscale; linarith [hscale]
/-- Instantiated 2D nonsplit Cartan regulator nonvanishing witness at `N = 5` (`t = 0, d = -2`). -/
theorem det_bernoulliRegulator2D_aug_five_ne_zero :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    LinearMap.det (groupMatrixAugLin
      (fun u : EvenCartanQuot 5 1 0 (-2) => (bernoulliTwoEvenCartan u : ℂ))) ≠ 0 := by
  dsimp only; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← bernoulliRegulator2DAugLin_eq_groupMatrixAugLin]
  exact det_bernoulliRegulator2D_aug_ne_zero (by decide) le_rfl
    (fun a₀ a₁ => by revert a₀ a₁; decide)
/-- Instantiated 2D nonsplit Cartan regulator nonvanishing witness at `N = 7` (`t = 0, d = -3`). -/
theorem det_bernoulliRegulator2D_aug_seven_ne_zero :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    LinearMap.det (groupMatrixAugLin
      (fun u : EvenCartanQuot 7 1 0 (-3) => (bernoulliTwoEvenCartan u : ℂ))) ≠ 0 := by
  dsimp only; have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [← bernoulliRegulator2DAugLin_eq_groupMatrixAugLin]
  exact det_bernoulliRegulator2D_aug_ne_zero (by decide) le_rfl
    (fun a₀ a₁ => by revert a₀ a₁; decide)
/-- Instantiated 2D nonsplit Cartan regulator nonvanishing witness at `N = 25` (`t = 0, d = -2`). -/
theorem det_bernoulliRegulator2D_aug_twentyFive_ne_zero :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    LinearMap.det (groupMatrixAugLin
      (fun u : EvenCartanQuot 5 2 0 (-2) => (bernoulliTwoEvenCartan u : ℂ))) ≠ 0 := by
  dsimp only; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← bernoulliRegulator2DAugLin_eq_groupMatrixAugLin]
  exact det_bernoulliRegulator2D_aug_ne_zero (by decide) (by decide)
    (fun a₀ a₁ => by revert a₀ a₁; decide)
end SanityWitnesses
end PaperLib.PuncturedSiegelDistribution
