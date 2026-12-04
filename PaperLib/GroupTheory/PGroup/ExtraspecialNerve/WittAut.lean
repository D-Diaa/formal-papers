module

public import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models
public import PaperLib.LinearAlgebra.BilinearForm.Transvection
public import PaperLib.LinearAlgebra.BilinearForm.WittExtension

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Symplectic Transvections, Quadratic Coboundaries, and Witt Automorphisms

Linear-algebraic Witt extension helpers over `ZMod p`, the odd-prime Wigner linear character
`ExtraspecialPlus.wignerChar`, characteristic-`2` quadratic coboundaries and Eichler--Siegel
orthogonal transvections, and central-fixing Witt transitivity theorems for `ExtraspecialPlus p n`
(odd prime `p` and `p = 2`), `ExtraspecialMinusTwo n`, and `AlmostExtraspecialTwo n`.

## Main declarations

* `ExtraspecialPlus.wignerChar`, `ExtraspecialPlus.wignerChar_def`,
  `ExtraspecialPlus.wignerChar_one`, `ExtraspecialPlus.wignerChar_centralGen`,
  `ExtraspecialPlus.wignerChar_xGen`, `ExtraspecialPlus.wignerChar_yGen`,
  `ExtraspecialPlus.wignerChar_inv`, `ExtraspecialPlus.wignerChar_mul_eq`,
  `ExtraspecialPlus.wignerChar_mul_of_commute`, `ExtraspecialPlus.wignerChar_pow`:
  the odd-prime Wigner splitting `(u, a) ↦ a - 2⁻¹ * symplecticCocycle p n u u`, additive on
  every commuting pair and sending `centralGen p n ↦ 1`.
* `ExtraspecialPlus.centralTwist`, `ExtraspecialPlus.liftSympIso`,
  `ExtraspecialPlus.exists_mulAut_fix_centralGen_apply_eq_of_odd`,
  `ExtraspecialPlus.exists_mulAut_fix_centralGen_pair_eq_of_odd`,
  `ExtraspecialPlus.exists_mulAut_fix_centralGen_pair_eq_of_commutator_ne_one_of_odd`:
  symplectic isometry lifts and Witt transitivity on non-central elements and pairs for odd prime
  `p`.
* `charTwoCoboundary`, `charTwoCoboundary_zero`, `charTwoCoboundary_add`, `eichlerTransvection`,
  `transvection_preserves_Q_general`, `exists_quadIso_apply_eq`,
  `exists_quadIso_isotropic_pair_eq`:
  characteristic-`2` quadratic coboundaries and universal orthogonal transitivity for quadratic
  forms polarizing to `stdSympBilin 2 n`.
* `ExtraspecialPlus.liftTwoIso`, `ExtraspecialPlus.transvectionAut`,
  `ExtraspecialPlus.exists_mulAut_fix_centralGen_apply_eq_two`,
  `ExtraspecialPlus.exists_mulAut_fix_centralGen_involution_pair_eq_two`:
  characteristic-`2` quadratic isometry lifts, anisotropic transvection automorphisms, and
  central-fixing transitivity on non-central elements and involution pairs in
  `ExtraspecialPlus 2 n`.
* `ExtraspecialMinusTwo.centralTwist`, `ExtraspecialMinusTwo.liftTwoIso`,
  `ExtraspecialMinusTwo.transvectionAut`,
  `ExtraspecialMinusTwo.exists_mulAut_fix_centralGen_apply_eq`,
  `ExtraspecialMinusTwo.exists_mulAut_fix_centralGen_involution_pair_eq`:
  characteristic-`2` quadratic isometry lifts, anisotropic transvection automorphisms, and
  central-fixing transitivity on non-central elements and involution pairs in
  `ExtraspecialMinusTwo n`.
* `AlmostExtraspecialTwo.centralTwist`, `AlmostExtraspecialTwo.transvectionAut`,
  `AlmostExtraspecialTwo.exists_mulAut_fix_center_of_mem_isometryGroup`,
  `AlmostExtraspecialTwo.exists_mulAut_fix_center_apply_eq`,
  `AlmostExtraspecialTwo.exists_mulAut_fix_center_pair_eq`:
  unrestricted symplectic transvection lifts (isotropic and anisotropic) and full center-fixing
  transitivity on non-central elements and pairs in `AlmostExtraspecialTwo n`.
-/

@[expose] public section

open scoped commutatorElement BigOperators

/-! ### Helper linear-algebra utilities over `ZMod p` -/

section Helpers

/-- Every nonzero vector in `Fin n → ZMod p × ZMod p` takes any prescribed value under some
additive homomorphism to `ZMod p`. -/
theorem exists_addMonoidHom_apply_eq {p n : ℕ} [Fact p.Prime]
    {u : Fin n → ZMod p × ZMod p} (hu : u ≠ 0) (c : ZMod p) :
    ∃ L : (Fin n → ZMod p × ZMod p) →+ ZMod p, L u = c := by
  have hi : ∃ i : Fin n, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨i, hi⟩ := hi
  by_cases h1 : (u i).1 ≠ 0
  · exact ⟨{ toFun := fun v ↦ c * (u i).1⁻¹ * (v i).1
             map_zero' := by simp
             map_add' := fun x y ↦ by simp [mul_add] },
      by simp [mul_assoc, inv_mul_cancel₀ h1]⟩
  · push Not at h1
    have h2 : (u i).2 ≠ 0 := fun h2 ↦ hi (Prod.ext h1 h2)
    exact ⟨{ toFun := fun v ↦ c * (u i).2⁻¹ * (v i).2
             map_zero' := by simp
             map_add' := fun x y ↦ by simp [mul_add] },
      by simp [mul_assoc, inv_mul_cancel₀ h2]⟩

/-- Skew-symmetry of `stdSympBilin p n`. -/
theorem stdSympBilin_swap {p n : ℕ} (u v : Fin n → ZMod p × ZMod p) :
    stdSympBilin p n v u = -stdSympBilin p n u v := by
  simp only [stdSympBilin_def]; ring

/-- Symmetry of `stdSympBilin 2 n` in characteristic `2`. -/
theorem stdSympBilin_symm_two {n : ℕ} (u v : Fin n → ZMod 2 × ZMod 2) :
    stdSympBilin 2 n u v = stdSympBilin 2 n v u := by
  rw [stdSympBilin_swap, CharTwo.neg_eq]

private lemma exists_linearMap_fin_eq {p n m : ℕ} [Fact p.Prime]
    {u : Fin m → Fin n → ZMod p × ZMod p} (hli : LinearIndependent (ZMod p) u)
    (c : Fin m → ZMod p) :
    ∃ f : (Fin n → ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, ∀ i, f (u i) = c i := by
  let W : Submodule (ZMod p) (Fin n → ZMod p × ZMod p) :=
    Submodule.span (ZMod p) (Set.range u)
  let b : Module.Basis (Fin m) (ZMod p) W := Module.Basis.span hli
  let f₀ : W →ₗ[ZMod p] ZMod p := b.constr (ZMod p) c
  obtain ⟨f, hf⟩ := f₀.exists_extend
  refine ⟨f, fun i ↦ ?_⟩
  have hbi : (b i : Fin n → ZMod p × ZMod p) = u i :=
    congrArg Subtype.val (Module.Basis.span_apply hli i)
  have hval := LinearMap.congr_fun hf (b i)
  simpa [hbi, f₀] using hval

/-- Any `ZMod p`-linearly independent pair in `Fin n → ZMod p × ZMod p` takes prescribed values
under some additive homomorphism to `ZMod p`. -/
theorem exists_addMonoidHom_pair_eq {p n : ℕ} [Fact p.Prime]
    {u₁ u₂ : Fin n → ZMod p × ZMod p} (hli : LinearIndependent (ZMod p) ![u₁, u₂])
    (c₁ c₂ : ZMod p) :
    ∃ L : (Fin n → ZMod p × ZMod p) →+ ZMod p, L u₁ = c₁ ∧ L u₂ = c₂ := by
  obtain ⟨f, hf⟩ := exists_linearMap_fin_eq hli ![c₁, c₂]
  exact ⟨f.toAddMonoidHom, hf 0, hf 1⟩

private lemma exists_stdSympBilin_eq_of_linearMap {p n : ℕ} [Fact p.Prime]
    (f : (Fin n → ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) :
    ∃ x : Fin n → ZMod p × ZMod p, ∀ v, stdSympBilin p n x v = f v := by
  have hinj : Function.Injective (stdSympBilin p n) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact (nondegenerate_stdSympBilin p n).1 x fun y ↦ by rw [hx]; rfl
  let e : (Fin n → ZMod p × ZMod p) ≃ₗ[ZMod p]
      Module.Dual (ZMod p) (Fin n → ZMod p × ZMod p) :=
    LinearEquiv.ofBijective (stdSympBilin p n)
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq.symm)).mp hinj⟩
  exact ⟨e.symm f, fun v ↦ LinearMap.congr_fun (e.apply_symm_apply f) v⟩

private lemma exists_stdSympBilin_fin_eq {p n m : ℕ} [Fact p.Prime]
    {u : Fin m → Fin n → ZMod p × ZMod p} (hli : LinearIndependent (ZMod p) u)
    (c : Fin m → ZMod p) :
    ∃ x : Fin n → ZMod p × ZMod p, ∀ i, stdSympBilin p n x (u i) = c i := by
  obtain ⟨f, hf⟩ := exists_linearMap_fin_eq hli c
  obtain ⟨x, hx⟩ := exists_stdSympBilin_eq_of_linearMap f
  exact ⟨x, fun i ↦ (hx (u i)).trans (hf i)⟩

/-- Two vectors with nonzero symplectic pairing are `ZMod p`-linearly independent. -/
theorem linearIndependent_pair_of_stdSympBilin_ne_zero {p n : ℕ} [Fact p.Prime]
    {u₁ u₂ : Fin n → ZMod p × ZMod p} (h : stdSympBilin p n u₁ u₂ ≠ 0) :
    LinearIndependent (ZMod p) ![u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : g 0 • u₁ + g 1 • u₂ = 0 := by simpa [Fin.sum_univ_two] using hg
  have h0 : g 0 = 0 := by
    have hB : stdSympBilin p n (g 0 • u₁ + g 1 • u₂) u₂ = 0 := by rw [hsum, map_zero]; rfl
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      (isAlt_stdSympBilin p n).self_eq_zero, mul_zero, add_zero] at hB
    exact (mul_eq_zero.mp hB).resolve_right h
  have h1 : g 1 = 0 := by
    have hB : stdSympBilin p n u₁ (g 0 • u₁ + g 1 • u₂) = 0 := by rw [hsum, map_zero]
    simp only [map_add, map_smul, smul_eq_mul, (isAlt_stdSympBilin p n).self_eq_zero,
      mul_zero, zero_add] at hB
    exact (mul_eq_zero.mp hB).resolve_right h
  intro i; fin_cases i <;> assumption

/-- Over `ZMod 2`, any two distinct nonzero vectors are linearly independent. -/
theorem linearIndependent_pair_zmodTwo {n : ℕ} {u₁ u₂ : Fin n → ZMod 2 × ZMod 2}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hne : u₁ ≠ u₂) :
    LinearIndependent (ZMod 2) ![u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : g 0 • u₁ + g 1 • u₂ = 0 := by simpa [Fin.sum_univ_two] using hg
  rcases zmod_two_eq_zero_or_one (g 0) with h0 | h0 <;>
    rcases zmod_two_eq_zero_or_one (g 1) with h1 | h1
  · intro i; fin_cases i <;> assumption
  · exfalso; apply hu₂
    simpa only [h0, h1, zero_smul, one_smul, zero_add] using hsum
  · exfalso; apply hu₁
    simpa only [h0, h1, zero_smul, one_smul, add_zero] using hsum
  · simp only [h0, h1, one_smul] at hsum
    have heq : u₁ = u₂ := by
      ext k
      · have hk := congrArg (fun f ↦ (f k).1) hsum
        simp only [Pi.add_apply, Prod.fst_add, Pi.zero_apply, Prod.fst_zero] at hk
        exact CharTwo.add_eq_zero.mp hk
      · have hk := congrArg (fun f ↦ (f k).2) hsum
        simp only [Pi.add_apply, Prod.snd_add, Pi.zero_apply, Prod.snd_zero] at hk
        exact CharTwo.add_eq_zero.mp hk
    exact absurd heq hne

/-- Witt extension for `2`-dimensional subspaces of `stdSympBilin p n`: any two linearly
independent pairs with equal symplectic pairing are related by a global symplectic isometry. -/
theorem exists_sympIsometry_pair_eq {p n : ℕ} [Fact p.Prime]
    {u₁ u₂ w₁ w₂ : Fin n → ZMod p × ZMod p}
    (hB : stdSympBilin p n u₁ u₂ = stdSympBilin p n w₁ w₂)
    (hu : LinearIndependent (ZMod p) ![u₁, u₂])
    (hw : LinearIndependent (ZMod p) ![w₁, w₂]) :
    ∃ T ∈ (stdSympBilin p n).isometryGroup, T u₁ = w₁ ∧ T u₂ = w₂ := by
  let V := Fin n → ZMod p × ZMod p
  let W₁ : Submodule (ZMod p) V := Submodule.span (ZMod p) (Set.range ![u₁, u₂])
  let W₂ : Submodule (ZMod p) V := Submodule.span (ZMod p) (Set.range ![w₁, w₂])
  let b₁ : Module.Basis (Fin 2) (ZMod p) W₁ := Module.Basis.span hu
  let b₂ : Module.Basis (Fin 2) (ZMod p) W₂ := Module.Basis.span hw
  let e : W₁ ≃ₗ[ZMod p] W₂ := b₁.equiv b₂ (Equiv.refl (Fin 2))
  have hb10 : (b₁ 0 : V) = u₁ := congrArg Subtype.val (Module.Basis.span_apply hu 0)
  have hb11 : (b₁ 1 : V) = u₂ := congrArg Subtype.val (Module.Basis.span_apply hu 1)
  have hb20 : (b₂ 0 : V) = w₁ := congrArg Subtype.val (Module.Basis.span_apply hw 0)
  have hb21 : (b₂ 1 : V) = w₂ := congrArg Subtype.val (Module.Basis.span_apply hw 1)
  have he0 : (e (b₁ 0) : V) = w₁ := by simp [e, hb20]
  have he1 : (e (b₁ 1) : V) = w₂ := by simp [e, hb21]
  have hB' : stdSympBilin p n u₂ u₁ = stdSympBilin p n w₂ w₁ := by
    rw [stdSympBilin_swap u₁ u₂, stdSympBilin_swap w₁ w₂, hB]
  let f : ((stdSympBilin p n).restrict W₁).IsometryEquiv ((stdSympBilin p n).restrict W₂) :=
    { toLinearEquiv := e
      map_app' := fun x y ↦ by
        have hx : x = b₁.repr x 0 • b₁ 0 + b₁.repr x 1 • b₁ 1 := by
          have := (b₁.sum_repr x).symm; rwa [Fin.sum_univ_two] at this
        have hy : y = b₁.repr y 0 • b₁ 0 + b₁.repr y 1 • b₁ 1 := by
          have := (b₁.sum_repr y).symm; rwa [Fin.sum_univ_two] at this
        change stdSympBilin p n (e x : V) (e y : V) = stdSympBilin p n (x : V) (y : V)
        rw [hx, hy]
        simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower, he0, he1,
          hb10, hb11, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          (isAlt_stdSympBilin p n).self_eq_zero, mul_zero, add_zero, zero_add]
        rw [hB, hB'] }
  obtain ⟨T, hT⟩ := LinearMap.BilinForm.IsAlt.exists_isometryGroup_extend_restrict
    (isAlt_stdSympBilin p n) (nondegenerate_stdSympBilin p n) f
  refine ⟨T.1, T.2, ?_, ?_⟩
  · have h0 := hT (b₁ 0)
    change T.1 (b₁ 0 : V) = (e (b₁ 0) : V) at h0
    rwa [hb10, he0] at h0
  · have h1 := hT (b₁ 1)
    change T.1 (b₁ 1 : V) = (e (b₁ 1) : V) at h1
    rwa [hb11, he1] at h1

end Helpers

/-! ### Odd-prime Wigner linear character and symplectic lifts on `ExtraspecialPlus p n` -/

namespace ExtraspecialPlus

section WignerAndOdd

variable {p n : ℕ}

/-- The odd-prime Wigner linear character `(u, a) ↦ a - 2⁻¹ * symplecticCocycle p n u u` on
`ExtraspecialPlus p n`, additive on every commuting pair and sending `centralGen p n ↦ 1`. -/
def wignerChar (p n : ℕ) (g : ExtraspecialPlus p n) : ZMod p :=
  g.z - (2 : ZMod p)⁻¹ * symplecticCocycle p n g.vec g.vec

theorem wignerChar_def (p n : ℕ) (g : ExtraspecialPlus p n) :
    wignerChar p n g = g.z - (2 : ZMod p)⁻¹ * symplecticCocycle p n g.vec g.vec := rfl

@[simp, grind =] theorem wignerChar_one (p n : ℕ) : wignerChar p n 1 = 0 := by simp [wignerChar]

@[simp, grind =] theorem wignerChar_centralGen (p n : ℕ) :
    wignerChar p n (centralGen p n) = 1 := by simp [wignerChar]

@[simp, grind =] theorem wignerChar_xGen (p : ℕ) (i : Fin n) :
    wignerChar p n (xGen p i) = 0 := by
  have hcoc : symplecticCocycle p n (Pi.single i (1, 0)) (Pi.single i (1, 0)) = 0 := by
    rw [symplecticCocycle_def, Finset.sum_eq_zero]; intro j _; by_cases h : j = i <;> simp [h]
  simp [wignerChar, hcoc]

@[simp, grind =] theorem wignerChar_yGen (p : ℕ) (i : Fin n) :
    wignerChar p n (yGen p i) = 0 := by
  have hcoc : symplecticCocycle p n (Pi.single i (0, 1)) (Pi.single i (0, 1)) = 0 := by
    rw [symplecticCocycle_def, Finset.sum_eq_zero]; intro j _; by_cases h : j = i <;> simp [h]
  simp [wignerChar, hcoc]

private lemma two_mul_inv_zmod_odd [Fact p.Prime] (hp2 : 2 < p) :
    (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 :=
  mul_inv_cancel₀ fun h ↦ by
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    omega

/-- Coboundary formula for `wignerChar` on any product in `ExtraspecialPlus p n` for odd prime
`p`. -/
theorem wignerChar_mul_eq [Fact p.Prime] (hp2 : 2 < p) (a b : ExtraspecialPlus p n) :
    wignerChar p n (a * b) =
      wignerChar p n a + wignerChar p n b + (2 : ZMod p)⁻¹ * stdSympBilin p n a.vec b.vec := by
  have h2 := two_mul_inv_zmod_odd hp2
  simp only [wignerChar, mul_z, mul_vec, symplecticCocycle_add_left, symplecticCocycle_add_right,
    stdSympBilin_def]
  linear_combination -(symplecticCocycle p n a.vec b.vec * h2)

/-- For an odd prime `p`, `wignerChar` is additive on every commuting pair in
`ExtraspecialPlus p n`. -/
theorem wignerChar_mul_of_commute [Fact p.Prime] (hp2 : 2 < p) {a b : ExtraspecialPlus p n}
    (h : Commute a b) : wignerChar p n (a * b) = wignerChar p n a + wignerChar p n b := by
  rw [wignerChar_mul_eq hp2, (commute_iff a b).mp h, mul_zero, add_zero]

/-- For an odd prime `p`, `wignerChar` negates under group inversion. -/
theorem wignerChar_inv [Fact p.Prime] (hp2 : 2 < p) (a : ExtraspecialPlus p n) :
    wignerChar p n a⁻¹ = -wignerChar p n a := by
  have h := wignerChar_mul_of_commute hp2 (Commute.inv_left (Commute.refl a))
  rw [inv_mul_cancel, wignerChar_one] at h; exact eq_neg_of_add_eq_zero_left h.symm

/-- For an odd prime `p`, `wignerChar` is homogeneous on powers. -/
theorem wignerChar_pow [Fact p.Prime] (hp2 : 2 < p) (a : ExtraspecialPlus p n) (k : ℕ) :
    wignerChar p n (a ^ k) = (k : ZMod p) * wignerChar p n a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, wignerChar_mul_of_commute hp2 (Commute.pow_self a k), ih, Nat.cast_add,
      Nat.cast_one]; ring

/-- Central linear twist `(u, a) ↦ (u, a + L u)` on `ExtraspecialPlus p n`. -/
def centralTwist (L : (Fin n → ZMod p × ZMod p) →+ ZMod p) : MulAut (ExtraspecialPlus p n) where
  toFun g := ⟨g.vec, g.z + L g.vec⟩
  invFun g := ⟨g.vec, g.z - L g.vec⟩
  left_inv g := by ext : 1 <;> [rfl; simp]
  right_inv g := by ext : 1 <;> [rfl; simp]
  map_mul' a b := by ext : 1 <;> [rfl; exact (by simp only [mul_vec, mul_z, map_add]; ring)]

theorem centralTwist_def (L : (Fin n → ZMod p × ZMod p) →+ ZMod p) (g : ExtraspecialPlus p n) :
    centralTwist L g = ⟨g.vec, g.z + L g.vec⟩ := rfl

@[simp, grind =] theorem centralTwist_vec (L : (Fin n → ZMod p × ZMod p) →+ ZMod p)
    (g : ExtraspecialPlus p n) : (centralTwist L g).vec = g.vec := rfl

@[simp, grind =] theorem centralTwist_z (L : (Fin n → ZMod p × ZMod p) →+ ZMod p)
    (g : ExtraspecialPlus p n) : (centralTwist L g).z = g.z + L g.vec := rfl

@[simp] theorem centralTwist_centralGen (L : (Fin n → ZMod p × ZMod p) →+ ZMod p) :
    centralTwist L (centralGen p n) = centralGen p n := by ext : 1 <;> simp

/-- For an odd prime `p`, every symplectic isometry `T ∈ (stdSympBilin p n).isometryGroup` lifts
canonically to a `wignerChar`-preserving automorphism of `ExtraspecialPlus p n` fixing
`centralGen p n`. -/
def liftSympIso [Fact p.Prime] (hp2 : 2 < p)
    (T : (stdSympBilin p n).isometryGroup) : MulAut (ExtraspecialPlus p n) where
  toFun g :=
    ⟨T.1 g.vec, g.z + (2 : ZMod p)⁻¹ *
      (symplecticCocycle p n (T.1 g.vec) (T.1 g.vec) - symplecticCocycle p n g.vec g.vec)⟩
  invFun g :=
    ⟨T.1.symm g.vec, g.z + (2 : ZMod p)⁻¹ *
      (symplecticCocycle p n (T.1.symm g.vec) (T.1.symm g.vec) - symplecticCocycle p n g.vec g.vec)⟩
  left_inv g := by
    ext : 1
    · exact T.1.symm_apply_apply g.vec
    · change g.z + (2 : ZMod p)⁻¹ * (symplecticCocycle p n (T.1 g.vec) (T.1 g.vec) -
          symplecticCocycle p n g.vec g.vec) +
        (2 : ZMod p)⁻¹ * (symplecticCocycle p n (T.1.symm (T.1 g.vec)) (T.1.symm (T.1 g.vec)) -
          symplecticCocycle p n (T.1 g.vec) (T.1 g.vec)) = g.z
      rw [T.1.symm_apply_apply]; ring
  right_inv g := by
    ext : 1
    · exact T.1.apply_symm_apply g.vec
    · change g.z + (2 : ZMod p)⁻¹ * (symplecticCocycle p n (T.1.symm g.vec) (T.1.symm g.vec) -
          symplecticCocycle p n g.vec g.vec) +
        (2 : ZMod p)⁻¹ * (symplecticCocycle p n (T.1 (T.1.symm g.vec)) (T.1 (T.1.symm g.vec)) -
          symplecticCocycle p n (T.1.symm g.vec) (T.1.symm g.vec)) = g.z
      rw [T.1.apply_symm_apply]; ring
  map_mul' a b := by
    ext : 1
    · exact map_add T.1 a.vec b.vec
    · have h2 := two_mul_inv_zmod_odd hp2
      have hB : stdSympBilin p n (T.1 a.vec) (T.1 b.vec) = stdSympBilin p n a.vec b.vec :=
        LinearMap.BilinForm.mem_isometryGroup_iff.mp T.2 a.vec b.vec
      rw [stdSympBilin_def, stdSympBilin_def] at hB
      have hsym :
          symplecticCocycle p n (T.1 b.vec) (T.1 a.vec) - symplecticCocycle p n b.vec a.vec =
          symplecticCocycle p n (T.1 a.vec) (T.1 b.vec) - symplecticCocycle p n a.vec b.vec := by
        linear_combination -hB
      change a.z + b.z + symplecticCocycle p n a.vec b.vec +
          (2 : ZMod p)⁻¹ * (symplecticCocycle p n (T.1 (a.vec + b.vec)) (T.1 (a.vec + b.vec)) -
            symplecticCocycle p n (a.vec + b.vec) (a.vec + b.vec)) =
        a.z + (2 : ZMod p)⁻¹ * (symplecticCocycle p n (T.1 a.vec) (T.1 a.vec) -
            symplecticCocycle p n a.vec a.vec) +
        (b.z + (2 : ZMod p)⁻¹ * (symplecticCocycle p n (T.1 b.vec) (T.1 b.vec) -
            symplecticCocycle p n b.vec b.vec)) +
        symplecticCocycle p n (T.1 a.vec) (T.1 b.vec)
      simp only [map_add, symplecticCocycle_add_left, symplecticCocycle_add_right]
      linear_combination (2 : ZMod p)⁻¹ * hsym +
        (symplecticCocycle p n (T.1 a.vec) (T.1 b.vec) - symplecticCocycle p n a.vec b.vec) * h2

@[simp, grind =] theorem liftSympIso_vec [Fact p.Prime] (hp2 : 2 < p)
    (T : (stdSympBilin p n).isometryGroup) (g : ExtraspecialPlus p n) :
    (liftSympIso hp2 T g).vec = T.1 g.vec := rfl

@[simp] theorem liftSympIso_centralGen [Fact p.Prime] (hp2 : 2 < p)
    (T : (stdSympBilin p n).isometryGroup) :
    liftSympIso hp2 T (centralGen p n) = centralGen p n := by ext : 1 <;> simp [liftSympIso]

@[simp] theorem wignerChar_liftSympIso [Fact p.Prime] (hp2 : 2 < p)
    (T : (stdSympBilin p n).isometryGroup) (g : ExtraspecialPlus p n) :
    wignerChar p n (liftSympIso hp2 T g) = wignerChar p n g := by
  simp only [wignerChar, liftSympIso, MulEquiv.coe_mk, Equiv.coe_fn_mk]; ring

/-- For an odd prime `p`, central-fixing automorphisms of `ExtraspecialPlus p n` act transitively
on non-central elements. -/
theorem exists_mulAut_fix_centralGen_apply_eq_of_odd [Fact p.Prime] (hp2 : 2 < p)
    {g h : ExtraspecialPlus p n} (hg : g.vec ≠ 0) (hh : h.vec ≠ 0) :
    ∃ φ : MulAut (ExtraspecialPlus p n), φ (centralGen p n) = centralGen p n ∧ φ g = h := by
  obtain ⟨T, hTmem, hT⟩ := LinearMap.BilinForm.exists_mem_transvectionSubgroup_apply_eq
    (isAlt_stdSympBilin p n) (nondegenerate_stdSympBilin p n).1 hg hh
  let φ₁ := liftSympIso hp2 ⟨T,
    LinearMap.BilinForm.transvectionSubgroup_le_isometryGroup (isAlt_stdSympBilin p n) hTmem⟩
  obtain ⟨L, hL⟩ := exists_addMonoidHom_apply_eq hh (h.z - (φ₁ g).z)
  refine ⟨φ₁.trans (centralTwist L), by simp [φ₁], ?_⟩
  ext : 1
  · change (φ₁ g).vec = h.vec; simpa [φ₁] using hT
  · change (φ₁ g).z + L (φ₁ g).vec = h.z
    rw [show (φ₁ g).vec = h.vec by simpa [φ₁] using hT, hL, add_sub_cancel]

/-- For an odd prime `p`, central-fixing automorphisms of `ExtraspecialPlus p n` act transitively
on pairs with equal commutator and linearly independent symplectic projections. -/
theorem exists_mulAut_fix_centralGen_pair_eq_of_odd [Fact p.Prime] (hp2 : 2 < p)
    {g₁ g₂ h₁ h₂ : ExtraspecialPlus p n} (hcomm : ⁅g₁, g₂⁆ = ⁅h₁, h₂⁆)
    (hg : LinearIndependent (ZMod p) ![g₁.vec, g₂.vec])
    (hh : LinearIndependent (ZMod p) ![h₁.vec, h₂.vec]) :
    ∃ φ : MulAut (ExtraspecialPlus p n),
      φ (centralGen p n) = centralGen p n ∧ φ g₁ = h₁ ∧ φ g₂ = h₂ := by
  have hB : stdSympBilin p n g₁.vec g₂.vec = stdSympBilin p n h₁.vec h₂.vec := by
    simpa using congrArg ExtraspecialPlus.z hcomm
  obtain ⟨T, hTmem, hT₁, hT₂⟩ := exists_sympIsometry_pair_eq hB hg hh
  let φ₁ := liftSympIso hp2 ⟨T, hTmem⟩
  obtain ⟨L, hL₁, hL₂⟩ := exists_addMonoidHom_pair_eq hh (h₁.z - (φ₁ g₁).z) (h₂.z - (φ₁ g₂).z)
  refine ⟨φ₁.trans (centralTwist L), by simp [φ₁], ?_, ?_⟩
  · ext : 1
    · change (φ₁ g₁).vec = h₁.vec; simpa [φ₁] using hT₁
    · change (φ₁ g₁).z + L (φ₁ g₁).vec = h₁.z
      rw [show (φ₁ g₁).vec = h₁.vec by simpa [φ₁] using hT₁, hL₁, add_sub_cancel]
  · ext : 1
    · change (φ₁ g₂).vec = h₂.vec; simpa [φ₁] using hT₂
    · change (φ₁ g₂).z + L (φ₁ g₂).vec = h₂.z
      rw [show (φ₁ g₂).vec = h₂.vec by simpa [φ₁] using hT₂, hL₂, add_sub_cancel]

/-- For an odd prime `p`, central-fixing automorphisms of `ExtraspecialPlus p n` act transitively
on non-commuting pairs of equal commutator. -/
theorem exists_mulAut_fix_centralGen_pair_eq_of_commutator_ne_one_of_odd [Fact p.Prime]
    (hp2 : 2 < p) {g₁ g₂ h₁ h₂ : ExtraspecialPlus p n}
    (hcomm : ⁅g₁, g₂⁆ = ⁅h₁, h₂⁆) (hne : ⁅g₁, g₂⁆ ≠ 1) :
    ∃ φ : MulAut (ExtraspecialPlus p n),
      φ (centralGen p n) = centralGen p n ∧ φ g₁ = h₁ ∧ φ g₂ = h₂ := by
  have hgB : stdSympBilin p n g₁.vec g₂.vec ≠ 0 :=
    fun h0 ↦ hne (by rw [commutatorElement_eq, h0]; rfl)
  have hhB : stdSympBilin p n h₁.vec h₂.vec ≠ 0 := by
    have : stdSympBilin p n g₁.vec g₂.vec = stdSympBilin p n h₁.vec h₂.vec := by
      simpa using congrArg ExtraspecialPlus.z hcomm
    rwa [← this]
  exact exists_mulAut_fix_centralGen_pair_eq_of_odd hp2 hcomm
    (linearIndependent_pair_of_stdSympBilin_ne_zero hgB)
    (linearIndependent_pair_of_stdSympBilin_ne_zero hhB)

end WignerAndOdd

end ExtraspecialPlus

/-! ### Characteristic-`2` quadratic coboundaries and universal orthogonal transitivity -/

section CharTwoUniversal

/-- Standard coordinate projection of `Fin n → ZMod 2 × ZMod 2` indexed by `Fin (2 * n)`. -/
def stdCoord {n : ℕ} (u : Fin n → ZMod 2 × ZMod 2) (k : Fin (2 * n)) : ZMod 2 :=
  if k.1 % 2 = 0 then (u ⟨k.1 / 2, by omega⟩).1 else (u ⟨k.1 / 2, by omega⟩).2

/-- Standard basis vector of `Fin n → ZMod 2 × ZMod 2` indexed by `Fin (2 * n)`. -/
def stdBasisVec {n : ℕ} (k : Fin (2 * n)) : Fin n → ZMod 2 × ZMod 2 :=
  if k.1 % 2 = 0 then Pi.single ⟨k.1 / 2, by omega⟩ (1, 0)
  else Pi.single ⟨k.1 / 2, by omega⟩ (0, 1)

/-- Canonical quadratic coboundary for an alternating bilinear form `f` on
`Fin n → ZMod 2 × ZMod 2`. -/
def charTwoCoboundary {n : ℕ}
    (f : (Fin n → ZMod 2 × ZMod 2) → (Fin n → ZMod 2 × ZMod 2) → ZMod 2)
    (u : Fin n → ZMod 2 × ZMod 2) : ZMod 2 :=
  ∑ p : Fin (2 * n), ∑ q ∈ Finset.univ.filter (p < ·),
    stdCoord u p * stdCoord u q * f (stdBasisVec p) (stdBasisVec q)

private lemma stdCoord_add {n : ℕ} (u v : Fin n → ZMod 2 × ZMod 2) (k : Fin (2 * n)) :
    stdCoord (u + v) k = stdCoord u k + stdCoord v k := by
  simp only [stdCoord, Pi.add_apply]; split_ifs <;> rfl

private lemma stdCoord_zero {n : ℕ} (k : Fin (2 * n)) :
    stdCoord (0 : Fin n → ZMod 2 × ZMod 2) k = 0 := by
  simp only [stdCoord, Pi.zero_apply]; split_ifs <;> rfl

@[simp] theorem charTwoCoboundary_zero {n : ℕ}
    (f : (Fin n → ZMod 2 × ZMod 2) → (Fin n → ZMod 2 × ZMod 2) → ZMod 2) :
    charTwoCoboundary f 0 = 0 := by simp [charTwoCoboundary, stdCoord_zero]

private lemma sum_stdCoord_smul_stdBasisVec {n : ℕ} (u : Fin n → ZMod 2 × ZMod 2) :
    ∑ k : Fin (2 * n), stdCoord u k • stdBasisVec k = u := by
  ext i
  · rw [Finset.sum_apply, Prod.fst_sum, Finset.sum_eq_single (⟨2 * i.1, by omega⟩ : Fin (2 * n))]
    · simp [stdCoord, stdBasisVec]
    · intro k _ hk
      simp only [stdCoord, stdBasisVec, Pi.smul_apply, Prod.smul_fst, smul_eq_mul]
      split_ifs with hmod
      · have hne : (⟨k.1 / 2, by omega⟩ : Fin n) ≠ i := fun heq ↦ hk (Fin.ext (by
          have hv : k.1 / 2 = i.1 := congrArg Fin.val heq
          change k.1 = 2 * i.1; omega))
        simp [Pi.single_eq_of_ne' hne]
      · by_cases heq : (⟨k.1 / 2, by omega⟩ : Fin n) = i
        · simp [heq]
        · simp [Pi.single_eq_of_ne' heq]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_apply, Prod.snd_sum,
      Finset.sum_eq_single (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * n))]
    · have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
      simp [stdCoord, stdBasisVec, hdiv]
    · intro k _ hk
      simp only [stdCoord, stdBasisVec, Pi.smul_apply, Prod.smul_snd, smul_eq_mul]
      split_ifs with hmod
      · by_cases heq : (⟨k.1 / 2, by omega⟩ : Fin n) = i
        · simp [heq]
        · simp [Pi.single_eq_of_ne' heq]
      · have hne : (⟨k.1 / 2, by omega⟩ : Fin n) ≠ i := fun heq ↦ hk (Fin.ext (by
          have hv : k.1 / 2 = i.1 := congrArg Fin.val heq
          change k.1 = 2 * i.1 + 1; omega))
        simp [Pi.single_eq_of_ne' hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Coboundary identity
`charTwoCoboundary f (u + v) = charTwoCoboundary f u + charTwoCoboundary f v + f u v`
for any symmetric alternating `ZMod 2`-bilinear map `f`. -/
theorem charTwoCoboundary_add {n : ℕ}
    (f : (Fin n → ZMod 2 × ZMod 2) → (Fin n → ZMod 2 × ZMod 2) → ZMod 2)
    (hf_add_l : ∀ x y z, f (x + y) z = f x z + f y z)
    (hf_add_r : ∀ x y z, f x (y + z) = f x y + f x z)
    (hf_smul_l : ∀ c x y, f (c • x) y = c * f x y)
    (hf_smul_r : ∀ c x y, f x (c • y) = c * f x y)
    (hf_symm : ∀ x y, f x y = f y x) (hf_alt : ∀ x, f x x = 0)
    (u v : Fin n → ZMod 2 × ZMod 2) :
    charTwoCoboundary f (u + v) = charTwoCoboundary f u + charTwoCoboundary f v + f u v := by
  have hsum_l : ∀ (s : Finset (Fin (2 * n))) (g : Fin (2 * n) → Fin n → ZMod 2 × ZMod 2) w,
      f (∑ k ∈ s, g k) w = ∑ k ∈ s, f (g k) w := by
    intro s g w; induction s using Finset.cons_induction with
    | empty => simpa using hf_smul_l 0 0 w
    | cons a s _ ih => rw [Finset.sum_cons, hf_add_l, ih, Finset.sum_cons]
  have hsum_r : ∀ (s : Finset (Fin (2 * n))) w (g : Fin (2 * n) → Fin n → ZMod 2 × ZMod 2),
      f w (∑ k ∈ s, g k) = ∑ k ∈ s, f w (g k) := by
    intro s w g; induction s using Finset.cons_induction with
    | empty => simpa using hf_smul_r 0 w 0
    | cons a s _ ih => rw [Finset.sum_cons, hf_add_r, ih, Finset.sum_cons]
  have hf_uv : f u v = ∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
        stdCoord u p * stdCoord v q * f (stdBasisVec p) (stdBasisVec q) := by
    conv_lhs => rw [← sum_stdCoord_smul_stdBasisVec u, ← sum_stdCoord_smul_stdBasisVec v]
    rw [hsum_l]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hsum_r]; exact Finset.sum_congr rfl fun q _ ↦ by rw [hf_smul_l, hf_smul_r]; ring
  have hsplit : (∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
        stdCoord u p * stdCoord v q * f (stdBasisVec p) (stdBasisVec q)) =
      ∑ p : Fin (2 * n), ∑ q ∈ Finset.univ.filter (p < ·),
        (stdCoord u p * stdCoord v q + stdCoord v p * stdCoord u q) *
          f (stdBasisVec p) (stdBasisVec q) := by
    have h1 : (∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
          stdCoord u p * stdCoord v q * f (stdBasisVec p) (stdBasisVec q)) =
        (∑ p : Fin (2 * n), ∑ q ∈ Finset.univ.filter (p < ·),
          stdCoord u p * stdCoord v q * f (stdBasisVec p) (stdBasisVec q)) +
        (∑ p : Fin (2 * n), ∑ q ∈ Finset.univ.filter (· < p),
          stdCoord u p * stdCoord v q * f (stdBasisVec p) (stdBasisVec q)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · simp [hf_alt]
      · simp [hgt, not_lt.mpr hgt.le]
    have h2 : (∑ p : Fin (2 * n), ∑ q ∈ Finset.univ.filter (· < p),
          stdCoord u p * stdCoord v q * f (stdBasisVec p) (stdBasisVec q)) =
        ∑ p : Fin (2 * n), ∑ q ∈ Finset.univ.filter (p < ·),
          stdCoord v p * stdCoord u q * f (stdBasisVec p) (stdBasisVec q) := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> [exact (by rw [hf_symm (stdBasisVec q) (stdBasisVec p)]; ring); rfl]
    rw [h1, h2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hf_uv, hsplit]; simp only [charTwoCoboundary, stdCoord_add]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Eichler--Siegel involutive orthogonal transvection `x ↦ x + B(a, x) • b + B(b, x) • a`
associated to an orthogonal pair `(a, b)` with `stdSympBilin 2 n a b = 0`. -/
def eichlerTransvection {n : ℕ} {a b : Fin n → ZMod 2 × ZMod 2}
    (hab : stdSympBilin 2 n a b = 0) :
    (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2) :=
  let φ : (Fin n → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2) :=
    { toFun := fun x ↦ x + stdSympBilin 2 n a x • b + stdSympBilin 2 n b x • a
      map_add' := fun x y ↦ by simp only [map_add, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have hba : stdSympBilin 2 n b a = 0 := by rw [stdSympBilin_symm_two, hab]
  have hinv : ∀ x, φ (φ x) = x := fun x ↦ by
    have h1 : stdSympBilin 2 n a (φ x) = stdSympBilin 2 n a x := by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul,
        (isAlt_stdSympBilin 2 n).self_eq_zero, hab, mul_zero, add_zero]
    have h2 : stdSympBilin 2 n b (φ x) = stdSympBilin 2 n b x := by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul,
        (isAlt_stdSympBilin 2 n).self_eq_zero, hba, mul_zero, add_zero]
    change φ x + stdSympBilin 2 n a (φ x) • b + stdSympBilin 2 n b (φ x) • a = x
    rw [h1, h2]
    ext k
    · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Prod.fst_add, Pi.smul_apply,
        Prod.smul_fst, smul_eq_mul]
      calc (x k).1 + stdSympBilin 2 n a x * (b k).1 + stdSympBilin 2 n b x * (a k).1 +
            stdSympBilin 2 n a x * (b k).1 + stdSympBilin 2 n b x * (a k).1
          = (x k).1 + ((stdSympBilin 2 n a x + stdSympBilin 2 n a x) * (b k).1 +
            (stdSympBilin 2 n b x + stdSympBilin 2 n b x) * (a k).1) := by ring
        _ = (x k).1 := by simp [CharTwo.add_self_eq_zero]
    · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Prod.snd_add, Pi.smul_apply,
        Prod.smul_snd, smul_eq_mul]
      calc (x k).2 + stdSympBilin 2 n a x * (b k).2 + stdSympBilin 2 n b x * (a k).2 +
            stdSympBilin 2 n a x * (b k).2 + stdSympBilin 2 n b x * (a k).2
          = (x k).2 + ((stdSympBilin 2 n a x + stdSympBilin 2 n a x) * (b k).2 +
            (stdSympBilin 2 n b x + stdSympBilin 2 n b x) * (a k).2) := by ring
        _ = (x k).2 := by simp [CharTwo.add_self_eq_zero]
  LinearEquiv.ofLinearMap φ φ (LinearMap.ext hinv) (LinearMap.ext hinv)

@[simp] theorem eichlerTransvection_apply {n : ℕ} {a b : Fin n → ZMod 2 × ZMod 2}
    (hab : stdSympBilin 2 n a b = 0) (x : Fin n → ZMod 2 × ZMod 2) :
    eichlerTransvection hab x = x + stdSympBilin 2 n a x • b + stdSympBilin 2 n b x • a := rfl

private lemma eichlerTransvection_preserves_B {n : ℕ} {a b : Fin n → ZMod 2 × ZMod 2}
    (hab : stdSympBilin 2 n a b = 0) (x y : Fin n → ZMod 2 × ZMod 2) :
    stdSympBilin 2 n (eichlerTransvection hab x) (eichlerTransvection hab y) =
      stdSympBilin 2 n x y := by
  have hba : stdSympBilin 2 n b a = 0 := by rw [stdSympBilin_symm_two, hab]
  simp only [eichlerTransvection_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, (isAlt_stdSympBilin 2 n).self_eq_zero, hab, hba,
    mul_zero, add_zero]
  rw [stdSympBilin_symm_two x a, stdSympBilin_symm_two x b]
  have h2 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
  linear_combination
    stdSympBilin 2 n a x * stdSympBilin 2 n b y * h2 +
    stdSympBilin 2 n b x * stdSympBilin 2 n a y * h2

private lemma eichlerTransvection_preserves_Q {n : ℕ}
    (Q : (Fin n → ZMod 2 × ZMod 2) → ZMod 2)
    (hQ_add : ∀ x y, Q (x + y) = Q x + Q y + stdSympBilin 2 n x y)
    (hQ_smul : ∀ (c : ZMod 2) x, Q (c • x) = c * Q x)
    {a b : Fin n → ZMod 2 × ZMod 2} (ha : Q a = 0) (hb : Q b = 0)
    (hab : stdSympBilin 2 n a b = 0) (x : Fin n → ZMod 2 × ZMod 2) :
    Q (eichlerTransvection hab x) = Q x := by
  have hba : stdSympBilin 2 n b a = 0 := by rw [stdSympBilin_symm_two, hab]
  simp only [eichlerTransvection_apply, hQ_add, hQ_smul, ha, hb, mul_zero, add_zero,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hba]
  rw [stdSympBilin_symm_two x b, stdSympBilin_symm_two x a]
  have h2 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
  linear_combination stdSympBilin 2 n a x * stdSympBilin 2 n b x * h2

/-- Any anisotropic symplectic transvection `t_v` (`Q v = 1`) preserves `Q`. -/
theorem transvection_preserves_Q_general {n : ℕ}
    (Q : (Fin n → ZMod 2 × ZMod 2) → ZMod 2)
    (hQ_add : ∀ x y, Q (x + y) = Q x + Q y + stdSympBilin 2 n x y)
    (hQ_smul : ∀ (c : ZMod 2) x, Q (c • x) = c * Q x)
    {v : Fin n → ZMod 2 × ZMod 2} (hv : Q v = 1) (x : Fin n → ZMod 2 × ZMod 2) :
    Q ((isAlt_stdSympBilin 2 n).symplecticTransvection v 1 x) = Q x := by
  have hsq : ∀ z : ZMod 2, z * z = z := by decide
  simp only [LinearMap.BilinForm.symplecticTransvection_apply, one_mul, hQ_add, hQ_smul, hv,
    mul_one, map_smul, smul_eq_mul, stdSympBilin_symm_two x v, hsq]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Universal Witt transitivity on single nonzero vectors for any characteristic-`2` quadratic form
polarizing to `stdSympBilin 2 n`: every `u, w ≠ 0` with `Q u = Q w` are mapped to one another by at
most two anisotropic transvections or a single Eichler transvection. -/
theorem exists_quadIso_apply_eq {n : ℕ}
    (Q : (Fin n → ZMod 2 × ZMod 2) → ZMod 2)
    (hQ_add : ∀ x y, Q (x + y) = Q x + Q y + stdSympBilin 2 n x y)
    (hQ_smul : ∀ (c : ZMod 2) x, Q (c • x) = c * Q x)
    {u w : Fin n → ZMod 2 × ZMod 2} (hu : u ≠ 0) (hw : w ≠ 0) (hQ : Q u = Q w) :
    ∃ T : (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2),
      (∀ x y, stdSympBilin 2 n (T x) (T y) = stdSympBilin 2 n x y) ∧
      (∀ x, Q (T x) = Q x) ∧ T u = w := by
  have htv : ∀ (v : Fin n → ZMod 2 × ZMod 2), Q v = 1 →
      (∀ x y, stdSympBilin 2 n ((isAlt_stdSympBilin 2 n).symplecticTransvection v 1 x)
          ((isAlt_stdSympBilin 2 n).symplecticTransvection v 1 y) = stdSympBilin 2 n x y) ∧
      (∀ x, Q ((isAlt_stdSympBilin 2 n).symplecticTransvection v 1 x) = Q x) := fun v hv ↦
    ⟨fun x y ↦ LinearMap.BilinForm.mem_isometryGroup_iff.mp
        (LinearMap.BilinForm.symplecticTransvection_mem_isometryGroup
          (isAlt_stdSympBilin 2 n) v 1) x y,
      transvection_preserves_Q_general Q hQ_add hQ_smul hv⟩
  have hadd2 : ∀ x y : Fin n → ZMod 2 × ZMod 2, x + (x + y) = y := fun x y ↦ by
    ext k <;> [simp only [Pi.add_apply, Prod.fst_add]; simp only [Pi.add_apply, Prod.snd_add]] <;>
    · rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  by_cases huw : u = w
  · exact ⟨LinearEquiv.refl _ _, fun _ _ ↦ rfl, fun _ ↦ rfl, huw⟩
  rcases zmod_two_eq_zero_or_one (stdSympBilin 2 n u w) with hB0 | hB1
  · obtain ⟨x, hx⟩ := exists_stdSympBilin_fin_eq (linearIndependent_pair_zmodTwo hu hw huw) ![1, 1]
    have hxu : stdSympBilin 2 n x u = 1 := hx 0
    have hxw : stdSympBilin 2 n x w = 1 := hx 1
    rcases zmod_two_eq_zero_or_one (Q x) with hxQ0 | hxQ1
    · have hQd : Q (u + w) = 0 := by rw [hQ_add, hQ, hB0, CharTwo.add_self_eq_zero, zero_add]
      have hBxd : stdSympBilin 2 n x (u + w) = 0 := by
        rw [map_add, hxu, hxw, CharTwo.add_self_eq_zero]
      have hBdu : stdSympBilin 2 n (u + w) u = 0 := by
        rw [map_add, LinearMap.add_apply, (isAlt_stdSympBilin 2 n).self_eq_zero, zero_add,
          stdSympBilin_symm_two w u, hB0]
      refine ⟨eichlerTransvection hBxd, eichlerTransvection_preserves_B hBxd,
        eichlerTransvection_preserves_Q Q hQ_add hQ_smul hxQ0 hQd hBxd, ?_⟩
      simp only [eichlerTransvection_apply, hxu, hBdu, one_smul, zero_smul, add_zero]
      exact hadd2 u w
    · let T₁ := (isAlt_stdSympBilin 2 n).symplecticTransvection x 1
      have hT₁ := htv x hxQ1
      have hu₁ : T₁ u = u + x := by
        simp [T₁, LinearMap.BilinForm.symplecticTransvection_apply, hxu]
      have hB₁ : stdSympBilin 2 n (u + x) w = 1 := by
        rw [map_add, LinearMap.add_apply, hB0, hxw, zero_add]
      have hQv : Q (u + x + w) = 1 := by
        rw [hQ_add, hB₁, ← hu₁, hT₁.2, hQ, CharTwo.add_self_eq_zero, zero_add]
      let T₂ := (isAlt_stdSympBilin 2 n).symplecticTransvection (u + x + w) 1
      have hT₂ := htv (u + x + w) hQv
      have hBv : stdSympBilin 2 n (u + x + w) (u + x) = 1 := by
        have := LinearMap.map_add (stdSympBilin 2 n) (u + x) w
        have hstep := LinearMap.congr_fun this (u + x)
        rw [LinearMap.add_apply, (isAlt_stdSympBilin 2 n).self_eq_zero, zero_add,
          stdSympBilin_symm_two w (u + x), hB₁] at hstep
        exact hstep
      refine ⟨T₁.trans T₂, fun a b ↦ by rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
          hT₂.1, hT₁.1], fun a ↦ by rw [LinearEquiv.trans_apply, hT₂.2, hT₁.2], ?_⟩
      rw [LinearEquiv.trans_apply, hu₁]
      simp only [T₂, LinearMap.BilinForm.symplecticTransvection_apply, hBv, mul_one, one_smul]
      exact hadd2 (u + x) w
  · have hQv : Q (u + w) = 1 := by rw [hQ_add, hQ, hB1, CharTwo.add_self_eq_zero, zero_add]
    have hBv : stdSympBilin 2 n (u + w) u = 1 := by
      rw [map_add, LinearMap.add_apply, (isAlt_stdSympBilin 2 n).self_eq_zero, zero_add,
        stdSympBilin_symm_two w u, hB1]
    refine ⟨(isAlt_stdSympBilin 2 n).symplecticTransvection (u + w) 1,
      (htv (u + w) hQv).1, (htv (u + w) hQv).2, ?_⟩
    simp only [LinearMap.BilinForm.symplecticTransvection_apply, hBv, mul_one, one_smul]
    exact hadd2 u w

/-- Universal Witt transitivity on isotropic pairs `(u₁, u₂) ↦ (w₁, w₂)` with equal symplectic
pairing for any characteristic-`2` quadratic form polarizing to `stdSympBilin 2 n`. -/
theorem exists_quadIso_isotropic_pair_eq {n : ℕ}
    (Q : (Fin n → ZMod 2 × ZMod 2) → ZMod 2)
    (hQ_add : ∀ x y, Q (x + y) = Q x + Q y + stdSympBilin 2 n x y)
    (hQ_smul : ∀ (c : ZMod 2) x, Q (c • x) = c * Q x)
    {u₁ u₂ w₁ w₂ : Fin n → ZMod 2 × ZMod 2}
    (hu₁Q : Q u₁ = 0) (hu₂Q : Q u₂ = 0) (hw₁Q : Q w₁ = 0) (hw₂Q : Q w₂ = 0)
    (hB : stdSympBilin 2 n u₁ u₂ = stdSympBilin 2 n w₁ w₂)
    (hliu : LinearIndependent (ZMod 2) ![u₁, u₂])
    (hliw : LinearIndependent (ZMod 2) ![w₁, w₂]) :
    ∃ T : (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2),
      (∀ x y, stdSympBilin 2 n (T x) (T y) = stdSympBilin 2 n x y) ∧
      (∀ x, Q (T x) = Q x) ∧ T u₁ = w₁ ∧ T u₂ = w₂ := by
  have hu₁ : u₁ ≠ 0 := by simpa using hliu.ne_zero 0
  have hw₁ : w₁ ≠ 0 := by simpa using hliw.ne_zero 0
  obtain ⟨T₁, hT₁B, hT₁Q, hT₁u₁⟩ :=
    exists_quadIso_apply_eq Q hQ_add hQ_smul hu₁ hw₁ (hu₁Q.trans hw₁Q.symm)
  let v₂ := T₁ u₂
  have hv₂Q : Q v₂ = 0 := by rw [hT₁Q, hu₂Q]
  have hBv : stdSympBilin 2 n w₁ v₂ = stdSympBilin 2 n w₁ w₂ := by
    calc stdSympBilin 2 n w₁ v₂ = stdSympBilin 2 n (T₁ u₁) (T₁ u₂) := by rw [hT₁u₁]
      _ = stdSympBilin 2 n u₁ u₂ := hT₁B u₁ u₂
      _ = stdSympBilin 2 n w₁ w₂ := hB
  have hliv : LinearIndependent (ZMod 2) ![w₁, v₂] := by
    have hcomp : (![w₁, v₂] : Fin 2 → _) = T₁.toLinearMap ∘ ![u₁, u₂] := by
      ext i : 1; fin_cases i <;> [exact hT₁u₁.symm; rfl]
    rw [hcomp]; exact hliu.map' T₁.toLinearMap T₁.ker
  suffices hstab : ∃ S : (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2),
      (∀ x y, stdSympBilin 2 n (S x) (S y) = stdSympBilin 2 n x y) ∧
      (∀ x, Q (S x) = Q x) ∧ S w₁ = w₁ ∧ S v₂ = w₂ by
    obtain ⟨S, hSB, hSQ, hSw₁, hSv₂⟩ := hstab
    refine ⟨T₁.trans S, fun x y ↦ by rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        hSB, hT₁B], fun x ↦ by rw [LinearEquiv.trans_apply, hSQ, hT₁Q], ?_, ?_⟩
    · rw [LinearEquiv.trans_apply, hT₁u₁, hSw₁]
    · rw [LinearEquiv.trans_apply]; exact hSv₂
  have hadd2 : ∀ x y : Fin n → ZMod 2 × ZMod 2, x + (x + y) = y := fun x y ↦ by
    ext k <;> [simp only [Pi.add_apply, Prod.fst_add]; simp only [Pi.add_apply, Prod.snd_add]] <;>
    · rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have htv : ∀ (v : Fin n → ZMod 2 × ZMod 2), Q v = 1 →
      (∀ x y, stdSympBilin 2 n ((isAlt_stdSympBilin 2 n).symplecticTransvection v 1 x)
          ((isAlt_stdSympBilin 2 n).symplecticTransvection v 1 y) = stdSympBilin 2 n x y) ∧
      (∀ x, Q ((isAlt_stdSympBilin 2 n).symplecticTransvection v 1 x) = Q x) := fun v hv ↦
    ⟨fun x y ↦ LinearMap.BilinForm.mem_isometryGroup_iff.mp
        (LinearMap.BilinForm.symplecticTransvection_mem_isometryGroup
          (isAlt_stdSympBilin 2 n) v 1) x y,
      transvection_preserves_Q_general Q hQ_add hQ_smul hv⟩
  by_cases hvw : v₂ = w₂
  · exact ⟨LinearEquiv.refl _ _, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl, hvw⟩
  rcases zmod_two_eq_zero_or_one (stdSympBilin 2 n v₂ w₂) with hBvw0 | hBvw1
  · have hQd : Q (v₂ + w₂) = 0 := by rw [hQ_add, hv₂Q, hw₂Q, hBvw0]; decide
    have hBw₁d : stdSympBilin 2 n w₁ (v₂ + w₂) = 0 := by
      rw [map_add, hBv, CharTwo.add_self_eq_zero]
    have hBdv₂ : stdSympBilin 2 n (v₂ + w₂) v₂ = 0 := by
      rw [map_add, LinearMap.add_apply, (isAlt_stdSympBilin 2 n).self_eq_zero, zero_add,
        stdSympBilin_symm_two w₂ v₂, hBvw0]
    rcases zmod_two_eq_zero_or_one (stdSympBilin 2 n w₁ v₂) with hBw₁0 | hBw₁1
    · have hBw₁w₂0 : stdSympBilin 2 n w₁ w₂ = 0 := hBv.symm.trans hBw₁0
      have hx_ex : ∃ x : Fin n → ZMod 2 × ZMod 2,
          stdSympBilin 2 n x w₁ = 0 ∧ stdSympBilin 2 n x v₂ = 1 ∧ stdSympBilin 2 n x w₂ = 1 := by
        by_cases hdep : w₂ = v₂ + w₁
        · obtain ⟨x, hx⟩ := exists_stdSympBilin_fin_eq hliv ![0, 1]
          have hx0 : stdSympBilin 2 n x w₁ = 0 := hx 0
          have hx1 : stdSympBilin 2 n x v₂ = 1 := hx 1
          exact ⟨x, hx0, hx1, by rw [hdep, map_add, hx1, hx0, add_zero]⟩
        · have hli3 : LinearIndependent (ZMod 2) ![w₁, v₂, w₂] := by
            rw [Fintype.linearIndependent_iff]; intro g hg
            have hs : g 0 • w₁ + g 1 • v₂ + g 2 • w₂ = 0 := by
              simpa [Fin.sum_univ_three, add_assoc] using hg
            rcases zmod_two_eq_zero_or_one (g 2) with h2 | h2
            · simp only [h2, zero_smul, add_zero] at hs
              have h01 := Fintype.linearIndependent_iff.mp hliv ![g 0, g 1] (by
                simpa [Fin.sum_univ_two] using hs)
              intro i; fin_cases i
              · exact h01 0
              · exact h01 1
              · exact h2
            · rcases zmod_two_eq_zero_or_one (g 0) with h0 | h0 <;>
                rcases zmod_two_eq_zero_or_one (g 1) with h1 | h1
              · exfalso
                have hw₂0 : w₂ = 0 := by
                  simpa only [h0, h1, h2, zero_smul, one_smul, zero_add] using hs
                exact absurd hw₂0 (by simpa using hliw.ne_zero 1)
              · simp only [h0, h1, h2, zero_smul, one_smul, zero_add] at hs
                exact absurd (by
                  ext k <;> [have hk := congrArg (fun f ↦ (f k).1) hs;
                    have hk := congrArg (fun f ↦ (f k).2) hs] <;>
                  exact CharTwo.add_eq_zero.mp hk) hvw
              · simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hs
                have heq : w₁ = w₂ := by
                  ext k <;> [have hk := congrArg (fun f ↦ (f k).1) hs;
                    have hk := congrArg (fun f ↦ (f k).2) hs] <;>
                  exact CharTwo.add_eq_zero.mp hk
                exact absurd heq (by simpa using hliw.injective.ne (by decide : (0 : Fin 2) ≠ 1))
              · simp only [h0, h1, h2, one_smul] at hs
                exact absurd (by
                  ext k <;> [have hk := congrArg (fun f ↦ (f k).1) hs;
                    have hk := congrArg (fun f ↦ (f k).2) hs] <;>
                  · simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Pi.zero_apply,
                      Prod.fst_zero, Prod.snd_zero] at hk
                    have hk' : _ = _ := CharTwo.add_eq_zero.mp hk
                    exact hk'.symm.trans (add_comm _ _)) hdep
          obtain ⟨x, hx⟩ := exists_stdSympBilin_fin_eq hli3 ![0, 1, 1]
          exact ⟨x, hx 0, hx 1, hx 2⟩
      obtain ⟨x, hxw₁, hxv₂, hxw₂⟩ := hx_ex
      rcases zmod_two_eq_zero_or_one (Q x) with hxQ0 | hxQ1
      · have hBxd : stdSympBilin 2 n x (v₂ + w₂) = 0 := by
          rw [map_add, hxv₂, hxw₂, CharTwo.add_self_eq_zero]
        have hBdw₁ : stdSympBilin 2 n (v₂ + w₂) w₁ = 0 := by rw [stdSympBilin_symm_two, hBw₁d]
        refine ⟨eichlerTransvection hBxd, eichlerTransvection_preserves_B hBxd,
          eichlerTransvection_preserves_Q Q hQ_add hQ_smul hxQ0 hQd hBxd, ?_, ?_⟩
        · rw [eichlerTransvection_apply, hxw₁, hBdw₁, zero_smul, zero_smul, add_zero, add_zero]
        · simp only [eichlerTransvection_apply, hxv₂, hBdv₂, one_smul, zero_smul, add_zero]
          exact hadd2 v₂ w₂
      · let S₁ := (isAlt_stdSympBilin 2 n).symplecticTransvection x 1
        have hS₁ := htv x hxQ1
        have hS₁w₁ : S₁ w₁ = w₁ := by
          simp [S₁, LinearMap.BilinForm.symplecticTransvection_apply, hxw₁]
        have hS₁v₂ : S₁ v₂ = v₂ + x := by
          simp [S₁, LinearMap.BilinForm.symplecticTransvection_apply, hxv₂]
        have hB₁ : stdSympBilin 2 n (v₂ + x) w₂ = 1 := by
          rw [map_add, LinearMap.add_apply, hBvw0, hxw₂, zero_add]
        have hQv : Q (v₂ + x + w₂) = 1 := by
          rw [hQ_add, hB₁, ← hS₁v₂, hS₁.2, hv₂Q, hw₂Q]; decide
        let S₂ := (isAlt_stdSympBilin 2 n).symplecticTransvection (v₂ + x + w₂) 1
        have hS₂ := htv (v₂ + x + w₂) hQv
        have hBvw₁ : stdSympBilin 2 n (v₂ + x + w₂) w₁ = 0 := by
          have := LinearMap.congr_fun (LinearMap.map_add (stdSympBilin 2 n) (v₂ + x) w₂) w₁
          have h1 := LinearMap.congr_fun (LinearMap.map_add (stdSympBilin 2 n) v₂ x) w₁
          rw [LinearMap.add_apply, h1, LinearMap.add_apply, stdSympBilin_symm_two v₂ w₁, hBw₁0,
            hxw₁, stdSympBilin_symm_two w₂ w₁, hBw₁w₂0] at this
          simpa using this
        have hBvv : stdSympBilin 2 n (v₂ + x + w₂) (v₂ + x) = 1 := by
          have := LinearMap.congr_fun (LinearMap.map_add (stdSympBilin 2 n) (v₂ + x) w₂) (v₂ + x)
          rw [LinearMap.add_apply, (isAlt_stdSympBilin 2 n).self_eq_zero, zero_add,
            stdSympBilin_symm_two w₂ (v₂ + x), hB₁] at this
          exact this
        refine ⟨S₁.trans S₂, fun a b ↦ by rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
            hS₂.1, hS₁.1], fun a ↦ by rw [LinearEquiv.trans_apply, hS₂.2, hS₁.2], ?_, ?_⟩
        · rw [LinearEquiv.trans_apply, hS₁w₁]
          rw [LinearMap.BilinForm.symplecticTransvection_apply, hBvw₁, mul_zero, zero_smul,
            add_zero]
        · rw [LinearEquiv.trans_apply, hS₁v₂]
          simp only [S₂, LinearMap.BilinForm.symplecticTransvection_apply, hBvv, mul_one, one_smul]
          exact hadd2 (v₂ + x) w₂
    · have hBdw₁ : stdSympBilin 2 n (v₂ + w₂) w₁ = 0 := by rw [stdSympBilin_symm_two, hBw₁d]
      refine ⟨eichlerTransvection hBw₁d, eichlerTransvection_preserves_B hBw₁d,
        eichlerTransvection_preserves_Q Q hQ_add hQ_smul hw₁Q hQd hBw₁d, ?_, ?_⟩
      · rw [eichlerTransvection_apply, (isAlt_stdSympBilin 2 n).self_eq_zero, hBdw₁,
          zero_smul, zero_smul, add_zero, add_zero]
      · simp only [eichlerTransvection_apply, hBw₁1, hBdv₂, one_smul, zero_smul, add_zero]
        exact hadd2 v₂ w₂
  · have hQv : Q (v₂ + w₂) = 1 := by rw [hQ_add, hv₂Q, hw₂Q, hBvw1]; decide
    have hBvw₁ : stdSympBilin 2 n (v₂ + w₂) w₁ = 0 := by
      have := LinearMap.congr_fun (LinearMap.map_add (stdSympBilin 2 n) v₂ w₂) w₁
      rw [LinearMap.add_apply, stdSympBilin_symm_two v₂ w₁, stdSympBilin_symm_two w₂ w₁, hBv,
        CharTwo.add_self_eq_zero] at this
      exact this
    have hBvv : stdSympBilin 2 n (v₂ + w₂) v₂ = 1 := by
      have := LinearMap.congr_fun (LinearMap.map_add (stdSympBilin 2 n) v₂ w₂) v₂
      rw [LinearMap.add_apply, (isAlt_stdSympBilin 2 n).self_eq_zero, zero_add,
        stdSympBilin_symm_two w₂ v₂, hBvw1] at this
      exact this
    refine ⟨(isAlt_stdSympBilin 2 n).symplecticTransvection (v₂ + w₂) 1,
      (htv (v₂ + w₂) hQv).1, (htv (v₂ + w₂) hQv).2, ?_, ?_⟩
    · rw [LinearMap.BilinForm.symplecticTransvection_apply, hBvw₁, mul_zero, zero_smul, add_zero]
    · simp only [LinearMap.BilinForm.symplecticTransvection_apply, hBvv, mul_one, one_smul]
      exact hadd2 v₂ w₂

end CharTwoUniversal

/-! ### Characteristic-`2` quadratic isometry lifts and transitivity on `ExtraspecialPlus 2 n` -/

namespace ExtraspecialPlus

section CharTwo

variable {n : ℕ}

/-- Difference bilinear form `symplecticCocycle 2 n (T u) (T v) - symplecticCocycle 2 n u v`. -/
def plusTwoDiff (T : (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2))
    (u v : Fin n → ZMod 2 × ZMod 2) : ZMod 2 :=
  symplecticCocycle 2 n (T u) (T v) - symplecticCocycle 2 n u v

/-- Any linear equivalence `T` on `Fin n → ZMod 2 × ZMod 2` preserving `stdSympBilin 2 n` and
`u ↦ symplecticCocycle 2 n u u` lifts to a central-fixing automorphism of `ExtraspecialPlus 2 n`. -/
def liftTwoIso (T : (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2))
    (hB : ∀ u v, stdSympBilin 2 n (T u) (T v) = stdSympBilin 2 n u v)
    (hQ : ∀ u, symplecticCocycle 2 n (T u) (T u) = symplecticCocycle 2 n u u) :
    MulAut (ExtraspecialPlus 2 n) where
  toFun g := ⟨T g.vec, g.z + charTwoCoboundary (plusTwoDiff T) g.vec⟩
  invFun g := ⟨T.symm g.vec, g.z - charTwoCoboundary (plusTwoDiff T) (T.symm g.vec)⟩
  left_inv g := by
    ext : 1
    · exact T.symm_apply_apply g.vec
    · change g.z + charTwoCoboundary (plusTwoDiff T) g.vec -
        charTwoCoboundary (plusTwoDiff T) (T.symm (T g.vec)) = g.z
      rw [T.symm_apply_apply]; ring
  right_inv g := by
    ext : 1
    · exact T.apply_symm_apply g.vec
    · change g.z - charTwoCoboundary (plusTwoDiff T) (T.symm g.vec) +
        charTwoCoboundary (plusTwoDiff T) (T.symm g.vec) = g.z
      ring
  map_mul' a b := by
    ext : 1
    · exact map_add T a.vec b.vec
    · have hadd := charTwoCoboundary_add (plusTwoDiff T)
        (fun x y z ↦ by simp only [plusTwoDiff, map_add, symplecticCocycle_add_left]; ring)
        (fun x y z ↦ by simp only [plusTwoDiff, map_add, symplecticCocycle_add_right]; ring)
        (fun c x y ↦ by simp only [plusTwoDiff, map_smul, symplecticCocycle_smul_left]; ring)
        (fun c x y ↦ by simp only [plusTwoDiff, map_smul, symplecticCocycle_smul_right]; ring)
        (fun x y ↦ by
          have h := hB x y; simp only [stdSympBilin_def] at h
          simp only [plusTwoDiff]; linear_combination h)
        (fun x ↦ by simp [plusTwoDiff, hQ]) a.vec b.vec
      change a.z + b.z + symplecticCocycle 2 n a.vec b.vec +
          charTwoCoboundary (plusTwoDiff T) (a.vec + b.vec) =
        a.z + charTwoCoboundary (plusTwoDiff T) a.vec +
          (b.z + charTwoCoboundary (plusTwoDiff T) b.vec) +
          symplecticCocycle 2 n (T a.vec) (T b.vec)
      rw [hadd]; simp only [plusTwoDiff]; ring

@[simp, grind =] theorem liftTwoIso_vec
    (T : (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2))
    (hB : ∀ u v, stdSympBilin 2 n (T u) (T v) = stdSympBilin 2 n u v)
    (hQ : ∀ u, symplecticCocycle 2 n (T u) (T u) = symplecticCocycle 2 n u u)
    (g : ExtraspecialPlus 2 n) : (liftTwoIso T hB hQ g).vec = T g.vec := rfl

@[simp] theorem liftTwoIso_centralGen
    (T : (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2))
    (hB : ∀ u v, stdSympBilin 2 n (T u) (T v) = stdSympBilin 2 n u v)
    (hQ : ∀ u, symplecticCocycle 2 n (T u) (T u) = symplecticCocycle 2 n u u) :
    liftTwoIso T hB hQ (centralGen 2 n) = centralGen 2 n := by ext : 1 <;> simp [liftTwoIso]

private lemma plusQ_add (x y : Fin n → ZMod 2 × ZMod 2) :
    symplecticCocycle 2 n (x + y) (x + y) =
      symplecticCocycle 2 n x x + symplecticCocycle 2 n y y + stdSympBilin 2 n x y := by
  simp only [symplecticCocycle_add_left, symplecticCocycle_add_right, stdSympBilin_def,
    sub_eq_add_neg, CharTwo.neg_eq]; ring

private lemma plusQ_smul (c : ZMod 2) (x : Fin n → ZMod 2 × ZMod 2) :
    symplecticCocycle 2 n (c • x) (c • x) = c * symplecticCocycle 2 n x x := by
  have hsq : c * c = c := by revert c; decide
  rw [symplecticCocycle_smul_left, symplecticCocycle_smul_right, ← mul_assoc, hsq]

/-- Anisotropic symplectic transvection preserves the plus-type quadratic form. -/
theorem transvection_preserves_plusQ {v : Fin n → ZMod 2 × ZMod 2}
    (hv : symplecticCocycle 2 n v v = 1) (x : Fin n → ZMod 2 × ZMod 2) :
    symplecticCocycle 2 n ((isAlt_stdSympBilin 2 n).symplecticTransvection v 1 x)
      ((isAlt_stdSympBilin 2 n).symplecticTransvection v 1 x) = symplecticCocycle 2 n x x :=
  transvection_preserves_Q_general (fun u ↦ symplecticCocycle 2 n u u) plusQ_add plusQ_smul hv x

/-- Explicit anisotropic symplectic transvection automorphism of `ExtraspecialPlus 2 n` along any
vector `v` with `symplecticCocycle 2 n v v = 1`. -/
def transvectionAut {v : Fin n → ZMod 2 × ZMod 2} (hv : symplecticCocycle 2 n v v = 1) :
    MulAut (ExtraspecialPlus 2 n) :=
  liftTwoIso ((isAlt_stdSympBilin 2 n).symplecticTransvection v 1)
    (fun x y ↦ LinearMap.BilinForm.mem_isometryGroup_iff.mp
      (LinearMap.BilinForm.symplecticTransvection_mem_isometryGroup (isAlt_stdSympBilin 2 n) v 1)
      x y)
    (transvection_preserves_plusQ hv)

@[simp, grind =] theorem transvectionAut_vec {v : Fin n → ZMod 2 × ZMod 2}
    (hv : symplecticCocycle 2 n v v = 1) (g : ExtraspecialPlus 2 n) :
    (transvectionAut hv g).vec = g.vec + stdSympBilin 2 n v g.vec • v := by simp [transvectionAut]

@[simp] theorem transvectionAut_centralGen {v : Fin n → ZMod 2 × ZMod 2}
    (hv : symplecticCocycle 2 n v v = 1) :
    transvectionAut hv (centralGen 2 n) = centralGen 2 n := liftTwoIso_centralGen _ _ _

/-- Central-fixing automorphisms of `ExtraspecialPlus 2 n` act transitively on non-central elements
of equal square (quadratic type). -/
theorem exists_mulAut_fix_centralGen_apply_eq_two {g h : ExtraspecialPlus 2 n}
    (hg : g.vec ≠ 0) (hh : h.vec ≠ 0) (hsq : g ^ 2 = h ^ 2) :
    ∃ φ : MulAut (ExtraspecialPlus 2 n), φ (centralGen 2 n) = centralGen 2 n ∧ φ g = h := by
  have hQ : symplecticCocycle 2 n g.vec g.vec = symplecticCocycle 2 n h.vec h.vec := by
    simpa [sq_eq_two] using congrArg ExtraspecialPlus.z hsq
  obtain ⟨T, hTB, hTQ, hTgh⟩ :=
    exists_quadIso_apply_eq (fun u ↦ symplecticCocycle 2 n u u) plusQ_add plusQ_smul hg hh hQ
  let φ₁ := liftTwoIso T hTB hTQ
  obtain ⟨L, hL⟩ := exists_addMonoidHom_apply_eq hh (h.z - (φ₁ g).z)
  refine ⟨φ₁.trans (centralTwist L), by simp [φ₁], ?_⟩
  ext : 1
  · change (φ₁ g).vec = h.vec; simpa [φ₁] using hTgh
  · change (φ₁ g).z + L (φ₁ g).vec = h.z
    rw [show (φ₁ g).vec = h.vec by simpa [φ₁] using hTgh, hL, add_sub_cancel]

/-- Central-fixing automorphisms of `ExtraspecialPlus 2 n` act transitively on pairs of involutions
with equal commutator and linearly independent symplectic projections. -/
theorem exists_mulAut_fix_centralGen_involution_pair_eq_two
    {g₁ g₂ h₁ h₂ : ExtraspecialPlus 2 n}
    (hg₁ : g₁ ^ 2 = 1) (hg₂ : g₂ ^ 2 = 1) (hh₁ : h₁ ^ 2 = 1) (hh₂ : h₂ ^ 2 = 1)
    (hcomm : ⁅g₁, g₂⁆ = ⁅h₁, h₂⁆)
    (hlig : LinearIndependent (ZMod 2) ![g₁.vec, g₂.vec])
    (hlih : LinearIndependent (ZMod 2) ![h₁.vec, h₂.vec]) :
    ∃ φ : MulAut (ExtraspecialPlus 2 n),
      φ (centralGen 2 n) = centralGen 2 n ∧ φ g₁ = h₁ ∧ φ g₂ = h₂ := by
  have hg₁Q : symplecticCocycle 2 n g₁.vec g₁.vec = 0 := by
    simpa [sq_eq_two] using congrArg ExtraspecialPlus.z hg₁
  have hg₂Q : symplecticCocycle 2 n g₂.vec g₂.vec = 0 := by
    simpa [sq_eq_two] using congrArg ExtraspecialPlus.z hg₂
  have hh₁Q : symplecticCocycle 2 n h₁.vec h₁.vec = 0 := by
    simpa [sq_eq_two] using congrArg ExtraspecialPlus.z hh₁
  have hh₂Q : symplecticCocycle 2 n h₂.vec h₂.vec = 0 := by
    simpa [sq_eq_two] using congrArg ExtraspecialPlus.z hh₂
  have hB : stdSympBilin 2 n g₁.vec g₂.vec = stdSympBilin 2 n h₁.vec h₂.vec := by
    simpa using congrArg ExtraspecialPlus.z hcomm
  obtain ⟨T, hTB, hTQ, hT₁, hT₂⟩ := exists_quadIso_isotropic_pair_eq
    (fun u ↦ symplecticCocycle 2 n u u) plusQ_add plusQ_smul hg₁Q hg₂Q hh₁Q hh₂Q hB hlig hlih
  let φ₁ := liftTwoIso T hTB hTQ
  obtain ⟨L, hL₁, hL₂⟩ := exists_addMonoidHom_pair_eq hlih (h₁.z - (φ₁ g₁).z) (h₂.z - (φ₁ g₂).z)
  refine ⟨φ₁.trans (centralTwist L), by simp [φ₁], ?_, ?_⟩
  · ext : 1
    · change (φ₁ g₁).vec = h₁.vec; simpa [φ₁] using hT₁
    · change (φ₁ g₁).z + L (φ₁ g₁).vec = h₁.z
      rw [show (φ₁ g₁).vec = h₁.vec by simpa [φ₁] using hT₁, hL₁, add_sub_cancel]
  · ext : 1
    · change (φ₁ g₂).vec = h₂.vec; simpa [φ₁] using hT₂
    · change (φ₁ g₂).z + L (φ₁ g₂).vec = h₂.z
      rw [show (φ₁ g₂).vec = h₂.vec by simpa [φ₁] using hT₂, hL₂, add_sub_cancel]

end CharTwo

end ExtraspecialPlus

/-! ### Characteristic-`2` quadratic isometry lifts and transitivity on `ExtraspecialMinusTwo n` -/

namespace ExtraspecialMinusTwo

variable {n : ℕ}

/-- Central linear twist `(u, a) ↦ (u, a + L u)` on `ExtraspecialMinusTwo n`. -/
def centralTwist (L : (Fin n → ZMod 2 × ZMod 2) →+ ZMod 2) :
    MulAut (ExtraspecialMinusTwo n) where
  toFun g := ⟨g.vec, g.z + L g.vec⟩
  invFun g := ⟨g.vec, g.z - L g.vec⟩
  left_inv g := by ext : 1 <;> [rfl; simp]
  right_inv g := by ext : 1 <;> [rfl; simp]
  map_mul' a b := by ext : 1 <;> [rfl; exact (by simp only [mul_vec, mul_z, map_add]; ring)]

@[simp, grind =] theorem centralTwist_vec (L : (Fin n → ZMod 2 × ZMod 2) →+ ZMod 2)
    (g : ExtraspecialMinusTwo n) : (centralTwist L g).vec = g.vec := rfl

@[simp, grind =] theorem centralTwist_z (L : (Fin n → ZMod 2 × ZMod 2) →+ ZMod 2)
    (g : ExtraspecialMinusTwo n) : (centralTwist L g).z = g.z + L g.vec := rfl

@[simp] theorem centralTwist_centralGen (L : (Fin n → ZMod 2 × ZMod 2) →+ ZMod 2) :
    centralTwist L (centralGen n) = centralGen n := by ext : 1 <;> simp [centralTwist]

/-- Difference bilinear form `minusTwoCocycle n (T u) (T v) - minusTwoCocycle n u v`. -/
def minusTwoDiff (T : (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2))
    (u v : Fin n → ZMod 2 × ZMod 2) : ZMod 2 :=
  minusTwoCocycle n (T u) (T v) - minusTwoCocycle n u v

/-- Any linear equivalence `T` preserving `stdSympBilin 2 n` and `u ↦ minusTwoCocycle n u u` lifts
to a central-fixing automorphism of `ExtraspecialMinusTwo n`. -/
def liftTwoIso (T : (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2))
    (hB : ∀ u v, stdSympBilin 2 n (T u) (T v) = stdSympBilin 2 n u v)
    (hQ : ∀ u, minusTwoCocycle n (T u) (T u) = minusTwoCocycle n u u) :
    MulAut (ExtraspecialMinusTwo n) where
  toFun g := ⟨T g.vec, g.z + charTwoCoboundary (minusTwoDiff T) g.vec⟩
  invFun g := ⟨T.symm g.vec, g.z - charTwoCoboundary (minusTwoDiff T) (T.symm g.vec)⟩
  left_inv g := by
    ext : 1
    · exact T.symm_apply_apply g.vec
    · change g.z + charTwoCoboundary (minusTwoDiff T) g.vec -
        charTwoCoboundary (minusTwoDiff T) (T.symm (T g.vec)) = g.z
      rw [T.symm_apply_apply]; ring
  right_inv g := by
    ext : 1
    · exact T.apply_symm_apply g.vec
    · change g.z - charTwoCoboundary (minusTwoDiff T) (T.symm g.vec) +
        charTwoCoboundary (minusTwoDiff T) (T.symm g.vec) = g.z
      ring
  map_mul' a b := by
    ext : 1
    · exact map_add T a.vec b.vec
    · have hadd := charTwoCoboundary_add (minusTwoDiff T)
        (fun x y z ↦ by simp only [minusTwoDiff, map_add, minusTwoCocycle_add_left]; ring)
        (fun x y z ↦ by simp only [minusTwoDiff, map_add, minusTwoCocycle_add_right]; ring)
        (fun c x y ↦ by simp only [minusTwoDiff, map_smul, minusTwoCocycle_smul_left]; ring)
        (fun c x y ↦ by simp only [minusTwoDiff, map_smul, minusTwoCocycle_smul_right]; ring)
        (fun x y ↦ by
          have h := hB x y
          rw [← minusTwoCocycle_sub_swap n (T x) (T y), ← minusTwoCocycle_sub_swap n x y] at h
          simp only [minusTwoDiff]; linear_combination h)
        (fun x ↦ by simp [minusTwoDiff, hQ]) a.vec b.vec
      change a.z + b.z + minusTwoCocycle n a.vec b.vec +
          charTwoCoboundary (minusTwoDiff T) (a.vec + b.vec) =
        a.z + charTwoCoboundary (minusTwoDiff T) a.vec +
          (b.z + charTwoCoboundary (minusTwoDiff T) b.vec) +
          minusTwoCocycle n (T a.vec) (T b.vec)
      rw [hadd]; simp only [minusTwoDiff]; ring

@[simp, grind =] theorem liftTwoIso_vec
    (T : (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2))
    (hB : ∀ u v, stdSympBilin 2 n (T u) (T v) = stdSympBilin 2 n u v)
    (hQ : ∀ u, minusTwoCocycle n (T u) (T u) = minusTwoCocycle n u u)
    (g : ExtraspecialMinusTwo n) : (liftTwoIso T hB hQ g).vec = T g.vec := rfl

@[simp] theorem liftTwoIso_centralGen
    (T : (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2))
    (hB : ∀ u v, stdSympBilin 2 n (T u) (T v) = stdSympBilin 2 n u v)
    (hQ : ∀ u, minusTwoCocycle n (T u) (T u) = minusTwoCocycle n u u) :
    liftTwoIso T hB hQ (centralGen n) = centralGen n := by ext : 1 <;> simp [liftTwoIso]

private lemma minusQ_add (x y : Fin n → ZMod 2 × ZMod 2) :
    minusTwoCocycle n (x + y) (x + y) =
      minusTwoCocycle n x x + minusTwoCocycle n y y + stdSympBilin 2 n x y := by
  rw [← minusTwoCocycle_sub_swap]
  simp only [minusTwoCocycle_add_left, minusTwoCocycle_add_right, sub_eq_add_neg,
    CharTwo.neg_eq]; ring

private lemma minusQ_smul (c : ZMod 2) (x : Fin n → ZMod 2 × ZMod 2) :
    minusTwoCocycle n (c • x) (c • x) = c * minusTwoCocycle n x x := by
  have hsq : c * c = c := by revert c; decide
  rw [minusTwoCocycle_smul_left, minusTwoCocycle_smul_right, ← mul_assoc, hsq]

/-- Anisotropic symplectic transvection preserves the minus-type quadratic form. -/
theorem transvection_preserves_minusQ {v : Fin n → ZMod 2 × ZMod 2}
    (hv : minusTwoCocycle n v v = 1) (x : Fin n → ZMod 2 × ZMod 2) :
    minusTwoCocycle n ((isAlt_stdSympBilin 2 n).symplecticTransvection v 1 x)
      ((isAlt_stdSympBilin 2 n).symplecticTransvection v 1 x) = minusTwoCocycle n x x :=
  transvection_preserves_Q_general (fun u ↦ minusTwoCocycle n u u) minusQ_add minusQ_smul hv x

/-- Explicit anisotropic symplectic transvection automorphism of `ExtraspecialMinusTwo n` along any
vector `v` with `minusTwoCocycle n v v = 1`. -/
def transvectionAut {v : Fin n → ZMod 2 × ZMod 2} (hv : minusTwoCocycle n v v = 1) :
    MulAut (ExtraspecialMinusTwo n) :=
  liftTwoIso ((isAlt_stdSympBilin 2 n).symplecticTransvection v 1)
    (fun x y ↦ LinearMap.BilinForm.mem_isometryGroup_iff.mp
      (LinearMap.BilinForm.symplecticTransvection_mem_isometryGroup (isAlt_stdSympBilin 2 n) v 1)
      x y)
    (transvection_preserves_minusQ hv)

@[simp, grind =] theorem transvectionAut_vec {v : Fin n → ZMod 2 × ZMod 2}
    (hv : minusTwoCocycle n v v = 1) (g : ExtraspecialMinusTwo n) :
    (transvectionAut hv g).vec = g.vec + stdSympBilin 2 n v g.vec • v := by simp [transvectionAut]

@[simp] theorem transvectionAut_centralGen {v : Fin n → ZMod 2 × ZMod 2}
    (hv : minusTwoCocycle n v v = 1) :
    transvectionAut hv (centralGen n) = centralGen n := liftTwoIso_centralGen _ _ _

/-- Central-fixing automorphisms of `ExtraspecialMinusTwo n` act transitively on non-central
elements of equal square (quadratic type). -/
theorem exists_mulAut_fix_centralGen_apply_eq {g h : ExtraspecialMinusTwo n}
    (hg : g.vec ≠ 0) (hh : h.vec ≠ 0) (hsq : g ^ 2 = h ^ 2) :
    ∃ φ : MulAut (ExtraspecialMinusTwo n), φ (centralGen n) = centralGen n ∧ φ g = h := by
  have hQ : minusTwoCocycle n g.vec g.vec = minusTwoCocycle n h.vec h.vec := by
    simpa [sq_eq] using congrArg ExtraspecialMinusTwo.z hsq
  obtain ⟨T, hTB, hTQ, hTgh⟩ :=
    exists_quadIso_apply_eq (fun u ↦ minusTwoCocycle n u u) minusQ_add minusQ_smul hg hh hQ
  let φ₁ := liftTwoIso T hTB hTQ
  obtain ⟨L, hL⟩ := exists_addMonoidHom_apply_eq hh (h.z - (φ₁ g).z)
  refine ⟨φ₁.trans (centralTwist L), by simp [φ₁], ?_⟩
  ext : 1
  · change (φ₁ g).vec = h.vec; simpa [φ₁] using hTgh
  · change (φ₁ g).z + L (φ₁ g).vec = h.z
    rw [show (φ₁ g).vec = h.vec by simpa [φ₁] using hTgh, hL, add_sub_cancel]

/-- Central-fixing automorphisms of `ExtraspecialMinusTwo n` act transitively on pairs of
involutions with equal commutator and linearly independent symplectic projections. -/
theorem exists_mulAut_fix_centralGen_involution_pair_eq
    {g₁ g₂ h₁ h₂ : ExtraspecialMinusTwo n}
    (hg₁ : g₁ ^ 2 = 1) (hg₂ : g₂ ^ 2 = 1) (hh₁ : h₁ ^ 2 = 1) (hh₂ : h₂ ^ 2 = 1)
    (hcomm : ⁅g₁, g₂⁆ = ⁅h₁, h₂⁆)
    (hlig : LinearIndependent (ZMod 2) ![g₁.vec, g₂.vec])
    (hlih : LinearIndependent (ZMod 2) ![h₁.vec, h₂.vec]) :
    ∃ φ : MulAut (ExtraspecialMinusTwo n),
      φ (centralGen n) = centralGen n ∧ φ g₁ = h₁ ∧ φ g₂ = h₂ := by
  have hg₁Q : minusTwoCocycle n g₁.vec g₁.vec = 0 := by
    simpa [sq_eq] using congrArg ExtraspecialMinusTwo.z hg₁
  have hg₂Q : minusTwoCocycle n g₂.vec g₂.vec = 0 := by
    simpa [sq_eq] using congrArg ExtraspecialMinusTwo.z hg₂
  have hh₁Q : minusTwoCocycle n h₁.vec h₁.vec = 0 := by
    simpa [sq_eq] using congrArg ExtraspecialMinusTwo.z hh₁
  have hh₂Q : minusTwoCocycle n h₂.vec h₂.vec = 0 := by
    simpa [sq_eq] using congrArg ExtraspecialMinusTwo.z hh₂
  have hB : stdSympBilin 2 n g₁.vec g₂.vec = stdSympBilin 2 n h₁.vec h₂.vec := by
    simpa using congrArg ExtraspecialMinusTwo.z hcomm
  obtain ⟨T, hTB, hTQ, hT₁, hT₂⟩ := exists_quadIso_isotropic_pair_eq
    (fun u ↦ minusTwoCocycle n u u) minusQ_add minusQ_smul hg₁Q hg₂Q hh₁Q hh₂Q hB hlig hlih
  let φ₁ := liftTwoIso T hTB hTQ
  obtain ⟨L, hL₁, hL₂⟩ := exists_addMonoidHom_pair_eq hlih (h₁.z - (φ₁ g₁).z) (h₂.z - (φ₁ g₂).z)
  refine ⟨φ₁.trans (centralTwist L), by simp [φ₁], ?_, ?_⟩
  · ext : 1
    · change (φ₁ g₁).vec = h₁.vec; simpa [φ₁] using hT₁
    · change (φ₁ g₁).z + L (φ₁ g₁).vec = h₁.z
      rw [show (φ₁ g₁).vec = h₁.vec by simpa [φ₁] using hT₁, hL₁, add_sub_cancel]
  · ext : 1
    · change (φ₁ g₂).vec = h₂.vec; simpa [φ₁] using hT₂
    · change (φ₁ g₂).z + L (φ₁ g₂).vec = h₂.z
      rw [show (φ₁ g₂).vec = h₂.vec by simpa [φ₁] using hT₂, hL₂, add_sub_cancel]

end ExtraspecialMinusTwo

/-! ### Full symplectic transvection lifts and transitivity on `AlmostExtraspecialTwo n` -/

namespace AlmostExtraspecialTwo

variable {n : ℕ}

/-- Central linear twist `(u, a) ↦ (u, a + zmodTwoToFour (L u))` on `AlmostExtraspecialTwo n`,
fixing every central element `⟨0, c⟩`. -/
def centralTwist (L : (Fin n → ZMod 2 × ZMod 2) →+ ZMod 2) :
    MulAut (AlmostExtraspecialTwo n) where
  toFun g := ⟨g.vec, g.z + zmodTwoToFour (L g.vec)⟩
  invFun g := ⟨g.vec, g.z + zmodTwoToFour (L g.vec)⟩
  left_inv g := by
    ext : 1
    · rfl
    · change g.z + zmodTwoToFour (L g.vec) + zmodTwoToFour (L g.vec) = g.z
      rw [show g.z + zmodTwoToFour (L g.vec) + zmodTwoToFour (L g.vec) =
        g.z + 2 * zmodTwoToFour (L g.vec) by ring, two_mul_zmodTwoToFour, add_zero]
  right_inv g := by
    ext : 1
    · rfl
    · change g.z + zmodTwoToFour (L g.vec) + zmodTwoToFour (L g.vec) = g.z
      rw [show g.z + zmodTwoToFour (L g.vec) + zmodTwoToFour (L g.vec) =
        g.z + 2 * zmodTwoToFour (L g.vec) by ring, two_mul_zmodTwoToFour, add_zero]
  map_mul' a b := by
    ext : 1 <;> [rfl; exact (by simp only [mul_vec, mul_z, map_add]; ring)]

@[simp, grind =] theorem centralTwist_vec (L : (Fin n → ZMod 2 × ZMod 2) →+ ZMod 2)
    (g : AlmostExtraspecialTwo n) : (centralTwist L g).vec = g.vec := rfl

@[simp] theorem centralTwist_center (L : (Fin n → ZMod 2 × ZMod 2) →+ ZMod 2) (c : ZMod 4) :
    centralTwist L ⟨0, c⟩ = ⟨0, c⟩ := by ext : 1 <;> simp [centralTwist]

private lemma zmodTwo_val_add_four (a b : ZMod 2) :
    ((a + b).val : ZMod 4) = (a.val : ZMod 4) + (b.val : ZMod 4) + zmodTwoToFour (a * b) := by
  revert a b; decide

/-- Central shift used to lift any symplectic transvection `t_v` (isotropic or anisotropic) to
`MulAut (AlmostExtraspecialTwo n)`. -/
def transvectionShift (v u : Fin n → ZMod 2 × ZMod 2) : ZMod 4 :=
  (if symplecticCocycle 2 n v v = 0 then ((stdSympBilin 2 n v u).val : ZMod 4) else 0) +
    zmodTwoToFour (stdSympBilin 2 n v u * symplecticCocycle 2 n v u)

private lemma transvection_involutive (v u : Fin n → ZMod 2 × ZMod 2) :
    u + stdSympBilin 2 n v u • v +
      stdSympBilin 2 n v (u + stdSympBilin 2 n v u • v) • v = u := by
  have h := LinearMap.BilinForm.symplecticTransvection_apply_apply (isAlt_stdSympBilin 2 n) v 1 1 u
  have h2 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [h2, LinearMap.BilinForm.symplecticTransvection_zero_right] at h
  simpa [LinearMap.BilinForm.symplecticTransvection_apply] using h

/-- Explicit symplectic transvection automorphism of `AlmostExtraspecialTwo n` for every vector
`v : Fin n → ZMod 2 × ZMod 2` (both isotropic and anisotropic), fixing the full center
`Z(AlmostExtraspecialTwo n) ≅ ZMod 4` pointwise. -/
def transvectionAut (v : Fin n → ZMod 2 × ZMod 2) : MulAut (AlmostExtraspecialTwo n) where
  toFun g := ⟨g.vec + stdSympBilin 2 n v g.vec • v, g.z + transvectionShift v g.vec⟩
  invFun g := ⟨g.vec + stdSympBilin 2 n v g.vec • v,
    g.z - transvectionShift v (g.vec + stdSympBilin 2 n v g.vec • v)⟩
  left_inv g := by
    have ht := transvection_involutive v g.vec
    ext : 1
    · exact ht
    · change g.z + transvectionShift v g.vec - transvectionShift v (g.vec + _ + _) = g.z
      rw [ht]; ring
  right_inv g := by
    have ht := transvection_involutive v g.vec
    ext : 1
    · exact ht
    · change g.z - transvectionShift v (g.vec + stdSympBilin 2 n v g.vec • v) +
        transvectionShift v (g.vec + stdSympBilin 2 n v g.vec • v) = g.z
      ring
  map_mul' a b := by
    ext : 1
    · change a.vec + b.vec + stdSympBilin 2 n v (a.vec + b.vec) • v =
        a.vec + stdSympBilin 2 n v a.vec • v + (b.vec + stdSympBilin 2 n v b.vec • v)
      simp only [map_add, add_smul]; abel
    · change a.z + b.z + zmodTwoToFour (symplecticCocycle 2 n a.vec b.vec) +
          transvectionShift v (a.vec + b.vec) =
        a.z + transvectionShift v a.vec + (b.z + transvectionShift v b.vec) +
          zmodTwoToFour (symplecticCocycle 2 n
            (a.vec + stdSympBilin 2 n v a.vec • v) (b.vec + stdSympBilin 2 n v b.vec • v))
      have hcoc : symplecticCocycle 2 n (a.vec + stdSympBilin 2 n v a.vec • v)
            (b.vec + stdSympBilin 2 n v b.vec • v) =
          symplecticCocycle 2 n a.vec b.vec +
            (stdSympBilin 2 n v a.vec * symplecticCocycle 2 n v b.vec +
              stdSympBilin 2 n v b.vec * symplecticCocycle 2 n v a.vec) +
            stdSympBilin 2 n v a.vec * stdSympBilin 2 n v b.vec *
              (1 + symplecticCocycle 2 n v v) := by
        simp only [symplecticCocycle_add_left, symplecticCocycle_add_right,
          symplecticCocycle_smul_left, symplecticCocycle_smul_right]
        have hav : symplecticCocycle 2 n a.vec v =
            stdSympBilin 2 n v a.vec + symplecticCocycle 2 n v a.vec := by
          have h := stdSympBilin_def 2 n v a.vec; rw [sub_eq_add_neg, CharTwo.neg_eq] at h
          calc symplecticCocycle 2 n a.vec v
              = (symplecticCocycle 2 n v a.vec + symplecticCocycle 2 n v a.vec) +
                  symplecticCocycle 2 n a.vec v := by rw [CharTwo.add_self_eq_zero, zero_add]
            _ = (symplecticCocycle 2 n v a.vec + symplecticCocycle 2 n a.vec v) +
                  symplecticCocycle 2 n v a.vec := by ring
            _ = stdSympBilin 2 n v a.vec + symplecticCocycle 2 n v a.vec := by rw [← h]
        rw [hav]; ring
      rw [hcoc, map_add, map_add]
      simp only [transvectionShift, map_add, symplecticCocycle_add_right]
      have hterm : zmodTwoToFour ((stdSympBilin 2 n v a.vec + stdSympBilin 2 n v b.vec) *
            (symplecticCocycle 2 n v a.vec + symplecticCocycle 2 n v b.vec)) =
          zmodTwoToFour (stdSympBilin 2 n v a.vec * symplecticCocycle 2 n v a.vec) +
          zmodTwoToFour (stdSympBilin 2 n v b.vec * symplecticCocycle 2 n v b.vec) +
          zmodTwoToFour (stdSympBilin 2 n v a.vec * symplecticCocycle 2 n v b.vec) +
          zmodTwoToFour (stdSympBilin 2 n v b.vec * symplecticCocycle 2 n v a.vec) := by
        rw [← map_add zmodTwoToFour, ← map_add zmodTwoToFour, ← map_add zmodTwoToFour]
        congr 1; ring
      rw [hterm]
      rcases zmod_two_eq_zero_or_one (symplecticCocycle 2 n v v) with hv0 | hv1
      · simp only [hv0, ↓reduceIte, add_zero, mul_one, zmodTwo_val_add_four]; ring
      · have h11 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
        simp only [hv1, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, h11, mul_zero,
          zmodTwoToFour_zero]; ring

@[simp, grind =] theorem transvectionAut_vec (v : Fin n → ZMod 2 × ZMod 2)
    (g : AlmostExtraspecialTwo n) :
    (transvectionAut v g).vec = g.vec + stdSympBilin 2 n v g.vec • v := rfl

@[simp] theorem transvectionAut_center (v : Fin n → ZMod 2 × ZMod 2) (c : ZMod 4) :
    transvectionAut v ⟨0, c⟩ = ⟨0, c⟩ := by
  ext : 1 <;> simp [transvectionAut, transvectionShift]

/-- Every symplectic isometry `T ∈ (stdSympBilin 2 n).isometryGroup` lifts to an automorphism of
`AlmostExtraspecialTwo n` fixing the entire center `Z(AlmostExtraspecialTwo n)` pointwise. -/
theorem exists_mulAut_fix_center_of_mem_isometryGroup
    {T : (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2)}
    (hT : T ∈ (stdSympBilin 2 n).isometryGroup) :
    ∃ φ : MulAut (AlmostExtraspecialTwo n),
      (∀ c : ZMod 4, φ ⟨0, c⟩ = ⟨0, c⟩) ∧ ∀ g, (φ g).vec = T g.vec := by
  have hmem : T ∈ (isAlt_stdSympBilin 2 n).transvectionSubgroup := by
    rw [LinearMap.BilinForm.transvectionSubgroup_eq_isometryGroup (isAlt_stdSympBilin 2 n)
      (nondegenerate_stdSympBilin 2 n)]
    exact hT
  refine Subgroup.closure_induction (p := fun S _ ↦
      ∃ φ : MulAut (AlmostExtraspecialTwo n),
        (∀ c : ZMod 4, φ ⟨0, c⟩ = ⟨0, c⟩) ∧ ∀ g, (φ g).vec = S g.vec)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨v, c, rfl⟩
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · exact ⟨MulEquiv.refl _, fun _ ↦ rfl, fun g ↦ by simp⟩
    · exact ⟨transvectionAut v, transvectionAut_center v, fun g ↦ by simp⟩
  · exact ⟨MulEquiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rintro S₁ S₂ _ _ ⟨φ₁, hZ₁, hV₁⟩ ⟨φ₂, hZ₂, hV₂⟩
    exact ⟨φ₂.trans φ₁, fun c ↦ by simp [hZ₁, hZ₂], fun g ↦ by simp [hV₁, hV₂]⟩
  · rintro S _ ⟨φ, hZ, hV⟩
    refine ⟨φ.symm, fun c ↦ φ.injective (by simp [hZ]), fun g ↦ S.injective ?_⟩
    rw [← hV, φ.apply_symm_apply]; simp

/-- Center-fixing automorphisms of `AlmostExtraspecialTwo n` act transitively on non-central
elements of equal square (order). -/
theorem exists_mulAut_fix_center_apply_eq {g h : AlmostExtraspecialTwo n}
    (hg : g.vec ≠ 0) (hh : h.vec ≠ 0) (hsq : g ^ 2 = h ^ 2) :
    ∃ φ : MulAut (AlmostExtraspecialTwo n),
      (∀ c : ZMod 4, φ ⟨0, c⟩ = ⟨0, c⟩) ∧ φ g = h := by
  obtain ⟨T, hTmem, hT⟩ := LinearMap.BilinForm.exists_mem_transvectionSubgroup_apply_eq
    (isAlt_stdSympBilin 2 n) (nondegenerate_stdSympBilin 2 n).1 hg hh
  obtain ⟨φ₁, hZ₁, hV₁⟩ := exists_mulAut_fix_center_of_mem_isometryGroup
    (LinearMap.BilinForm.transvectionSubgroup_le_isometryGroup (isAlt_stdSympBilin 2 n) hTmem)
  have hvec : (φ₁ g).vec = h.vec := by rw [hV₁, hT]
  have hsq' : (φ₁ g) ^ 2 = h ^ 2 := by rw [← map_pow, hsq, sq_eq, hZ₁, ← sq_eq]
  have h2z : 2 * (φ₁ g).z = 2 * h.z := by
    have hz := congrArg AlmostExtraspecialTwo.z hsq'
    simp only [sq_eq, hvec] at hz; linear_combination hz
  have hdiff : ∀ a b : ZMod 4, 2 * a = 2 * b → ∃ δ : ZMod 2, a + zmodTwoToFour δ = b := by decide
  obtain ⟨δ, hδ⟩ := hdiff (φ₁ g).z h.z h2z
  obtain ⟨L, hL⟩ := exists_addMonoidHom_apply_eq hh δ
  refine ⟨φ₁.trans (centralTwist L), fun c ↦ by simp [hZ₁], ?_⟩
  ext : 1
  · change (φ₁ g).vec = h.vec; exact hvec
  · change (φ₁ g).z + zmodTwoToFour (L (φ₁ g).vec) = h.z; rw [hvec, hL, hδ]

/-- Center-fixing automorphisms of `AlmostExtraspecialTwo n` act transitively on pairs with equal
commutator, equal squares, and linearly independent symplectic projections. -/
theorem exists_mulAut_fix_center_pair_eq {g₁ g₂ h₁ h₂ : AlmostExtraspecialTwo n}
    (hcomm : ⁅g₁, g₂⁆ = ⁅h₁, h₂⁆) (hsq₁ : g₁ ^ 2 = h₁ ^ 2) (hsq₂ : g₂ ^ 2 = h₂ ^ 2)
    (hlig : LinearIndependent (ZMod 2) ![g₁.vec, g₂.vec])
    (hlih : LinearIndependent (ZMod 2) ![h₁.vec, h₂.vec]) :
    ∃ φ : MulAut (AlmostExtraspecialTwo n),
      (∀ c : ZMod 4, φ ⟨0, c⟩ = ⟨0, c⟩) ∧ φ g₁ = h₁ ∧ φ g₂ = h₂ := by
  have hB : stdSympBilin 2 n g₁.vec g₂.vec = stdSympBilin 2 n h₁.vec h₂.vec := by
    have hz := congrArg AlmostExtraspecialTwo.z hcomm
    simp only [commutatorElement_eq] at hz; exact zmodTwoToFour_injective hz
  obtain ⟨T, hTmem, hT₁, hT₂⟩ := exists_sympIsometry_pair_eq hB hlig hlih
  obtain ⟨φ₁, hZ₁, hV₁⟩ := exists_mulAut_fix_center_of_mem_isometryGroup hTmem
  have hv₁ : (φ₁ g₁).vec = h₁.vec := by rw [hV₁, hT₁]
  have hv₂ : (φ₁ g₂).vec = h₂.vec := by rw [hV₁, hT₂]
  have hdiff : ∀ a b : ZMod 4, 2 * a = 2 * b → ∃ δ : ZMod 2, a + zmodTwoToFour δ = b := by decide
  have h2z₁ : 2 * (φ₁ g₁).z = 2 * h₁.z := by
    have hz := congrArg AlmostExtraspecialTwo.z (by rw [← map_pow, hsq₁, sq_eq, hZ₁, ← sq_eq] :
      (φ₁ g₁) ^ 2 = h₁ ^ 2)
    simp only [sq_eq, hv₁] at hz; linear_combination hz
  have h2z₂ : 2 * (φ₁ g₂).z = 2 * h₂.z := by
    have hz := congrArg AlmostExtraspecialTwo.z (by rw [← map_pow, hsq₂, sq_eq, hZ₁, ← sq_eq] :
      (φ₁ g₂) ^ 2 = h₂ ^ 2)
    simp only [sq_eq, hv₂] at hz; linear_combination hz
  obtain ⟨δ₁, hδ₁⟩ := hdiff _ _ h2z₁
  obtain ⟨δ₂, hδ₂⟩ := hdiff _ _ h2z₂
  obtain ⟨L, hL₁, hL₂⟩ := exists_addMonoidHom_pair_eq hlih δ₁ δ₂
  refine ⟨φ₁.trans (centralTwist L), fun c ↦ by simp [hZ₁], ?_, ?_⟩
  · ext : 1
    · change (φ₁ g₁).vec = h₁.vec; exact hv₁
    · change (φ₁ g₁).z + zmodTwoToFour (L (φ₁ g₁).vec) = h₁.z; rw [hv₁, hL₁, hδ₁]
  · ext : 1
    · change (φ₁ g₂).vec = h₂.vec; exact hv₂
    · change (φ₁ g₂).z + zmodTwoToFour (L (φ₁ g₂).vec) = h₂.z; rw [hv₂, hL₂, hδ₂]

end AlmostExtraspecialTwo

end
