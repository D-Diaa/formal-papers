module

public import PaperLib.AlgebraicGeometry.Toric.StarSubdivision
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Universal Torsor Parameterization and Height Zeta Function of Regular Complete Toric Fans

For a regular complete finite fan `Φ` in an integral lattice `i : N →+ V`, the universal torsor
(Cox coordinates) parameterizes rational torus points `T(ℚ) ≃ (ℚˣ)^m` by signs `Fin m → Bool` and
coprime positive-integer ray tuples `u : Φ.Ray → ℕ` belonging to `ToricTorsorTuple Φ`, meaning that
for every prime `p`, the rays `ρ` with `p ∣ u ρ` are contained in a single cone `σ ∈ Φ.cones`.

Under this bijection (`toricTorsorEquiv`), the adelic anticanonical toric height of a rational
torus point coincides identically with the torsor height `toricTorsorHeight`
(`adelicToricHeight_eq_toricTorsorHeight`). We establish the lower bound `∏ᶠ ρ, (u ρ : ℝ) ≤ H(u)`,
Northcott finiteness (`finite_toricTorsorHeight_le`) and monotonicity (`monotone_toricTorsorCount`)
for the torsor counting function `toricTorsorCount`, absolute convergence of the toric height zeta
function `toricHeightZeta` on `{s : ℂ | 1 < s.re}` (`summable_toricHeightZeta`), integrability of
`T ↦ exp (-σ * T) * N(exp T)` for `σ > 1` (`integrableOn_exp_neg_mul_toricTorsorCount`), and the
Mellin–Laplace identity `∫_{0}^{∞} N(exp T) exp(-s T) dT = Z(s) / s`
(`laplace_toricTorsorCount_eq`).

## Main declarations

- `PaperLib.AlgebraicGeometry.Toric.ToricTorsorTuple`,
  `PaperLib.AlgebraicGeometry.Toric.toricTorsorTuple_def`,
  `PaperLib.AlgebraicGeometry.Toric.mem_toricTorsorTuple_iff`: coprime positive-integer ray tuples.
- `PaperLib.AlgebraicGeometry.Toric.toricTorsorHeight`,
  `PaperLib.AlgebraicGeometry.Toric.toricTorsorHeight_def`,
  `PaperLib.AlgebraicGeometry.Toric.prod_le_toricTorsorHeight`,
  `PaperLib.AlgebraicGeometry.Toric.one_le_toricTorsorHeight`,
  `PaperLib.AlgebraicGeometry.Toric.toricTorsorHeight_pos`: torsor anticanonical height and lower
  bounds.
- `PaperLib.AlgebraicGeometry.Toric.toricTorsorEquiv`,
  `PaperLib.AlgebraicGeometry.Toric.adelicToricHeight_eq_toricTorsorHeight`: universal torsor
  bijection
  `(Fin m → ℚˣ) ≃ (Fin m → Bool) × ToricTorsorTuple Φ` and exact adelic height identification.
- `PaperLib.AlgebraicGeometry.Toric.toricTorsorCount`,
  `PaperLib.AlgebraicGeometry.Toric.toricTorsorCount_def`,
  `PaperLib.AlgebraicGeometry.Toric.finite_toricTorsorHeight_le`,
  `PaperLib.AlgebraicGeometry.Toric.monotone_toricTorsorCount`: torsor counting function and
  finiteness.
- `PaperLib.AlgebraicGeometry.Toric.toricHeightZeta`,
  `PaperLib.AlgebraicGeometry.Toric.toricHeightZeta_def`,
  `PaperLib.AlgebraicGeometry.Toric.summable_toricHeightZeta`,
  `PaperLib.AlgebraicGeometry.Toric.integrableOn_exp_neg_mul_toricTorsorCount`,
  `PaperLib.AlgebraicGeometry.Toric.laplace_toricTorsorCount_eq`: toric height zeta function,
  absolute
  convergence on `Re s > 1`, exponential integrability, and Mellin–Laplace identity.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.AlgebraicGeometry.Toric

open MeasureTheory TauCeti.Toric

universe u v

/-! ### 1. Universal Torsor Tuples and Torsor Height -/

section TorsorTupleAndHeight

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma mem_support_of_isComplete {Φ : Fan i} (hcomp : Φ.IsComplete) (y : V) :
    y ∈ Φ.support := by
  obtain ⟨σ, hσ, hyσ⟩ := Φ.isComplete_iff.1 hcomp y
  exact Φ.subset_support hσ hyσ

private lemma canonicalSupportFunction_on_cone_sum {Φ : Fan i} (hreg : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) {y : V} (hy : y ∈ σ) :
    ∃ c : Φ.Ray →₀ ℝ, (∀ ρ ∈ c.support, ρ.toCone ≤ ⟨σ, hσ⟩) ∧ (∀ ρ, 0 ≤ c ρ) ∧
      (∑ ρ ∈ c.support, c ρ • i (Φ.rayGenerator ρ) = y) ∧
      Φ.canonicalSupportFunction hreg ⟨y, Φ.subset_support hσ hy⟩ = ∑ ρ ∈ c.support, c ρ := by
  obtain ⟨m', hm'⟩ := (Φ.canonicalSupportFunction hreg).exists_character σ hσ
  have hm'_coe : ∀ (z : V) (hz : z ∈ σ),
      Φ.canonicalSupportFunction hreg ⟨z, Φ.subset_support hσ hz⟩ =
        Φ.lattice.realCharacter m' z := fun z hz ↦ by
    simpa only [Fan.SupportFunction.toFun_eq_coe] using hm' z hz
  have hy' : y ∈ PointedCone.hull ℝ
      ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩}) := by
    rwa [Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩]
  obtain ⟨c, hc_supp, hc0, hcy⟩ := PointedCone.mem_hull_image_iff_linearCombination.1 hy'
  rw [Finsupp.mem_supported'] at hc_supp
  have hsupp : ∀ ρ ∈ c.support, ρ.toCone ≤ ⟨σ, hσ⟩ := fun ρ hρ ↦ by
    by_contra hnot
    exact Finsupp.mem_support_iff.1 hρ (hc_supp ρ hnot)
  have hsum : ∑ ρ ∈ c.support, c ρ • i (Φ.rayGenerator ρ) = y := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hcy
  refine ⟨c, hsupp, hc0, hsum, ?_⟩
  rw [hm'_coe y hy, ← hsum, map_sum]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hval := hm'_coe (i (Φ.rayGenerator ρ)) (Φ.rayGenerator_mem_of_le (hsupp ρ hρ))
  rw [Φ.canonicalSupportFunction_apply_rayGenerator hreg ρ] at hval
  rw [map_smul, smul_eq_mul, ← hval, mul_one]

private lemma canonicalSupportFunction_nonneg {Φ : Fan i} (hreg : Φ.IsRegular) (y : Φ.support) :
    0 ≤ Φ.canonicalSupportFunction hreg y := by
  obtain ⟨σ, hσ, hyσ⟩ := Φ.mem_support.1 y.2
  obtain ⟨c, _, hc0, _, hψ⟩ := canonicalSupportFunction_on_cone_sum hreg hσ hyσ
  change 0 ≤ Φ.canonicalSupportFunction hreg ⟨y.1, Φ.subset_support hσ hyσ⟩
  rw [hψ]
  exact Finset.sum_nonneg fun ρ _ ↦ hc0 ρ

/-- The set of universal torsor tuples associated to a fan `Φ`: tuples `u : Φ.Ray → ℕ` of strictly
positive integers such that for every prime `p`, the rays `ρ` with `p ∣ u ρ` all lie in a common
cone `σ ∈ Φ.cones`. -/
def ToricTorsorTuple (Φ : Fan i) : Set (Φ.Ray → ℕ) :=
  {u | (∀ ρ, 0 < u ρ) ∧
    ∀ p : ℕ, p.Prime → ∃ σ ∈ Φ.cones, ∀ ρ, p ∣ u ρ → ρ.toCone.1 ≤ σ}

/-- Definitional unfolding of `ToricTorsorTuple`. -/
theorem toricTorsorTuple_def (Φ : Fan i) :
    ToricTorsorTuple Φ =
      {u | (∀ ρ, 0 < u ρ) ∧
        ∀ p : ℕ, p.Prime → ∃ σ ∈ Φ.cones, ∀ ρ, p ∣ u ρ → ρ.toCone.1 ≤ σ} := (rfl)

/-- Membership characterization for `ToricTorsorTuple`. -/
@[grind =]
theorem mem_toricTorsorTuple_iff (Φ : Fan i) {u : Φ.Ray → ℕ} :
    u ∈ ToricTorsorTuple Φ ↔
      (∀ ρ, 0 < u ρ) ∧
        ∀ p : ℕ, p.Prime → ∃ σ ∈ Φ.cones, ∀ ρ, p ∣ u ρ → ρ.toCone.1 ≤ σ := Iff.rfl

/-- The anticanonical toric height of a ray tuple `u : Φ.Ray → ℕ` on a regular complete fan `Φ`,
given by `exp (ψ_{-K}(-∑ ρ, log (u ρ) • i (u_ρ))) * ∏ ρ, u ρ`. -/
noncomputable def toricTorsorHeight (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (u : Φ.Ray → ℕ) : ℝ :=
  Real.exp ((Φ.canonicalSupportFunction hreg)
      ⟨-∑ᶠ ρ : Φ.Ray, Real.log (u ρ : ℝ) • i (Φ.rayGenerator ρ),
        (Φ.isComplete_iff.1 hcomp _).elim fun _ h ↦ Φ.subset_support h.1 h.2⟩) *
    ∏ᶠ ρ : Φ.Ray, (u ρ : ℝ)

/-- Definitional unfolding of `toricTorsorHeight`. -/
theorem toricTorsorHeight_def (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (u : Φ.Ray → ℕ) :
    toricTorsorHeight Φ hreg hcomp u =
      Real.exp ((Φ.canonicalSupportFunction hreg)
          ⟨-∑ᶠ ρ : Φ.Ray, Real.log (u ρ : ℝ) • i (Φ.rayGenerator ρ),
            (Φ.isComplete_iff.1 hcomp _).elim fun _ h ↦ Φ.subset_support h.1 h.2⟩) *
        ∏ᶠ ρ : Φ.Ray, (u ρ : ℝ) := (rfl)

/-- Every universal torsor tuple `u` has torsor height at least `∏ᶠ ρ, (u ρ : ℝ)`. -/
theorem prod_le_toricTorsorHeight (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {u : Φ.Ray → ℕ} (hu : u ∈ ToricTorsorTuple Φ) :
    ∏ᶠ ρ : Φ.Ray, (u ρ : ℝ) ≤ toricTorsorHeight Φ hreg hcomp u := by
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  rw [toricTorsorHeight_def]
  have hprod_pos : 0 < ∏ᶠ ρ : Φ.Ray, (u ρ : ℝ) := by
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_pos fun ρ _ ↦ Nat.cast_pos.2 (hu.1 ρ)
  have hexp : 1 ≤ Real.exp ((Φ.canonicalSupportFunction hreg)
      ⟨-∑ᶠ ρ : Φ.Ray, Real.log (u ρ : ℝ) • i (Φ.rayGenerator ρ),
        mem_support_of_isComplete hcomp _⟩) :=
    Real.one_le_exp (canonicalSupportFunction_nonneg hreg _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp hprod_pos.le

/-- Every universal torsor tuple has torsor height at least `1`. -/
theorem one_le_toricTorsorHeight (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {u : Φ.Ray → ℕ} (hu : u ∈ ToricTorsorTuple Φ) :
    1 ≤ toricTorsorHeight Φ hreg hcomp u := by
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  have h1 : (1 : ℝ) ≤ ∏ᶠ ρ : Φ.Ray, (u ρ : ℝ) := by
    rw [finprod_eq_prod_of_fintype]
    exact Finset.one_le_prod₀ fun ρ _ ↦ by exact_mod_cast hu.1 ρ
  exact h1.trans (prod_le_toricTorsorHeight Φ hreg hcomp hu)

/-- Every universal torsor tuple has strictly positive torsor height. -/
theorem toricTorsorHeight_pos (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {u : Φ.Ray → ℕ} (hu : u ∈ ToricTorsorTuple Φ) :
    0 < toricTorsorHeight Φ hreg hcomp u :=
  lt_of_lt_of_le zero_lt_one (one_le_toricTorsorHeight Φ hreg hcomp hu)

end TorsorTupleAndHeight

/-! ### 2. Lattice Cone Decomposition and Universal Torsor Bijection -/

section TorsorEquiv

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : α → β →₀ M) (b : β) : (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b :=
  map_sum (Finsupp.applyAddHom b) f s

private lemma exists_cone_nat_decomp (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (y : N) :
    ∃ c : Φ.Ray → ℕ, (∃ σ ∈ Φ.cones, ∀ ρ, c ρ ≠ 0 → ρ.toCone.1 ≤ σ) ∧
      (∑ᶠ ρ : Φ.Ray, (c ρ : ℤ) • Φ.rayGenerator ρ = y) := by
  classical
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  obtain ⟨σ, hσ, hyσ⟩ := Φ.isComplete_iff.1 hcomp (i y)
  have hB_fin : Finite (ToricRay σ) := (Φ.rayEquiv ⟨σ, hσ⟩).symm.finite_iff.2 inferInstance
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  have hσ_reg : IsRegularCone i σ := (Fan.isRegular_iff.1 hreg) σ hσ
  obtain ⟨l, B, hB⟩ := hσ_reg.exists_basis_sum
  have hB_eq : ∀ r : ToricRay σ,
      B (Sum.inl r) = Φ.rayGenerator (Fan.Ray.ofToricRay Φ ⟨σ, hσ⟩ r) := fun r ↦ by
    rw [Φ.rayGenerator_ofToricRay ⟨σ, hσ⟩ r]
    exact (isPrimitiveGenerator_iff_eq_primitiveGenerator Φ.lattice (Φ.isToricCone hσ) r).1 (hB r)
  let Bℝ : Module.Basis (ToricRay σ ⊕ Fin l) ℝ V := Φ.lattice.isBaseChange.basis B
  have hBℝ_apply : ∀ t, Bℝ t = i (B t) := fun t ↦ Φ.lattice.isBaseChange.basis_apply B t
  have hrepr_i : ∀ (z : N) (t : ToricRay σ ⊕ Fin l),
      Bℝ.repr (i z) t = ((B.repr z t : ℤ) : ℝ) := fun z t ↦ by
    have hz : z = ∑ s : ToricRay σ ⊕ Fin l, B.repr z s • B s := (B.sum_repr z).symm
    conv_lhs => rw [hz, map_sum]
    simp_rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, ← hBℝ_apply, map_sum, map_smul]
    rw [finsupp_finset_sum_apply]
    simp only [Finsupp.smul_apply, smul_eq_mul, Bℝ.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  obtain ⟨a, ha_supp, ha0, hay, _⟩ := canonicalSupportFunction_on_cone_sum hreg hσ hyσ
  have ha_repr : ∀ t : ToricRay σ ⊕ Fin l,
      Bℝ.repr (i y) t =
        ∑ ρ ∈ a.support, a ρ * Bℝ.repr (i (Φ.rayGenerator ρ)) t := fun t ↦ by
    rw [← hay, map_sum, finsupp_finset_sum_apply]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp [map_smul, smul_eq_mul]
  have hray_repr : ∀ (ρ : Φ.Ray) (hρ : ρ.toCone ≤ ⟨σ, hσ⟩),
      i (Φ.rayGenerator ρ) = Bℝ (Sum.inl (ρ.toToricRay Φ ⟨σ, hσ⟩ hρ)) := fun ρ hρ ↦ by
    rw [hBℝ_apply, hB_eq]
    congr 2
    exact Subtype.ext (Subtype.ext (by rw [Fan.Ray.toCone_ofToricRay,
      Fan.Ray.toPointedCone_toToricRay]))
  have hinr_zero : ∀ k : Fin l, B.repr y (Sum.inr k) = 0 := fun k ↦ by
    have hreal : ((B.repr y (Sum.inr k) : ℤ) : ℝ) = 0 := by
      rw [← hrepr_i y (Sum.inr k), ha_repr (Sum.inr k)]
      refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
      rw [hray_repr ρ (ha_supp ρ hρ), Bℝ.repr_self, Finsupp.single_apply]
      simp
    exact_mod_cast hreal
  have hinl_nn : ∀ r : ToricRay σ, 0 ≤ B.repr y (Sum.inl r) := fun r ↦ by
    have hreal : (0 : ℝ) ≤ ((B.repr y (Sum.inl r) : ℤ) : ℝ) := by
      rw [← hrepr_i y (Sum.inl r), ha_repr (Sum.inl r)]
      refine Finset.sum_nonneg fun ρ hρ ↦ mul_nonneg (ha0 ρ) ?_
      rw [hray_repr ρ (ha_supp ρ hρ), Bℝ.repr_self, Finsupp.single_apply]
      split_ifs <;> norm_num
    exact_mod_cast hreal
  let c : Φ.Ray → ℕ := fun ρ ↦
    if hρ : ρ.toCone ≤ ⟨σ, hσ⟩ then (B.repr y (Sum.inl (ρ.toToricRay Φ ⟨σ, hσ⟩ hρ))).toNat else 0
  refine ⟨c, ⟨σ, hσ, fun ρ hρ ↦ ?_⟩, ?_⟩
  · by_contra hnot
    have hnot' : ¬ ρ.toCone ≤ ⟨σ, hσ⟩ := hnot
    exact hρ (by simp [c, hnot'])
  · rw [finsum_eq_sum_of_fintype]
    have hy_sum : y = ∑ r : ToricRay σ, B.repr y (Sum.inl r) • B (Sum.inl r) := by
      have h := (B.sum_repr y).symm
      rw [Fintype.sum_sum_type] at h
      have h2 : ∑ k : Fin l, B.repr y (Sum.inr k) • B (Sum.inr k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hinr_zero k, zero_smul]
      rw [h2, add_zero] at h
      exact h
    rw [hy_sum]
    have hsplit : (∑ ρ : Φ.Ray, (c ρ : ℤ) • Φ.rayGenerator ρ) =
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Φ.Ray ↦ ρ.toCone ≤ ⟨σ, hσ⟩),
          (c ρ : ℤ) • Φ.rayGenerator ρ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ρ _ hnot ↦ ?_
      have hnot' : ¬ ρ.toCone ≤ ⟨σ, hσ⟩ := by simpa using hnot
      simp [c, hnot']
    rw [hsplit]
    refine Finset.sum_bij (fun ρ hρ ↦ ρ.toToricRay Φ ⟨σ, hσ⟩ (by simpa using hρ))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro ρ₁ _ ρ₂ _ hEq
      have h1 := congrArg ToricRay.toPointedCone hEq
      simp only [Fan.Ray.toPointedCone_toToricRay] at h1
      exact Subtype.ext (Subtype.ext h1)
    · intro r _
      refine ⟨Fan.Ray.ofToricRay Φ ⟨σ, hσ⟩ r, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fan.Ray.toCone_ofToricRay_le Φ ⟨σ, hσ⟩ r
      · apply ToricRay.toPointedCone_injective
        rw [Fan.Ray.toPointedCone_toToricRay, Fan.Ray.toCone_ofToricRay]
    · intro ρ hρ
      have hρ' : ρ.toCone ≤ ⟨σ, hσ⟩ := by simpa using hρ
      have hcρ : c ρ = (B.repr y (Sum.inl (ρ.toToricRay Φ ⟨σ, hσ⟩ hρ'))).toNat := by
        simp [c, hρ']
      rw [hcρ, Int.toNat_of_nonneg (hinl_nn _), hB_eq]
      congr 2
      exact Subtype.ext (Subtype.ext (by rw [Fan.Ray.toCone_ofToricRay,
        Fan.Ray.toPointedCone_toToricRay]))

private lemma unique_cone_nat_decomp (Φ : Fan i) (hreg : Φ.IsRegular) {c₁ c₂ : Φ.Ray → ℕ}
    (h₁ : ∃ σ ∈ Φ.cones, ∀ ρ, c₁ ρ ≠ 0 → ρ.toCone.1 ≤ σ)
    (h₂ : ∃ σ ∈ Φ.cones, ∀ ρ, c₂ ρ ≠ 0 → ρ.toCone.1 ≤ σ)
    (heq : ∑ᶠ ρ : Φ.Ray, (c₁ ρ : ℤ) • Φ.rayGenerator ρ =
      ∑ᶠ ρ : Φ.Ray, (c₂ ρ : ℤ) • Φ.rayGenerator ρ) :
    c₁ = c₂ := by
  classical
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at heq
  obtain ⟨σ₁, hσ₁, hc₁⟩ := h₁
  obtain ⟨σ₂, hσ₂, hc₂⟩ := h₂
  let τ : PointedCone ℝ V := σ₁ ⊓ σ₂
  have hτ_mem : τ ∈ Φ.cones := Φ.inf_mem hσ₁ hσ₂
  have hτ_face₁ : τ.IsFaceOf σ₁ := by
    simpa [τ, inf_comm] using Φ.inf_isFaceOf_right hσ₂ hσ₁
  have hτ_face₂ : τ.IsFaceOf σ₂ := Φ.inf_isFaceOf_right hσ₁ hσ₂
  have hsum_mem : ∀ (c : Φ.Ray → ℕ) (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones),
      (∀ ρ, c ρ ≠ 0 → ρ.toCone.1 ≤ σ) →
      i (∑ ρ : Φ.Ray, (c ρ : ℤ) • Φ.rayGenerator ρ) ∈ σ := fun c σ hσ hc ↦ by
    rw [map_sum]
    refine Submodule.sum_mem σ fun ρ _ ↦ ?_
    by_cases h0 : c ρ = 0
    · simp [h0]
    · rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
      have hle : ρ.toCone ≤ ⟨σ, hσ⟩ := hc ρ h0
      exact σ.smul_mem (by positivity) (Φ.rayGenerator_mem_of_le hle)
  have hyτ : i (∑ ρ : Φ.Ray, (c₁ ρ : ℤ) • Φ.rayGenerator ρ) ∈ τ :=
    ⟨hsum_mem c₁ σ₁ hσ₁ hc₁, heq ▸ hsum_mem c₂ σ₂ hσ₂ hc₂⟩
  have hsupp_τ : ∀ (c : Φ.Ray → ℕ) (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones)
      (hface : τ.IsFaceOf σ) (hc : ∀ ρ, c ρ ≠ 0 → ρ.toCone.1 ≤ σ),
      i (∑ ρ : Φ.Ray, (c ρ : ℤ) • Φ.rayGenerator ρ) ∈ τ →
      ∀ ρ, c ρ ≠ 0 → ρ.toCone.1 ≤ τ := fun c σ hσ hface hc hmem ρ hρ ↦ by
    have hsum_eq : ∑ ν : Φ.Ray, (c ν : ℝ) •
        (if c ν = 0 then (0 : V) else i (Φ.rayGenerator ν)) ∈ τ := by
      have : (∑ ν : Φ.Ray, (c ν : ℝ) •
          (if c ν = 0 then (0 : V) else i (Φ.rayGenerator ν))) =
          i (∑ ν : Φ.Ray, (c ν : ℤ) • Φ.rayGenerator ν) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        by_cases h0 : c ν = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
      rwa [this]
    have hgen_mem : (if c ρ = 0 then (0 : V) else i (Φ.rayGenerator ρ)) ∈ τ :=
      hface.mem_of_sum_smul_mem
        (fun ν ↦ by
          by_cases h0 : c ν = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            have hle : ν.toCone ≤ ⟨σ, hσ⟩ := hc ν h0
            exact Φ.rayGenerator_mem_of_le hle)
        (fun ν ↦ Nat.cast_nonneg (c ν))
        hsum_eq ρ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hρ))
    simp only [hρ, ↓reduceIte] at hgen_mem
    rw [Φ.toCone_eq_hull_rayGenerator ρ]
    exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hgen_mem)
  have hc₁τ : ∀ ρ, c₁ ρ ≠ 0 → ρ.toCone.1 ≤ τ := hsupp_τ c₁ σ₁ hσ₁ hτ_face₁ hc₁ hyτ
  have hc₂τ : ∀ ρ, c₂ ρ ≠ 0 → ρ.toCone.1 ≤ τ := hsupp_τ c₂ σ₂ hσ₂ hτ_face₂ hc₂ (heq ▸ hyτ)
  have hτ_reg : IsRegularCone i τ := (Fan.isRegular_iff.1 hreg) τ hτ_mem
  obtain ⟨l, B, hB⟩ := hτ_reg.exists_basis_sum
  have hB_eq : ∀ r : ToricRay τ,
      B (Sum.inl r) = Φ.rayGenerator (Fan.Ray.ofToricRay Φ ⟨τ, hτ_mem⟩ r) := fun r ↦ by
    rw [Φ.rayGenerator_ofToricRay ⟨τ, hτ_mem⟩ r]
    exact (isPrimitiveGenerator_iff_eq_primitiveGenerator Φ.lattice
      (Φ.isToricCone hτ_mem) r).1 (hB r)
  have hray_B : ∀ (ρ : Φ.Ray) (hρ : ρ.toCone ≤ ⟨τ, hτ_mem⟩),
      Φ.rayGenerator ρ = B (Sum.inl (ρ.toToricRay Φ ⟨τ, hτ_mem⟩ hρ)) := fun ρ hρ ↦ by
    rw [hB_eq]
    congr 1
    exact Subtype.ext (Subtype.ext (by rw [Fan.Ray.toCone_ofToricRay,
      Fan.Ray.toPointedCone_toToricRay]))
  have hcoord : ∀ (c : Φ.Ray → ℕ) (hc : ∀ ρ, c ρ ≠ 0 → ρ.toCone.1 ≤ τ)
      (ρ : Φ.Ray) (hρ : ρ.toCone ≤ ⟨τ, hτ_mem⟩),
      B.repr (∑ ν : Φ.Ray, (c ν : ℤ) • Φ.rayGenerator ν)
        (Sum.inl (ρ.toToricRay Φ ⟨τ, hτ_mem⟩ hρ)) = (c ρ : ℤ) := fun c hc ρ hρ ↦ by
    rw [map_sum, finsupp_finset_sum_apply]
    rw [Finset.sum_eq_single ρ]
    · simp only [map_zsmul, hray_B ρ hρ, B.repr_self,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one]
    · intro ν _ hνρ
      by_cases h0 : c ν = 0
      · simp [h0]
      · have hle : ν.toCone ≤ ⟨τ, hτ_mem⟩ := hc ν h0
        simp only [map_zsmul, hray_B ν hle, B.repr_self,
          Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        have hne : Sum.inl (ν.toToricRay Φ ⟨τ, hτ_mem⟩ hle) ≠
            (Sum.inl (ρ.toToricRay Φ ⟨τ, hτ_mem⟩ hρ) : ToricRay τ ⊕ Fin l) := by
          intro h
          apply hνρ
          have h1 := congrArg ToricRay.toPointedCone (Sum.inl.inj h)
          simp only [Fan.Ray.toPointedCone_toToricRay] at h1
          exact Subtype.ext (Subtype.ext h1)
        simp [hne]
    · intro h; exact absurd (Finset.mem_univ ρ) h
  funext ρ
  by_cases hρ : ρ.toCone ≤ ⟨τ, hτ_mem⟩
  · have h1 := hcoord c₁ hc₁τ ρ hρ
    have h2 := hcoord c₂ hc₂τ ρ hρ
    rw [heq, h2] at h1
    exact_mod_cast h1.symm
  · have h1 : c₁ ρ = 0 := by by_contra h0; exact hρ (hc₁τ ρ h0)
    have h2 : c₂ ρ = 0 := by by_contra h0; exact hρ (hc₂τ ρ h0)
    rw [h1, h2]

private noncomputable def latticeDecomp (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (y : N) : Φ.Ray → ℕ :=
  Classical.choose (exists_cone_nat_decomp Φ hreg hcomp y)

private lemma latticeDecomp_cone (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete) (y : N) :
    ∃ σ ∈ Φ.cones, ∀ ρ, latticeDecomp Φ hreg hcomp y ρ ≠ 0 → ρ.toCone.1 ≤ σ :=
  (Classical.choose_spec (exists_cone_nat_decomp Φ hreg hcomp y)).1

private lemma latticeDecomp_sum (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete) (y : N) :
    ∑ᶠ ρ : Φ.Ray, (latticeDecomp Φ hreg hcomp y ρ : ℤ) • Φ.rayGenerator ρ = y :=
  (Classical.choose_spec (exists_cone_nat_decomp Φ hreg hcomp y)).2

private lemma latticeDecomp_eq_of_cone (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {y : N} {c : Φ.Ray → ℕ} (hc : ∃ σ ∈ Φ.cones, ∀ ρ, c ρ ≠ 0 → ρ.toCone.1 ≤ σ)
    (hsum : ∑ᶠ ρ : Φ.Ray, (c ρ : ℤ) • Φ.rayGenerator ρ = y) :
    latticeDecomp Φ hreg hcomp y = c :=
  unique_cone_nat_decomp Φ hreg (latticeDecomp_cone Φ hreg hcomp y) hc
    (by rw [latticeDecomp_sum, hsum])

private lemma latticeDecomp_zero (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete) :
    latticeDecomp Φ hreg hcomp 0 = 0 := by
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  obtain ⟨σ, hσ⟩ := hcomp.nonempty_cones
  exact latticeDecomp_eq_of_cone Φ hreg hcomp ⟨σ, hσ, fun _ h ↦ absurd rfl h⟩
    (by rw [finsum_eq_sum_of_fintype]; simp)

private lemma canonicalSupportFunction_latticeDecomp (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) (y : N) :
    Φ.canonicalSupportFunction hreg ⟨i y, mem_support_of_isComplete hcomp (i y)⟩ =
      ∑ᶠ ρ : Φ.Ray, (latticeDecomp Φ hreg hcomp y ρ : ℝ) := by
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  obtain ⟨σ, hσ, hcone⟩ := latticeDecomp_cone Φ hreg hcomp y
  have hy_eq : i y = ∑ ρ : Φ.Ray, (latticeDecomp Φ hreg hcomp y ρ : ℝ) • i (Φ.rayGenerator ρ) := by
    conv_lhs => rw [← latticeDecomp_sum Φ hreg hcomp y, finsum_eq_sum_of_fintype, map_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
  have hyσ : i y ∈ σ := by
    rw [hy_eq]
    refine Submodule.sum_mem σ fun ρ _ ↦ ?_
    by_cases h0 : latticeDecomp Φ hreg hcomp y ρ = 0
    · simp [h0]
    · have hle : ρ.toCone ≤ ⟨σ, hσ⟩ := hcone ρ h0
      exact σ.smul_mem (Nat.cast_nonneg _) (Φ.rayGenerator_mem_of_le hle)
  obtain ⟨m', hm'⟩ := (Φ.canonicalSupportFunction hreg).exists_character σ hσ
  have hm'_coe : ∀ (z : V) (hz : z ∈ σ),
      Φ.canonicalSupportFunction hreg ⟨z, Φ.subset_support hσ hz⟩ =
        Φ.lattice.realCharacter m' z := fun z hz ↦ by
    simpa only [Fan.SupportFunction.toFun_eq_coe] using hm' z hz
  change Φ.canonicalSupportFunction hreg ⟨i y, Φ.subset_support hσ hyσ⟩ = _
  rw [hm'_coe (i y) hyσ, hy_eq, map_sum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  by_cases h0 : latticeDecomp Φ hreg hcomp y ρ = 0
  · simp [h0]
  · have hle : ρ.toCone ≤ ⟨σ, hσ⟩ := hcone ρ h0
    have hval := hm'_coe (i (Φ.rayGenerator ρ)) (Φ.rayGenerator_mem_of_le hle)
    rw [Φ.canonicalSupportFunction_apply_rayGenerator hreg ρ] at hval
    rw [map_smul, smul_eq_mul, ← hval, mul_one]

private lemma padicValRat_eq_sub_factorization {p : ℕ} (hp : p.Prime) (q : ℚ) :
    padicValRat p q =
      ((q.num.natAbs.factorization p : ℕ) : ℤ) - ((q.den.factorization p : ℕ) : ℤ) := by
  rw [padicValRat_def, padicValInt, Nat.factorization_def q.num.natAbs hp,
    Nat.factorization_def q.den hp]

private lemma rat_units_eq_of_sign_and_padicValRat {q₁ q₂ : ℚˣ}
    (hsign : (0 < (q₁ : ℚ)) ↔ (0 < (q₂ : ℚ)))
    (hval : ∀ p : ℕ, p.Prime → padicValRat p (q₁ : ℚ) = padicValRat p (q₂ : ℚ)) :
    q₁ = q₂ := by
  have hq₁ : (q₁ : ℚ) ≠ 0 := q₁.ne_zero
  have hq₂ : (q₂ : ℚ) ≠ 0 := q₂.ne_zero
  let r : ℚ := (q₁ : ℚ) / (q₂ : ℚ)
  have hr_pos : 0 < r := by
    rcases lt_or_gt_of_ne hq₁ with h1 | h1
    · have h2 : (q₂ : ℚ) < 0 := lt_of_le_of_ne (not_lt.1 fun h ↦ not_lt.2 h1.le (hsign.2 h)) hq₂
      exact div_pos_of_neg_of_neg h1 h2
    · exact div_pos h1 (hsign.1 h1)
  have hval_r : ∀ p : ℕ, p.Prime → padicValRat p r = 0 := fun p hp ↦ by
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValRat.div hq₁ hq₂, hval p hp, sub_self]
  have hr_num_pos : 0 < r.num := Rat.num_pos.2 hr_pos
  have hfact_eq : ∀ p : ℕ, p.Prime → r.num.natAbs.factorization p = r.den.factorization p :=
    fun p hp ↦ by
      have h0 := hval_r p hp
      rw [padicValRat_eq_sub_factorization hp r] at h0
      exact_mod_cast sub_eq_zero.1 h0
  have hnodvd_num : ∀ p : ℕ, p.Prime → ¬ p ∣ r.num.natAbs := fun p hp hdvd ↦ by
    have h1 : 1 ≤ r.num.natAbs.factorization p :=
      (hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.2 hr_num_pos.ne')).1 hdvd
    rw [hfact_eq p hp] at h1
    have hdvd_den : p ∣ r.den := (hp.dvd_iff_one_le_factorization r.den_nz).2 h1
    exact hp.not_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd hdvd hdvd_den)
  have hnodvd_den : ∀ p : ℕ, p.Prime → ¬ p ∣ r.den := fun p hp hdvd ↦ by
    have h1 : 1 ≤ r.den.factorization p := (hp.dvd_iff_one_le_factorization r.den_nz).1 hdvd
    rw [← hfact_eq p hp] at h1
    have hdvd_num : p ∣ r.num.natAbs :=
      (hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.2 hr_num_pos.ne')).2 h1
    exact hnodvd_num p hp hdvd_num
  have hnum1 : r.num.natAbs = 1 := by
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    exact hnodvd_num p hp hdvd
  have hden1 : r.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    exact hnodvd_den p hp hdvd
  have hr1 : r = 1 := by
    have hnum_eq : r.num = 1 := by
      have := Int.natAbs_of_nonneg hr_num_pos.le
      omega
    exact Rat.ext (by simp [hnum_eq]) (by simp [hden1])
  exact Units.ext ((div_eq_one_iff_eq hq₂).1 hr1)

private lemma log_nat_eq_finsum_factorization {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) = ∑ᶠ p : Nat.Primes, (n.factorization (p : ℕ) : ℝ) * Real.log (p : ℕ) := by
  classical
  have hsupp : (Function.support fun p : Nat.Primes ↦
      (n.factorization (p : ℕ) : ℝ) * Real.log (p : ℕ)).Finite := by
    refine (n.primeFactors.finite_toSet.preimage Nat.Primes.coe_nat_injective.injOn).subset
      fun p hp ↦ ?_
    by_contra hnot
    apply hp
    have h0 : n.factorization (p : ℕ) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ hnot (Nat.mem_primeFactors.2 ⟨p.2, hdvd, hn⟩)
    simp [h0]
  rw [finsum_eq_sum _ hsupp]
  have hfact : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℕ) : ℝ) ^ (n.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact_mod_cast h.symm
  rw [hfact, Real.log_prod (fun p hp ↦ by
    have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
    positivity)]
  simp_rw [Real.log_pow]
  symm
  refine Finset.sum_bij (fun p _ ↦ (p : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    have hmem := hsupp.mem_toFinset.1 hp
    by_contra hnot
    apply hmem
    have h0 : n.factorization (p : ℕ) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ hnot (Nat.mem_primeFactors.2 ⟨p.2, hdvd, hn⟩)
    simp [h0]
  · intro p₁ _ p₂ _ h; exact Subtype.ext h
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    refine ⟨⟨p, hprime⟩, hsupp.mem_toFinset.2 ?_, rfl⟩
    have hval_pos : 0 < n.factorization p := (hprime.dvd_iff_one_le_factorization hn).1 hdvd
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
    exact mul_ne_zero (Nat.cast_ne_zero.2 hval_pos.ne') hlog_pos.ne'

private lemma log_abs_rat_eq_finsum_padicValRat (q : ℚˣ) :
    Real.log |(q : ℚ)| =
      ∑ᶠ p : Nat.Primes, (padicValRat (p : ℕ) (q : ℚ) : ℝ) * Real.log (p : ℕ) := by
  classical
  have hq : (q : ℚ) ≠ 0 := q.ne_zero
  have hnum_ne : (q : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hq)
  have hden_ne : (q : ℚ).den ≠ 0 := (q : ℚ).den_nz
  have habs : (|((q : ℚ) : ℝ)|) = ((q : ℚ).num.natAbs : ℝ) / ((q : ℚ).den : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos (a := ((q : ℚ).den : ℝ)) (Nat.cast_pos.2 (q : ℚ).pos),
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [show (|(q : ℚ)| : ℝ) = |((q : ℚ) : ℝ)| by exact_mod_cast Rat.cast_abs (q : ℚ),
    habs, Real.log_div (Nat.cast_ne_zero.2 hnum_ne) (Nat.cast_ne_zero.2 hden_ne),
    log_nat_eq_finsum_factorization hnum_ne, log_nat_eq_finsum_factorization hden_ne]
  have hsupp_num : (Function.support fun p : Nat.Primes ↦
      ((q : ℚ).num.natAbs.factorization (p : ℕ) : ℝ) * Real.log (p : ℕ)).Finite := by
    refine ((q : ℚ).num.natAbs.primeFactors.finite_toSet.preimage
      Nat.Primes.coe_nat_injective.injOn).subset fun p hp ↦ ?_
    by_contra hnot
    apply hp
    have h0 : (q : ℚ).num.natAbs.factorization (p : ℕ) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hnot (Nat.mem_primeFactors.2 ⟨p.2, hdvd, hnum_ne⟩)
    simp [h0]
  have hsupp_den : (Function.support fun p : Nat.Primes ↦
      ((q : ℚ).den.factorization (p : ℕ) : ℝ) * Real.log (p : ℕ)).Finite := by
    refine ((q : ℚ).den.primeFactors.finite_toSet.preimage
      Nat.Primes.coe_nat_injective.injOn).subset fun p hp ↦ ?_
    by_contra hnot
    apply hp
    have h0 : (q : ℚ).den.factorization (p : ℕ) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hnot (Nat.mem_primeFactors.2 ⟨p.2, hdvd, hden_ne⟩)
    simp [h0]
  rw [← finsum_sub_distrib hsupp_num hsupp_den]
  congr 1; funext p
  rw [padicValRat_eq_sub_factorization p.2 (q : ℚ)]
  simp only [Int.cast_sub, Int.cast_natCast, sub_mul]

private lemma factorization_finprod_primes {c : Nat.Primes →
    ℕ} (hsupp : (Function.support c).Finite)
    (q : Nat.Primes) :
    (∏ᶠ p : Nat.Primes, (p : ℕ) ^ c p).factorization (q : ℕ) = c q := by
  classical
  have hmsupp : (Function.mulSupport fun p : Nat.Primes ↦ (p : ℕ) ^ c p).Finite :=
    hsupp.subset fun p hp h0 ↦ hp (by simp [h0])
  rw [finprod_eq_prod _ hmsupp,
    Nat.factorization_prod (fun p _ ↦ pow_ne_zero _ p.2.ne_zero),
    finsupp_finset_sum_apply]
  by_cases hq : q ∈ hmsupp.toFinset
  · rw [Finset.sum_eq_single q]
    · simp [Nat.factorization_pow, q.2.factorization_self]
    · intro p _ hpq
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      rw [Nat.factorization_eq_zero_of_not_dvd (fun hdvd ↦ hpq (Subtype.ext
        ((Nat.prime_dvd_prime_iff_eq q.2 p.2).1 hdvd).symm)), mul_zero]
    · intro h; exact absurd hq h
  · rw [Finset.sum_eq_zero]
    · have hq1 : (q : ℕ) ≠ 1 → c q = 0 := by simpa using hq
      exact (hq1 q.2.ne_one).symm
    · intro p hp
      have hpq : p ≠ q := fun h ↦ hq (h ▸ hp)
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      rw [Nat.factorization_eq_zero_of_not_dvd (fun hdvd ↦ hpq (Subtype.ext
        ((Nat.prime_dvd_prime_iff_eq q.2 p.2).1 hdvd).symm)), mul_zero]

private lemma padicValRat_prod_zpow {ι : Type*} (s : Finset ι) {p : ℕ} (hp : p.Prime)
    (u : ι → ℕ) (hu : ∀ a, 0 < u a) (k : ι → ℤ) :
    padicValRat p
        (∏ a ∈ s, ((Units.mk0 ((u a : ℕ) : ℚ) (Nat.cast_ne_zero.2 (hu a).ne') ^ k a : ℚˣ) : ℚ))
      = ∑ a ∈ s, k a * ((u a).factorization p : ℤ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hprod_ne : (∏ b ∈ s, ((Units.mk0 ((u b : ℕ) : ℚ)
        (Nat.cast_ne_zero.2 (hu b).ne') ^ k b : ℚˣ) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun b _ ↦ Units.ne_zero _
    rw [padicValRat.mul (Units.ne_zero _) hprod_ne, ih]
    congr 1
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0,
      padicValRat.zpow ((u a : ℕ) : ℚ), padicValRat.of_nat,
      Nat.factorization_def (u a) hp]

private lemma latticeDecomp_padic_finite_support (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (x : Fin m → ℚˣ) :
    (Function.support fun p : Nat.Primes ↦
      latticeDecomp Φ hreg hcomp
        (∑ j : Fin m, padicValRat (p : ℕ) (x j : ℚ) • b j)).Finite := by
  classical
  let P : Finset ℕ := Finset.univ.biUnion fun j : Fin m ↦
    (x j : ℚ).num.natAbs.primeFactors ∪ (x j : ℚ).den.primeFactors
  refine (P.finite_toSet.preimage Nat.Primes.coe_nat_injective.injOn).subset fun p hp ↦ ?_
  by_contra hpP
  apply hp
  have hval0 : ∀ j : Fin m, padicValRat (p : ℕ) (x j : ℚ) = 0 := fun j ↦ by
    rw [padicValRat_eq_sub_factorization p.2 (x j : ℚ)]
    have hnum : (x j : ℚ).num.natAbs.factorization (p : ℕ) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ hpP (Finset.mem_biUnion.2
        ⟨j, Finset.mem_univ j, Finset.mem_union_left _ (Nat.mem_primeFactors.2
          ⟨p.2, hdvd, Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (x j).ne_zero)⟩)⟩)
    have hden : (x j : ℚ).den.factorization (p : ℕ) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ hpP (Finset.mem_biUnion.2
        ⟨j, Finset.mem_univ j, Finset.mem_union_right _ (Nat.mem_primeFactors.2
          ⟨p.2, hdvd, (x j : ℚ).den_nz⟩)⟩)
    simp [hnum, hden]
  have hsum0 : (∑ j : Fin m, padicValRat (p : ℕ) (x j : ℚ) • b j) = 0 := by
    simp [hval0]
  change latticeDecomp Φ hreg hcomp (∑ j : Fin m, padicValRat (p : ℕ) (x j : ℚ) • b j) = 0
  rw [hsum0, latticeDecomp_zero]

private noncomputable def torsorForwardTuple (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (x : Fin m → ℚˣ) :
    ToricTorsorTuple Φ := by
  have hsupp_all := latticeDecomp_padic_finite_support Φ hreg hcomp b x
  have hsupp_ρ : ∀ ρ : Φ.Ray, (Function.support fun p : Nat.Primes ↦
      latticeDecomp Φ hreg hcomp
        (∑ j : Fin m, padicValRat (p : ℕ) (x j : ℚ) • b j) ρ).Finite := fun ρ ↦
    hsupp_all.subset fun p hp h0 ↦ hp (congrFun h0 ρ)
  refine ⟨fun ρ ↦ ∏ᶠ p : Nat.Primes,
      (p : ℕ) ^ latticeDecomp Φ hreg hcomp
        (∑ j : Fin m, padicValRat (p : ℕ) (x j : ℚ) • b j) ρ, ?_, ?_⟩
  · intro ρ
    have hmsupp : (Function.mulSupport fun p : Nat.Primes ↦
        (p : ℕ) ^ latticeDecomp Φ hreg hcomp
          (∑ j : Fin m, padicValRat (p : ℕ) (x j : ℚ) • b j) ρ).Finite :=
      (hsupp_ρ ρ).subset fun p hp h0 ↦ hp (by simp [h0])
    dsimp only
    rw [finprod_eq_prod _ hmsupp]
    exact Finset.prod_pos fun p _ ↦ pow_pos p.2.pos _
  · intro p hp
    let q : Nat.Primes := ⟨p, hp⟩
    obtain ⟨σ, hσ, hcone⟩ := latticeDecomp_cone Φ hreg hcomp
      (∑ j : Fin m, padicValRat p (x j : ℚ) • b j)
    refine ⟨σ, hσ, fun ρ hdvd ↦ hcone ρ ?_⟩
    have hne0 : (∏ᶠ r : Nat.Primes, (r : ℕ) ^ latticeDecomp Φ hreg hcomp
        (∑ j : Fin m, padicValRat (r : ℕ) (x j : ℚ) • b j) ρ) ≠ 0 := by
      have hmsupp : (Function.mulSupport fun r : Nat.Primes ↦
          (r : ℕ) ^ latticeDecomp Φ hreg hcomp
            (∑ j : Fin m, padicValRat (r : ℕ) (x j : ℚ) • b j) ρ).Finite :=
        (hsupp_ρ ρ).subset fun r hr h0 ↦ hr (by simp [h0])
      rw [finprod_eq_prod _ hmsupp]
      exact (Finset.prod_pos fun r _ ↦ pow_pos r.2.pos _).ne'
    have hpos : 1 ≤ (∏ᶠ r : Nat.Primes, (r : ℕ) ^ latticeDecomp Φ hreg hcomp
        (∑ j : Fin m, padicValRat (r : ℕ) (x j : ℚ) • b j) ρ).factorization p :=
      (hp.dvd_iff_one_le_factorization hne0).1 hdvd
    rw [factorization_finprod_primes (hsupp_ρ ρ) q] at hpos
    exact Nat.pos_iff_ne_zero.1 hpos

private noncomputable def torsorBackward (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (pair : (Fin m → Bool) × ToricTorsorTuple Φ) : Fin m → ℚˣ := fun j ↦
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  (if pair.1 j then (1 : ℚˣ) else (-1 : ℚˣ)) *
    ∏ ρ : Φ.Ray,
      (Units.mk0 ((pair.2.1 ρ : ℕ) : ℚ) (Nat.cast_ne_zero.2 (pair.2.2.1 ρ).ne')) ^
        (b.repr (Φ.rayGenerator ρ) j)

/-- The universal torsor bijection parameterizing rational torus points `T(ℚ) ≃ (Fin m → ℚˣ)` on
a regular complete fan `Φ` with integral basis `b` by sign vectors `Fin m → Bool` and coprime
positive-integer ray tuples `ToricTorsorTuple Φ`. -/
noncomputable def toricTorsorEquiv (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) :
    (Fin m → ℚˣ) ≃ (Fin m → Bool) × ToricTorsorTuple Φ where
  toFun x := (fun j ↦ decide (0 < (x j : ℚ)), torsorForwardTuple Φ hreg hcomp b x)
  invFun := torsorBackward Φ b
  left_inv x := by
    let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
    funext j
    apply rat_units_eq_of_sign_and_padicValRat
    · simp only [torsorBackward, Units.val_mul]
      have hprod_pos : 0 < ((∏ ρ : Φ.Ray,
          (Units.mk0 (((torsorForwardTuple Φ hreg hcomp b x).1 ρ : ℕ) : ℚ)
            (Nat.cast_ne_zero.2 ((torsorForwardTuple Φ hreg hcomp b x).2.1 ρ).ne')) ^
            (b.repr (Φ.rayGenerator ρ) j) : ℚˣ) : ℚ) := by
        change 0 < Units.coeHom ℚ (∏ ρ : Φ.Ray, _)
        rw [map_prod]
        refine Finset.prod_pos fun ρ _ ↦ ?_
        simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0]
        exact zpow_pos (Nat.cast_pos.2 ((torsorForwardTuple Φ hreg hcomp b x).2.1 ρ)) _
      by_cases hx : 0 < (x j : ℚ)
      · simp only [hx, decide_true, ↓reduceIte, Units.val_one, one_mul, iff_true]
        exact hprod_pos
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, Units.val_neg, Units.val_one,
          neg_one_mul, neg_pos, iff_false, not_lt]
        exact hprod_pos.le
    · intro p hp
      have : Fact p.Prime := ⟨hp⟩
      let q : Nat.Primes := ⟨p, hp⟩
      simp only [torsorBackward, Units.val_mul]
      have hsign_val : padicValRat p
          (((if decide (0 < (x j : ℚ)) then (1 : ℚˣ) else (-1 : ℚˣ)) : ℚˣ) : ℚ) = 0 := by
        split_ifs <;> simp
      rw [padicValRat.mul (Units.ne_zero _) (Units.ne_zero _), hsign_val, zero_add]
      have hprod_coe : ((∏ ρ : Φ.Ray,
          (Units.mk0 (((torsorForwardTuple Φ hreg hcomp b x).1 ρ : ℕ) : ℚ)
            (Nat.cast_ne_zero.2 ((torsorForwardTuple Φ hreg hcomp b x).2.1 ρ).ne')) ^
            (b.repr (Φ.rayGenerator ρ) j) : ℚˣ) : ℚ) =
          ∏ ρ : Φ.Ray, (((Units.mk0 (((torsorForwardTuple Φ hreg hcomp b x).1 ρ : ℕ) : ℚ)
            (Nat.cast_ne_zero.2 ((torsorForwardTuple Φ hreg hcomp b x).2.1 ρ).ne') ^
            (b.repr (Φ.rayGenerator ρ) j) : ℚˣ) : ℚ)) :=
        map_prod (Units.coeHom ℚ) _ Finset.univ
      rw [hprod_coe,
        padicValRat_prod_zpow Finset.univ hp _ (torsorForwardTuple Φ hreg hcomp b x).2.1]
      have hsupp : ∀ ρ : Φ.Ray, (Function.support fun r : Nat.Primes ↦
          latticeDecomp Φ hreg hcomp
            (∑ k : Fin m, padicValRat (r : ℕ) (x k : ℚ) • b k) ρ).Finite := fun ρ ↦
        (latticeDecomp_padic_finite_support Φ hreg hcomp b x).subset
          fun r hr h0 ↦ hr (congrFun h0 ρ)
      have hval_u : ∀ ρ : Φ.Ray,
          ((torsorForwardTuple Φ hreg hcomp b x).1 ρ).factorization p =
            latticeDecomp Φ hreg hcomp (∑ k : Fin m, padicValRat p (x k : ℚ) • b k) ρ := fun ρ ↦
        factorization_finprod_primes (hsupp ρ) q
      simp_rw [hval_u]
      let y := ∑ k : Fin m, padicValRat p (x k : ℚ) • b k
      have hy := latticeDecomp_sum Φ hreg hcomp y
      rw [finsum_eq_sum_of_fintype] at hy
      have hrepr : b.repr y j = padicValRat p (x j : ℚ) := by
        simp only [y, map_sum, map_zsmul]
        rw [finsupp_finset_sum_apply]
        simp only [Finsupp.smul_apply, smul_eq_mul, b.repr_self,
          Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [← hrepr, ← hy, map_sum, finsupp_finset_sum_apply]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp only [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]; rfl
  right_inv := fun ⟨ε, u⟩ ↦ by
    let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
    ext j : 2
    · simp only [torsorBackward, Units.val_mul]
      have hprod_pos : 0 < ((∏ ρ : Φ.Ray,
          (Units.mk0 ((u.1 ρ : ℕ) : ℚ) (Nat.cast_ne_zero.2 (u.2.1 ρ).ne')) ^
            (b.repr (Φ.rayGenerator ρ) j) : ℚˣ) : ℚ) := by
        change 0 < Units.coeHom ℚ (∏ ρ : Φ.Ray, _)
        rw [map_prod]
        refine Finset.prod_pos fun ρ _ ↦ ?_
        simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0]
        exact zpow_pos (Nat.cast_pos.2 (u.2.1 ρ)) _
      by_cases hε : ε j = true
      · simp only [hε, ↓reduceIte, Units.val_one, one_mul, decide_eq_true_eq]
        exact hprod_pos
      · have hεf : ε j = false := Bool.eq_false_iff.2 hε
        simp only [hεf, Bool.false_eq_true, ↓reduceIte, Units.val_neg, Units.val_one, neg_one_mul,
          decide_eq_false_iff_not, not_lt]
        exact neg_nonpos.2 hprod_pos.le
    · funext ρ
      change ∏ᶠ p : Nat.Primes, (p : ℕ) ^
          latticeDecomp Φ hreg hcomp
            (∑ j : Fin m, padicValRat (p : ℕ) (torsorBackward Φ b (ε, u) j : ℚ) • b j) ρ = u.1 ρ
      have hdecomp_eq : ∀ p : Nat.Primes,
          latticeDecomp Φ hreg hcomp
            (∑ j : Fin m, padicValRat (p : ℕ) (torsorBackward Φ b (ε, u) j : ℚ) • b j) =
            fun ν ↦ (u.1 ν).factorization (p : ℕ) := fun p ↦ by
        have : Fact (p : ℕ).Prime := ⟨p.2⟩
        apply latticeDecomp_eq_of_cone Φ hreg hcomp
        · obtain ⟨σ, hσ, hcone⟩ := u.2.2 (p : ℕ) p.2
          refine ⟨σ, hσ, fun ν hne ↦ hcone ν ?_⟩
          exact (p.2.dvd_iff_one_le_factorization (u.2.1 ν).ne').2 (Nat.pos_of_ne_zero hne)
        · rw [finsum_eq_sum_of_fintype]
          have hval : ∀ j : Fin m,
              padicValRat (p : ℕ) (torsorBackward Φ b (ε, u) j : ℚ) =
                ∑ ν : Φ.Ray, b.repr (Φ.rayGenerator ν) j * ((u.1 ν).factorization (p : ℕ) : ℤ) :=
            fun j ↦ by
              simp only [torsorBackward, Units.val_mul]
              have hsign_val : padicValRat (p : ℕ)
                  (((if ε j then (1 : ℚˣ) else (-1 : ℚˣ)) : ℚˣ) : ℚ) = 0 := by
                split_ifs <;> simp
              rw [padicValRat.mul (Units.ne_zero _) (Units.ne_zero _), hsign_val, zero_add]
              have hprod_coe : ((∏ ν : Φ.Ray,
                  (Units.mk0 ((u.1 ν : ℕ) : ℚ) (Nat.cast_ne_zero.2 (u.2.1 ν).ne')) ^
                    (b.repr (Φ.rayGenerator ν) j) : ℚˣ) : ℚ) =
                  ∏ ν : Φ.Ray, (((Units.mk0 ((u.1 ν : ℕ) : ℚ) (Nat.cast_ne_zero.2 (u.2.1 ν).ne') ^
                    (b.repr (Φ.rayGenerator ν) j) : ℚˣ) : ℚ)) :=
                map_prod (Units.coeHom ℚ) _ Finset.univ
              rw [hprod_coe, padicValRat_prod_zpow Finset.univ p.2 _ u.2.1]
          simp_rw [hval, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          have hgen : ∑ j : Fin m, (b.repr (Φ.rayGenerator ν) j) • b j = Φ.rayGenerator ν :=
            b.sum_repr (Φ.rayGenerator ν)
          conv_lhs => rw [← hgen, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, mul_comm]
      simp_rw [hdecomp_eq]
      have hmsupp : (Function.mulSupport fun p : Nat.Primes ↦
          (p : ℕ) ^ (u.1 ρ).factorization (p : ℕ)).Finite := by
        refine ((u.1 ρ).primeFactors.finite_toSet.preimage
          Nat.Primes.coe_nat_injective.injOn).subset fun p hp ↦ ?_
        by_contra hnot
        apply hp
        have h0 : (u.1 ρ).factorization (p : ℕ) = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
            hnot (Nat.mem_primeFactors.2 ⟨p.2, hdvd, (u.2.1 ρ).ne'⟩)
        simp [h0]
      rw [finprod_eq_prod _ hmsupp]
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (u.2.1 ρ).ne', Finsupp.prod,
        Nat.support_factorization]
      refine Finset.prod_bij (fun p _ ↦ (p : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro p hp
        have hmem := hmsupp.mem_toFinset.1 hp
        by_contra hnot
        apply hmem
        have h0 : (u.1 ρ).factorization (p : ℕ) = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
            hnot (Nat.mem_primeFactors.2 ⟨p.2, hdvd, (u.2.1 ρ).ne'⟩)
        simp [h0]
      · intro p₁ _ p₂ _ h; exact Subtype.ext h
      · intro p hp
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ∣ u.1 ρ := Nat.dvd_of_mem_primeFactors hp
        refine ⟨⟨p, hprime⟩, hmsupp.mem_toFinset.2 ?_, rfl⟩
        have hpos : 0 < (u.1 ρ).factorization p :=
          (hprime.dvd_iff_one_le_factorization (u.2.1 ρ).ne').1 hdvd
        exact (Nat.one_lt_pow hpos.ne' hprime.one_lt).ne'

/-- The adelic anticanonical toric height of a rational torus point `x : Fin m → ℚˣ` coincides
identically with the universal torsor height of `(toricTorsorEquiv Φ hreg hcomp b x).2.1`. -/
theorem adelicToricHeight_eq_toricTorsorHeight (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (x : Fin m → ℚˣ) :
    Real.exp ((Φ.canonicalSupportFunction hreg)
        ⟨∑ j : Fin m, (-Real.log |(x j : ℚ)|) • i (b j),
          (Φ.isComplete_iff.1 hcomp _).elim fun _ h ↦ Φ.subset_support h.1 h.2⟩) *
      ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((Φ.canonicalSupportFunction hreg)
        ⟨∑ j : Fin m, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i (b j),
          (Φ.isComplete_iff.1 hcomp _).elim fun _ h ↦ Φ.subset_support h.1 h.2⟩) =
      toricTorsorHeight Φ hreg hcomp (toricTorsorEquiv Φ hreg hcomp b x).2.1 := by
  classical
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  rw [toricTorsorHeight_def]
  let u := (toricTorsorEquiv Φ hreg hcomp b x).2.1
  let c : Nat.Primes → Φ.Ray → ℕ := fun p ↦
    latticeDecomp Φ hreg hcomp (∑ j : Fin m, padicValRat (p : ℕ) (x j : ℚ) • b j)
  have hsupp_c : (Function.support c).Finite :=
    latticeDecomp_padic_finite_support Φ hreg hcomp b x
  have hsupp_cρ : ∀ ρ : Φ.Ray, (Function.support fun p : Nat.Primes ↦ c p ρ).Finite := fun ρ ↦
    hsupp_c.subset fun p hp h0 ↦ hp (congrFun h0 ρ)
  have hu_eq : ∀ ρ : Φ.Ray, u ρ = ∏ᶠ p : Nat.Primes, (p : ℕ) ^ c p ρ := fun _ ↦ rfl
  have hval_u : ∀ (p : Nat.Primes) (ρ : Φ.Ray), (u ρ).factorization (p : ℕ) = c p ρ := fun p ρ ↦
    factorization_finprod_primes (hsupp_cρ ρ) p
  have harch_vec : (∑ j : Fin m, (-Real.log |(x j : ℚ)|) • i (b j)) =
      -∑ᶠ ρ : Φ.Ray, Real.log (u ρ : ℝ) • i (Φ.rayGenerator ρ) := by
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_neg_distrib]
    have hlog_u : ∀ ρ : Φ.Ray,
        Real.log (u ρ : ℝ) = ∑ᶠ p : Nat.Primes, (c p ρ : ℝ) * Real.log (p : ℕ) := fun ρ ↦ by
      rw [log_nat_eq_finsum_factorization ((toricTorsorEquiv Φ hreg hcomp b x).2.2.1 ρ).ne']
      congr 1; funext p; rw [hval_u p ρ]
    have hlog_x : ∀ j : Fin m,
        Real.log |(x j : ℚ)| =
          ∑ ρ : Φ.Ray, (b.repr (Φ.rayGenerator ρ) j : ℝ) * Real.log (u ρ : ℝ) := fun j ↦ by
      rw [log_abs_rat_eq_finsum_padicValRat (x j)]
      have hpadic : ∀ p : Nat.Primes,
          (padicValRat (p : ℕ) (x j : ℚ) : ℝ) =
            ∑ ρ : Φ.Ray, (b.repr (Φ.rayGenerator ρ) j : ℝ) * (c p ρ : ℝ) := fun p ↦ by
        let y := ∑ k : Fin m, padicValRat (p : ℕ) (x k : ℚ) • b k
        have hrepr : b.repr y j = padicValRat (p : ℕ) (x j : ℚ) := by
          simp only [y, map_sum, map_zsmul]
          rw [finsupp_finset_sum_apply]
          simp only [Finsupp.smul_apply, smul_eq_mul, b.repr_self,
            Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
        have hy := latticeDecomp_sum Φ hreg hcomp y
        rw [finsum_eq_sum_of_fintype] at hy
        have hZ : padicValRat (p : ℕ) (x j : ℚ) =
            ∑ ρ : Φ.Ray, b.repr (Φ.rayGenerator ρ) j * (c p ρ : ℤ) := by
          rw [← hrepr, ← hy, map_sum, finsupp_finset_sum_apply]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          simp only [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]; rfl
        exact_mod_cast hZ
      simp_rw [hpadic, Finset.sum_mul, mul_assoc]
      have hfin : ∀ ρ : Φ.Ray, (Function.support fun p : Nat.Primes ↦
          (b.repr (Φ.rayGenerator ρ) j : ℝ) * ((c p ρ : ℝ) * Real.log (p : ℕ))).Finite :=
        fun ρ ↦ (hsupp_cρ ρ).subset fun p hp h0 ↦ hp (by simp [h0])
      rw [finsum_sum_comm Finset.univ _ (fun ρ _ ↦ hfin ρ)]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [hlog_u ρ, mul_finsum]
    simp_rw [hlog_x, ← Finset.sum_neg_distrib, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hgen : ∑ j : Fin m, (b.repr (Φ.rayGenerator ρ) j : ℝ) • i (b j) =
        i (Φ.rayGenerator ρ) := by
      have hZ : ∑ j : Fin m, b.repr (Φ.rayGenerator ρ) j • b j = Φ.rayGenerator ρ :=
        b.sum_repr (Φ.rayGenerator ρ)
      conv_rhs => rw [← hZ, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    rw [← neg_smul, ← hgen, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]; congr 1; ring
  have hnonarch : ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((Φ.canonicalSupportFunction hreg)
        ⟨∑ j : Fin m, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i (b j),
          (Φ.isComplete_iff.1 hcomp _).elim fun _ h ↦ Φ.subset_support h.1 h.2⟩) =
      ∏ᶠ ρ : Φ.Ray, (u ρ : ℝ) := by
    have hterm : ∀ p : Nat.Primes,
        ((p : ℕ) : ℝ) ^ ((Φ.canonicalSupportFunction hreg)
          ⟨∑ j : Fin m, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i (b j),
            mem_support_of_isComplete hcomp _⟩) =
          ∏ ρ : Φ.Ray, ((p : ℕ) : ℝ) ^ (c p ρ) := fun p ↦ by
      let y := ∑ j : Fin m, padicValRat (p : ℕ) (x j : ℚ) • b j
      have hiy : i y = ∑ j : Fin m, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i (b j) := by
        simp only [y, map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
      have hψ : Φ.canonicalSupportFunction hreg
          ⟨∑ j : Fin m, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i (b j),
            mem_support_of_isComplete hcomp _⟩ = ∑ ρ : Φ.Ray, (c p ρ : ℝ) := by
        have hpt : (⟨∑ j : Fin m, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i (b j),
            mem_support_of_isComplete hcomp _⟩ : Φ.support) =
            ⟨i y, mem_support_of_isComplete hcomp (i y)⟩ := Subtype.ext hiy.symm
        rw [hpt, canonicalSupportFunction_latticeDecomp Φ hreg hcomp y, finsum_eq_sum_of_fintype]
      rw [hψ, Real.rpow_sum_of_pos (Nat.cast_pos.2 p.2.pos)]
      refine Finset.prod_congr rfl fun ρ _ ↦ Real.rpow_natCast _ _
    simp_rw [hterm]
    have hfin_m : ∀ ρ : Φ.Ray, (Function.mulSupport fun p : Nat.Primes ↦
        ((p : ℕ) : ℝ) ^ c p ρ).Finite := fun ρ ↦
      (hsupp_cρ ρ).subset fun p hp h0 ↦ hp (by simp [h0])
    rw [finprod_prod_comm Finset.univ _ (fun ρ _ ↦ hfin_m ρ), finprod_eq_prod_of_fintype]
    refine Finset.prod_congr rfl fun ρ _ ↦ ?_
    rw [hu_eq ρ]
    have hfin_nat : (Function.mulSupport fun p : Nat.Primes ↦ (p : ℕ) ^ c p ρ).Finite :=
      (hsupp_cρ ρ).subset fun p hp h0 ↦ hp (by simp [h0])
    rw [finprod_eq_prod _ (hfin_m ρ), finprod_eq_prod _ hfin_nat, Nat.cast_prod]
    have hset : (hfin_m ρ).toFinset = hfin_nat.toFinset := by
      ext p
      simp only [Set.Finite.mem_toFinset, Function.mem_mulSupport, ne_eq]
      exact not_congr (by exact_mod_cast Iff.rfl)
    rw [hset]
    refine Finset.prod_congr rfl fun p _ ↦ by norm_cast
  have harch : Real.exp ((Φ.canonicalSupportFunction hreg)
        ⟨∑ j : Fin m, (-Real.log |(x j : ℚ)|) • i (b j),
          (Φ.isComplete_iff.1 hcomp _).elim fun _ h ↦ Φ.subset_support h.1 h.2⟩) =
      Real.exp ((Φ.canonicalSupportFunction hreg)
        ⟨-∑ᶠ ρ : Φ.Ray, Real.log (u ρ : ℝ) • i (Φ.rayGenerator ρ),
          (Φ.isComplete_iff.1 hcomp _).elim fun _ h ↦ Φ.subset_support h.1 h.2⟩) := by
    congr 2; exact Subtype.ext harch_vec
  rw [harch, hnonarch]

end TorsorEquiv

/-! ### 3. Counting Function and Northcott Finiteness -/

section TorsorCount

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The number of universal torsor tuples `u ∈ ToricTorsorTuple Φ` of torsor height at most `B`. -/
noncomputable def toricTorsorCount (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (B : ℝ) : ℕ :=
  Nat.card {u : ToricTorsorTuple Φ | toricTorsorHeight Φ hreg hcomp u.1 ≤ B}

/-- Definitional unfolding of `toricTorsorCount`. -/
theorem toricTorsorCount_def (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete) (B : ℝ) :
    toricTorsorCount Φ hreg hcomp B =
      Nat.card {u : ToricTorsorTuple Φ | toricTorsorHeight Φ hreg hcomp u.1 ≤ B} := (rfl)

/-- For every bound `B : ℝ`, only finitely many universal torsor tuples have torsor height at most
`B`. -/
theorem finite_toricTorsorHeight_le (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (B : ℝ) :
    {u : ToricTorsorTuple Φ | toricTorsorHeight Φ hreg hcomp u.1 ≤ B}.Finite := by
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  let box : Set (Φ.Ray → ℕ) := Set.univ.pi fun _ ↦ Set.Iic ⌊B⌋₊
  have hbox : box.Finite := Set.Finite.pi fun _ ↦ Set.finite_Iic ⌊B⌋₊
  refine (hbox.preimage Subtype.val_injective.injOn).subset fun u hu ρ _ ↦ ?_
  have hle_prod_nat : u.1 ρ ≤ ∏ ν : Φ.Ray, u.1 ν :=
    Finset.single_le_prod (fun ν _ ↦ u.2.1 ν) (Finset.mem_univ ρ)
  have hle_prod : (u.1 ρ : ℝ) ≤ ∏ᶠ ν : Φ.Ray, (u.1 ν : ℝ) := by
    rw [finprod_eq_prod_of_fintype]
    exact_mod_cast hle_prod_nat
  have hle_B : (u.1 ρ : ℝ) ≤ B :=
    hle_prod.trans ((prod_le_toricTorsorHeight Φ hreg hcomp u.2).trans hu)
  exact Nat.le_floor hle_B

/-- The universal torsor counting function is monotone in the height bound `B`. -/
theorem monotone_toricTorsorCount (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete) :
    Monotone (toricTorsorCount Φ hreg hcomp) := fun B₁ B₂ hB ↦ by
  rw [toricTorsorCount_def, toricTorsorCount_def]
  have hfin : Finite {u : ToricTorsorTuple Φ | toricTorsorHeight Φ hreg hcomp u.1 ≤ B₂} :=
    (finite_toricTorsorHeight_le Φ hreg hcomp B₂).to_subtype
  exact Nat.card_mono (Set.finite_coe_iff.1 hfin) fun u hu ↦ le_trans hu hB

end TorsorCount

/-! ### 4. Toric Height Zeta Function and Mellin–Laplace Identity -/

section HeightZeta

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The toric height zeta function `Z(s) = ∑' u : ToricTorsorTuple Φ, H(u)^{-s}` of a regular
complete fan `Φ`. -/
noncomputable def toricHeightZeta (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (s : ℂ) : ℂ :=
  ∑' u : ToricTorsorTuple Φ, ((toricTorsorHeight Φ hreg hcomp u.1 : ℝ) : ℂ) ^ (-s)

/-- Definitional unfolding of `toricHeightZeta`. -/
theorem toricHeightZeta_def (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete) (s : ℂ) :
    toricHeightZeta Φ hreg hcomp s =
      ∑' u : ToricTorsorTuple Φ, ((toricTorsorHeight Φ hreg hcomp u.1 : ℝ) : ℂ) ^ (-s) := (rfl)

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) {r : ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) : (∏ a ∈ s, f a) ^ r = ∏ a ∈ s, (f a) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma summable_fin_prod_nonneg (n : ℕ) {g : ℕ →
    ℝ} (hg0 : ∀ k, 0 ≤ g k) (hsum : Summable g) :
    Summable (fun f : Fin n → ℕ ↦ ∏ a : Fin n, g (f a)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    let E : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        left_inv := fun ⟨a, f⟩ ↦ Prod.ext rfl (funext fun j ↦ rfl)
        right_inv := fun f ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j }
    have hprod : Summable (fun p : ℕ × (Fin n → ℕ) ↦ g p.1 * ∏ a : Fin n, g (p.2 a)) :=
      Summable.mul_of_nonneg hsum ih hg0 fun f ↦ Finset.prod_nonneg fun a _ ↦ hg0 (f a)
    have hcomp : (fun f : Fin (n + 1) → ℕ ↦ ∏ a : Fin (n + 1), g (f a)) =
        (fun p : ℕ × (Fin n → ℕ) ↦ g p.1 * ∏ a : Fin n, g (p.2 a)) ∘ E.symm := by
      funext f
      simp only [Function.comp_apply, E, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ]
    rw [hcomp]
    exact hprod.comp_injective E.symm.injective

private lemma summable_pi_prod_nonneg {ι : Type*} [Fintype ι] {g : ℕ → ℝ}
    (hg0 : ∀ n, 0 ≤ g n) (hsum : Summable g) :
    Summable (fun f : ι → ℕ ↦ ∏ a : ι, g (f a)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let E : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) e
  have hcomp : (fun f : ι → ℕ ↦ ∏ a : ι, g (f a)) =
      (fun h : Fin (Fintype.card ι) → ℕ ↦ ∏ k : Fin (Fintype.card ι), g (h k)) ∘ E := by
    funext f
    simp only [Function.comp_apply, E]
    exact Fintype.prod_equiv e _ _ fun a ↦ by simp
  rw [hcomp]
  exact (summable_fin_prod_nonneg (Fintype.card ι) hg0 hsum).comp_injective E.injective

private lemma norm_toricTorsorHeight_cpow_le (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {s : ℂ} (hs : 1 < s.re) (u : ToricTorsorTuple Φ) :
    ‖((toricTorsorHeight Φ hreg hcomp u.1 : ℝ) : ℂ) ^ (-s)‖ ≤
      ∏ᶠ ρ : Φ.Ray, (u.1 ρ : ℝ) ^ (-s.re) := by
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  have hpos := toricTorsorHeight_pos Φ hreg hcomp u.2
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re, finprod_eq_prod_of_fintype]
  have hprod_pos : 0 < ∏ ρ : Φ.Ray, (u.1 ρ : ℝ) :=
    Finset.prod_pos fun ρ _ ↦ Nat.cast_pos.2 (u.2.1 ρ)
  have hle : ∏ ρ : Φ.Ray, (u.1 ρ : ℝ) ≤ toricTorsorHeight Φ hreg hcomp u.1 := by
    simpa only [finprod_eq_prod_of_fintype] using prod_le_toricTorsorHeight Φ hreg hcomp u.2
  calc (toricTorsorHeight Φ hreg hcomp u.1) ^ (-s.re)
      ≤ (∏ ρ : Φ.Ray, (u.1 ρ : ℝ)) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos hprod_pos hle (by linarith)
    _ = ∏ ρ : Φ.Ray, (u.1 ρ : ℝ) ^ (-s.re) :=
        finset_prod_rpow Finset.univ _ fun ρ _ ↦ Nat.cast_nonneg _

private lemma summable_finprod_pi_nonneg {ι : Type*} [Finite ι] {g : ℕ → ℝ}
    (hg0 : ∀ n, 0 ≤ g n) (hsum : Summable g) :
    Summable (fun f : ι → ℕ ↦ ∏ᶠ a : ι, g (f a)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simpa only [finprod_eq_prod_of_fintype] using summable_pi_prod_nonneg (ι := ι) hg0 hsum

/-- The toric height zeta series converges absolutely on `{s : ℂ | 1 < s.re}`. -/
theorem summable_toricHeightZeta (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun u : ToricTorsorTuple Φ ↦
      ((toricTorsorHeight Φ hreg hcomp u.1 : ℝ) : ℂ) ^ (-s)) := by
  have hg_sum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-s.re)) :=
    (Real.summable_nat_rpow_inv.2 hs).congr fun n ↦ by rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hpi_sum : Summable (fun f : Φ.Ray → ℕ ↦ ∏ᶠ ρ : Φ.Ray, (f ρ : ℝ) ^ (-s.re)) :=
    summable_finprod_pi_nonneg (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _) hg_sum
  have hsub_sum : Summable (fun u : ToricTorsorTuple Φ ↦ ∏ᶠ ρ : Φ.Ray, (u.1 ρ : ℝ) ^ (-s.re)) :=
    hpi_sum.subtype (· ∈ ToricTorsorTuple Φ)
  exact Summable.of_norm_bounded hsub_sum (norm_toricTorsorHeight_cpow_le Φ hreg hcomp hs)

private lemma restrict_Ioi_zero_restrict_Ici {t : ℝ} (ht : 0 ≤ t) :
    (volume.restrict (Set.Ioi (0 : ℝ))).restrict (Set.Ici t) = volume.restrict (Set.Ioi t) := by
  rw [Measure.restrict_restrict measurableSet_Ici]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have heq : Set.Ici (0 : ℝ) ∩ Set.Ioi 0 = Set.Ioi 0 :=
      Set.ext fun x ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_lt h, h⟩⟩
    rw [heq]
  · have heq : Set.Ici t ∩ Set.Ioi 0 = Set.Ici t :=
      Set.ext fun x ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_lt_of_le ht_pos h⟩⟩
    rw [heq, restrict_Ioi_eq_restrict_Ici]

private noncomputable def torsorStepTerm (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (s : ℂ) (u : ToricTorsorTuple Φ) (T : ℝ) : ℂ :=
  Set.indicator (Set.Ici (Real.log (toricTorsorHeight Φ hreg hcomp u.1)))
    (fun y ↦ Complex.exp (-s * y)) T

private lemma tsum_torsorStepTerm_eq (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (s : ℂ) (T : ℝ) :
    (∑' u : ToricTorsorTuple Φ, torsorStepTerm Φ hreg hcomp s u T) =
      ((toricTorsorCount Φ hreg hcomp (Real.exp T) : ℝ) : ℂ) * Complex.exp (-s * T) := by
  have hfin := finite_toricTorsorHeight_le Φ hreg hcomp (Real.exp T)
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · have hsum : ∑ u ∈ hfin.toFinset, torsorStepTerm Φ hreg hcomp s u T =
        ∑ _u ∈ hfin.toFinset, Complex.exp (-s * T) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hle : toricTorsorHeight Φ hreg hcomp u.1 ≤ Real.exp T := hfin.mem_toFinset.1 hu
      have hlog : Real.log (toricTorsorHeight Φ hreg hcomp u.1) ≤ T :=
        (Real.log_le_iff_le_exp (toricTorsorHeight_pos Φ hreg hcomp u.2)).2 hle
      simp only [torsorStepTerm, Set.indicator_of_mem (Set.mem_Ici.2 hlog)]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, toricTorsorCount_def,
      Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
    norm_cast
  · intro u hu
    have hgt : Real.exp T < toricTorsorHeight Φ hreg hcomp u.1 :=
      lt_of_not_ge (fun hle ↦ hu (hfin.mem_toFinset.2 hle))
    have hlt : T < Real.log (toricTorsorHeight Φ hreg hcomp u.1) :=
      (Real.lt_log_iff_exp_lt (toricTorsorHeight_pos Φ hreg hcomp u.2)).2 hgt
    simp only [torsorStepTerm,
      Set.indicator_of_notMem (show T ∉ Set.Ici (Real.log (toricTorsorHeight Φ hreg hcomp u.1)) by
        simp [hlt])]

private lemma integrableOn_and_integral_torsorStepTerm (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {s : ℂ} (hs : 0 < s.re) (u : ToricTorsorTuple Φ) :
    IntegrableOn (torsorStepTerm Φ hreg hcomp s u) (Set.Ioi 0) ∧
      (∫ T in Set.Ioi 0, torsorStepTerm Φ hreg hcomp s u T) =
        ((toricTorsorHeight Φ hreg hcomp u.1 : ℝ) : ℂ) ^ (-s) / s ∧
      (∫ T in Set.Ioi 0, ‖torsorStepTerm Φ hreg hcomp s u T‖) =
        ‖((toricTorsorHeight Φ hreg hcomp u.1 : ℝ) : ℂ) ^ (-s)‖ / s.re := by
  let H := toricTorsorHeight Φ hreg hcomp u.1
  have hH_one : 1 ≤ H := one_le_toricTorsorHeight Φ hreg hcomp u.2
  have hH_pos : 0 < H := toricTorsorHeight_pos Φ hreg hcomp u.2
  have hlog_nn : 0 ≤ Real.log H := Real.log_nonneg hH_one
  have hint_cexp : IntegrableOn (fun y : ℝ ↦ Complex.exp (-s * y)) (Set.Ioi (Real.log H)) := by
    have hb := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) (Real.log H)
    refine hb.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    rw [Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp
  have hstep_eq : torsorStepTerm Φ hreg hcomp s u =
      Set.indicator (Set.Ici (Real.log H)) (fun y : ℝ ↦ Complex.exp (-s * y)) := rfl
  have hint_step : IntegrableOn (torsorStepTerm Φ hreg hcomp s u) (Set.Ioi 0) := by
    rw [hstep_eq, IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
      restrict_Ioi_zero_restrict_Ici hlog_nn]
    exact hint_cexp
  have hexp_log : Complex.exp (-s * (Real.log H : ℂ)) = (H : ℂ) ^ (-s) := by
    have hHC : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hH_pos.ne'
    rw [Complex.cpow_def_of_ne_zero hHC, Complex.ofReal_log hH_pos.le, mul_comm]
  have hval : (∫ T in Set.Ioi 0, torsorStepTerm Φ hreg hcomp s u T) = (H : ℂ) ^ (-s) / s := by
    rw [hstep_eq, integral_indicator measurableSet_Ici,
      restrict_Ioi_zero_restrict_Ici hlog_nn,
      integral_exp_mul_complex_Ioi (by simp [hs]) (Real.log H), neg_div_neg_eq, hexp_log]
  have hnorm : (∫ T in Set.Ioi 0, ‖torsorStepTerm Φ hreg hcomp s u T‖) =
      ‖(H : ℂ) ^ (-s)‖ / s.re := by
    have hfun : (fun T : ℝ ↦ ‖torsorStepTerm Φ hreg hcomp s u T‖) =
        Set.indicator (Set.Ici (Real.log H)) (fun y : ℝ ↦ Real.exp (-s.re * y)) := by
      ext T
      simp only [torsorStepTerm, norm_indicator_eq_indicator_norm]
      congr 1 with y
      rw [Complex.norm_exp]
      simp
    have hexp_re : Real.exp (-s.re * Real.log H) = H ^ (-s.re) := by
      rw [Real.rpow_def_of_pos hH_pos, mul_comm]
    rw [hfun, integral_indicator measurableSet_Ici, restrict_Ioi_zero_restrict_Ici hlog_nn,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hs) (Real.log H), neg_div_neg_eq, hexp_re,
      Complex.norm_cpow_eq_rpow_re_of_pos hH_pos, Complex.neg_re]
  exact ⟨hint_step, hval, hnorm⟩

/-- For every `σ > 1`, `T ↦ exp (-σ * T) * toricTorsorCount Φ hreg hcomp (exp T)` is integrable
on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_toricTorsorCount (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun T : ℝ ↦
      Real.exp (-σ * T) * (toricTorsorCount Φ hreg hcomp (Real.exp T) : ℝ)) (Set.Ioi 0) := by
  let _ : Countable Φ.Ray := Finite.to_countable
  have hS_mono : Monotone (fun T : ℝ ↦ (toricTorsorCount Φ hreg hcomp (Real.exp T) : ℝ)) :=
    fun T₁ T₂ hT ↦ Nat.cast_le.2 (monotone_toricTorsorCount Φ hreg hcomp (Real.exp_le_exp.2 hT))
  have hmeas : Measurable (fun T : ℝ ↦
      Real.exp (-σ * T) * (toricTorsorCount Φ hreg hcomp (Real.exp T) : ℝ)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      hS_mono.measurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hstep := fun u ↦
    integrableOn_and_integral_torsorStepTerm Φ hreg hcomp (s := (σ : ℂ)) (by simp; linarith) u
  have hsum_zeta : Summable (fun u : ToricTorsorTuple Φ ↦
      ((toricTorsorHeight Φ hreg hcomp u.1 : ℝ) : ℂ) ^ (-(σ : ℂ))) :=
    summable_toricHeightZeta Φ hreg hcomp (by simp [hσ])
  have hnorm_sum : Summable (fun u : ToricTorsorTuple Φ ↦
      ∫ T in Set.Ioi 0, ‖torsorStepTerm Φ hreg hcomp (σ : ℂ) u T‖) := by
    simp_rw [fun u ↦ (hstep u).2.2, Complex.ofReal_re]
    exact hsum_zeta.norm.div_const σ
  have hlhs_eq : (∫⁻ T in Set.Ioi 0,
        ‖Real.exp (-σ * T) * (toricTorsorCount Φ hreg hcomp (Real.exp T) : ℝ)‖ₑ) =
      ∫⁻ T in Set.Ioi 0, ‖∑' u : ToricTorsorTuple Φ,
        torsorStepTerm Φ hreg hcomp (σ : ℂ) u T‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun T _ ↦ ?_
    rw [tsum_torsorStepTerm_eq Φ hreg hcomp (σ : ℂ) T]
    have hexp : Complex.exp (-(σ : ℂ) * (T : ℂ)) = (Real.exp (-σ * T) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp, ← Complex.ofReal_mul, mul_comm _ (Real.exp (-σ * T)), eNorm_eq_nnNorm,
      eNorm_eq_nnNorm, Complex.nnNorm_real]
  rw [hlhs_eq]
  calc
    (∫⁻ T in Set.Ioi 0, ‖∑' u : ToricTorsorTuple Φ,
          torsorStepTerm Φ hreg hcomp (σ : ℂ) u T‖ₑ) ≤
        ∫⁻ T in Set.Ioi 0, ∑' u : ToricTorsorTuple Φ,
          ‖torsorStepTerm Φ hreg hcomp (σ : ℂ) u T‖ₑ :=
      lintegral_mono fun T ↦ eNorm_tsum_le_tsum_eNorm
    _ = ∑' u : ToricTorsorTuple Φ, ∫⁻ T in Set.Ioi 0,
          ‖torsorStepTerm Φ hreg hcomp (σ : ℂ) u T‖ₑ :=
      lintegral_tsum fun u ↦ (hstep u).1.1.aemeasurable.eNorm
    _ < ⊤ := by
      have heq : (fun u : ToricTorsorTuple Φ ↦ ∫⁻ T in Set.Ioi 0,
            ‖torsorStepTerm Φ hreg hcomp (σ : ℂ) u T‖ₑ) =
          fun u : ToricTorsorTuple Φ ↦
            ‖∫ T in Set.Ioi 0, ‖torsorStepTerm Φ hreg hcomp (σ : ℂ) u T‖‖ₑ := by
        ext u
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hstep u).1,
          Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      rw [heq, lt_top_iff_ne_top]
      exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hnorm_sum.abs)

/-- Mellin–Laplace transform identity for the universal torsor counting function: for all `s : ℂ`
with `1 < s.re`,
`∫_{0}^{∞} toricTorsorCount Φ hreg hcomp (exp T) * exp (-s * T) dT =`
`toricHeightZeta Φ hreg hcomp s / s`. -/
theorem laplace_toricTorsorCount_eq (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {s : ℂ} (hs : 1 < s.re) :
    (∫ T : ℝ in Set.Ioi 0,
        ((toricTorsorCount Φ hreg hcomp (Real.exp T) : ℝ) : ℂ) * Complex.exp (-s * T)) =
      toricHeightZeta Φ hreg hcomp s / s := by
  let _ : Countable Φ.Ray := Finite.to_countable
  have hs0 : 0 < s.re := by linarith
  have hstep := fun u ↦ integrableOn_and_integral_torsorStepTerm Φ hreg hcomp hs0 u
  have hsum_zeta := summable_toricHeightZeta Φ hreg hcomp hs
  have hnorm_sum : Summable (fun u : ToricTorsorTuple Φ ↦
      ∫ T in Set.Ioi 0, ‖torsorStepTerm Φ hreg hcomp s u T‖) := by
    simp_rw [fun u ↦ (hstep u).2.2]
    exact hsum_zeta.norm.div_const s.re
  have hhas_int := hasSum_integral_of_summable_integral_norm (fun u ↦ (hstep u).1) hnorm_sum
  simp_rw [fun u ↦ (hstep u).2.1] at hhas_int
  have hcongr : (∫ T : ℝ in Set.Ioi 0, ∑' u : ToricTorsorTuple Φ,
        torsorStepTerm Φ hreg hcomp s u T) =
      ∫ T : ℝ in Set.Ioi 0,
        ((toricTorsorCount Φ hreg hcomp (Real.exp T) : ℝ) : ℂ) * Complex.exp (-s * T) :=
    setIntegral_congr_fun measurableSet_Ioi fun T _ ↦ tsum_torsorStepTerm_eq Φ hreg hcomp s T
  rw [hcongr] at hhas_int
  rw [toricHeightZeta_def]
  exact hhas_int.unique (hsum_zeta.hasSum.div_const s)

end HeightZeta

end PaperLib.AlgebraicGeometry.Toric
