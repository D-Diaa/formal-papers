module

public import PaperLib.AlgebraicGeometry.Endomorphism.DynamicalMordellLang
import PaperLib.AlgebraicGeometry.Morphisms.EtaleDML.PadicAtlas
import PaperLib.AlgebraicGeometry.Morphisms.EtaleDML.SmoothChart
import PaperLib.AlgebraicGeometry.Morphisms.EtaleDML.SmoothReduction
import PaperLib.NumberTheory.Padics.CasselsEmbedding

/-!
# $p$-Adic Smooth Atlas Lifting and Étale Dynamical Mordell–Lang over `ℂ`

This module lifts the finite complex smooth étale atlas (`SmoothChart.lean`) to a `PadicAtlas`
(`PadicAtlas.lean`) via the ring-level Cassels $p$-adic embedding (`CasselsEmbedding.lean`),
establishes exact orbit correspondence on the localized Cassels subring, and combines this with
the Noetherian smooth reduction (`SmoothReduction.lean`) to prove the Bell–Ghioca–Tucker étale
Dynamical Mordell–Lang theorem over `ℂ` under standard Lean axioms.

## Main results

* `PaperLib.EtaleDML.hasDMLProperty_of_etale_smooth`: every étale `ℂ`-endomorphism of a smooth
  finite-type `ℂ`-scheme satisfies `HasDMLProperty ℂ`.
* `PaperLib.EtaleDML.hasDMLProperty_of_etale_complex`: every étale `ℂ`-endomorphism of any
  finite-type `ℂ`-scheme satisfies `HasDMLProperty ℂ`.

## References

* J. P. Bell, D. Ghioca, and T. J. Tucker, *The dynamical Mordell-Lang problem for étale maps*,
  Amer. J. Math. **132** (2010), no. 6, 1655–1675, Theorem 1.3, `doi:10.1353/ajm.2010.a404144`.
* J. P. Bell, D. Ghioca, and T. J. Tucker, *The Dynamical Mordell–Lang Conjecture*,
  Mathematical Surveys and Monographs **210**, American Mathematical Society, Providence, RI,
  2016, `doi:10.1090/surv/210`.
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace PaperLib.EtaleDML

open PaperLib.AlgebraicGeometry (chartAlgebra StandardSmoothChart EtaleTransition homogEval
  jacNumPoly homogEval_map jacNumPoly_map ptEval ptEval_ne_zero_iff_mem_basicOpen
  ptEval_transition exists_closed_defining_polys)

attribute [local instance] chartAlgebra

/-! ### 1. Localized Cassels subring and polynomial lifting -/

private def casselsLocSubring {p : ℕ} [Fact p.Prime] (T : Finset ℂ)
    (σ : Algebra.adjoin ℤ (T : Set ℂ) →+* ℤ_[p]) : Subring ℂ where
  carrier := {z : ℂ | ∃ a b : Algebra.adjoin ℤ (T : Set ℂ), IsUnit (σ b) ∧ z = (a : ℂ) / (b : ℂ)}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
    have hne₁ : (b₁ : ℂ) ≠ 0 := fun h0 ↦
      not_isUnit_zero (by have hb0 : b₁ = 0 := Subtype.ext h0; rwa [hb0, map_zero] at hb₁)
    have hne₂ : (b₂ : ℂ) ≠ 0 := fun h0 ↦
      not_isUnit_zero (by have hb0 : b₂ = 0 := Subtype.ext h0; rwa [hb0, map_zero] at hb₂)
    refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact hb₁.mul hb₂, ?_⟩
    push_cast
    rw [div_add_div _ _ hne₁ hne₂]
    ring
  neg_mem' := by
    rintro _ ⟨a, b, hb, rfl⟩
    exact ⟨-a, b, hb, by push_cast; rw [neg_div]⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
    refine ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact hb₁.mul hb₂, ?_⟩
    push_cast
    rw [div_mul_div_comm]

private lemma casselsLocSubring_val_ne_zero {p : ℕ} [Fact p.Prime] {T : Finset ℂ}
    {σ : Algebra.adjoin ℤ (T : Set ℂ) →+* ℤ_[p]}
    {b : Algebra.adjoin ℤ (T : Set ℂ)} (hb : IsUnit (σ b)) : (b : ℂ) ≠ 0 := by
  intro h0
  have hb0 : b = 0 := Subtype.ext h0
  rw [hb0, map_zero] at hb
  exact not_isUnit_zero hb

private noncomputable def casselsLocFun {p : ℕ} [Fact p.Prime] (T : Finset ℂ)
    (σ : Algebra.adjoin ℤ (T : Set ℂ) →+* ℤ_[p]) (z : casselsLocSubring T σ) : ℤ_[p] :=
  let a := Classical.choose z.2
  let hb := (Classical.choose_spec (Classical.choose_spec z.2)).1
  σ a * ((hb.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])

private lemma casselsLocFun_eq {p : ℕ} [Fact p.Prime] {T : Finset ℂ}
    {σ : Algebra.adjoin ℤ (T : Set ℂ) →+* ℤ_[p]}
    (z : casselsLocSubring T σ) (a b : Algebra.adjoin ℤ (T : Set ℂ))
    (hb : IsUnit (σ b)) (hz : (z : ℂ) = (a : ℂ) / (b : ℂ)) :
    casselsLocFun T σ z = σ a * ((hb.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
  dsimp only [casselsLocFun]
  set a₀ := Classical.choose z.2
  set b₀ := Classical.choose (Classical.choose_spec z.2)
  have hspec := Classical.choose_spec (Classical.choose_spec z.2)
  have hb₀ : IsUnit (σ b₀) := hspec.1
  have hz₀ : (z : ℂ) = (a₀ : ℂ) / (b₀ : ℂ) := hspec.2
  have hne : (b : ℂ) ≠ 0 := casselsLocSubring_val_ne_zero hb
  have hne₀ : (b₀ : ℂ) ≠ 0 := casselsLocSubring_val_ne_zero hb₀
  have hcrossC : (a₀ : ℂ) * (b : ℂ) = (a : ℂ) * (b₀ : ℂ) := by
    have hdiv : (a₀ : ℂ) / (b₀ : ℂ) = (a : ℂ) / (b : ℂ) := hz₀.symm.trans hz
    exact (div_eq_div_iff hne₀ hne).mp hdiv
  have hcross : a₀ * b = a * b₀ := Subtype.ext (by simpa using hcrossC)
  have hσcross : σ a₀ * σ b = σ a * σ b₀ := by
    simpa only [map_mul] using congrArg σ hcross
  have hu : (hb.unit : ℤ_[p]) = σ b := hb.unit_spec
  have hu₀ : (hb₀.unit : ℤ_[p]) = σ b₀ := hb₀.unit_spec
  calc σ a₀ * ((hb₀.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
      = σ a₀ * ((hb₀.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
          ((hb.unit : ℤ_[p]) * ((hb.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by
        rw [Units.mul_inv, mul_one]
    _ = (σ a₀ * σ b) * ((hb₀.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
          ((hb.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by rw [hu]; ring
    _ = (σ a * σ b₀) * ((hb₀.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
          ((hb.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by rw [hσcross]
    _ = σ a * ((hb₀.unit : ℤ_[p]) * ((hb₀.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) *
          ((hb.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by rw [hu₀]; ring
    _ = σ a * ((hb.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by rw [Units.mul_inv, mul_one]

private lemma isUnit_inv_mul_eq {R : Type*} [CommRing R] {x y : R}
    (hx : IsUnit x) (hy : IsUnit y) (hxy : IsUnit (x * y)) :
    ((hxy.unit⁻¹ : Rˣ) : R) = ((hx.unit⁻¹ : Rˣ) : R) * ((hy.unit⁻¹ : Rˣ) : R) := by
  have h1 : (hxy.unit : R) * (((hx.unit⁻¹ : Rˣ) : R) * ((hy.unit⁻¹ : Rˣ) : R)) = 1 := by
    calc (hxy.unit : R) * (((hx.unit⁻¹ : Rˣ) : R) * ((hy.unit⁻¹ : Rˣ) : R))
        = (x * y) * (((hx.unit⁻¹ : Rˣ) : R) * ((hy.unit⁻¹ : Rˣ) : R)) := by rw [hxy.unit_spec]
      _ = ((hx.unit : R) * ((hx.unit⁻¹ : Rˣ) : R)) *
            ((hy.unit : R) * ((hy.unit⁻¹ : Rˣ) : R)) := by
          rw [hx.unit_spec, hy.unit_spec]; ring
      _ = 1 := by rw [Units.mul_inv, Units.mul_inv, mul_one]
  calc ((hxy.unit⁻¹ : Rˣ) : R)
      = ((hxy.unit⁻¹ : Rˣ) : R) *
          ((hxy.unit : R) * (((hx.unit⁻¹ : Rˣ) : R) * ((hy.unit⁻¹ : Rˣ) : R))) := by
        rw [h1, mul_one]
    _ = (((hxy.unit⁻¹ : Rˣ) : R) * (hxy.unit : R)) *
          (((hx.unit⁻¹ : Rˣ) : R) * ((hy.unit⁻¹ : Rˣ) : R)) := by ring
    _ = ((hx.unit⁻¹ : Rˣ) : R) * ((hy.unit⁻¹ : Rˣ) : R) := by rw [Units.inv_mul, one_mul]

private noncomputable def casselsLocHom {p : ℕ} [Fact p.Prime] (T : Finset ℂ)
    (σ : Algebra.adjoin ℤ (T : Set ℂ) →+* ℤ_[p]) :
    casselsLocSubring T σ →+* ℤ_[p] where
  toFun := casselsLocFun T σ
  map_one' := by
    have h1u : IsUnit (σ 1) := by rw [map_one]; exact isUnit_one
    rw [casselsLocFun_eq 1 1 1 h1u (by simp)]
    have hinv1 : ((h1u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      have hu : (h1u.unit : ℤ_[p]) = 1 := by rw [h1u.unit_spec, map_one]
      have hmul := Units.mul_inv h1u.unit
      rw [hu, one_mul] at hmul
      exact hmul
    rw [hinv1, mul_one, map_one]
  map_zero' := by
    have h1u : IsUnit (σ 1) := by rw [map_one]; exact isUnit_one
    rw [casselsLocFun_eq 0 0 1 h1u (by simp), map_zero, zero_mul]
  map_mul' x y := by
    obtain ⟨a₁, b₁, hb₁, hx⟩ := x.2
    obtain ⟨a₂, b₂, hb₂, hy⟩ := y.2
    have hmul_u : IsUnit (σ (b₁ * b₂)) := by rw [map_mul]; exact hb₁.mul hb₂
    have hmul_u' : IsUnit (σ b₁ * σ b₂) := hb₁.mul hb₂
    rw [casselsLocFun_eq x a₁ b₁ hb₁ hx, casselsLocFun_eq y a₂ b₂ hb₂ hy,
      casselsLocFun_eq (x * y) (a₁ * a₂) (b₁ * b₂) hmul_u (by
        change (x : ℂ) * (y : ℂ) = _; rw [hx, hy]; push_cast; rw [div_mul_div_comm])]
    have hinv : ((hmul_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) =
        ((hb₁.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((hb₂.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
      have heq_u : hmul_u.unit = hmul_u'.unit := Units.ext (by
        rw [hmul_u.unit_spec, hmul_u'.unit_spec, map_mul])
      rw [heq_u]
      exact isUnit_inv_mul_eq hb₁ hb₂ hmul_u'
    rw [map_mul, hinv]; ring
  map_add' x y := by
    obtain ⟨a₁, b₁, hb₁, hx⟩ := x.2
    obtain ⟨a₂, b₂, hb₂, hy⟩ := y.2
    have hne₁ : (b₁ : ℂ) ≠ 0 := casselsLocSubring_val_ne_zero hb₁
    have hne₂ : (b₂ : ℂ) ≠ 0 := casselsLocSubring_val_ne_zero hb₂
    have hmul_u : IsUnit (σ (b₁ * b₂)) := by rw [map_mul]; exact hb₁.mul hb₂
    have hmul_u' : IsUnit (σ b₁ * σ b₂) := hb₁.mul hb₂
    rw [casselsLocFun_eq x a₁ b₁ hb₁ hx, casselsLocFun_eq y a₂ b₂ hb₂ hy,
      casselsLocFun_eq (x + y) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) hmul_u (by
        change (x : ℂ) + (y : ℂ) = _
        rw [hx, hy]; push_cast; rw [div_add_div _ _ hne₁ hne₂]; ring)]
    have hinv : ((hmul_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) =
        ((hb₁.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((hb₂.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
      have heq_u : hmul_u.unit = hmul_u'.unit := Units.ext (by
        rw [hmul_u.unit_spec, hmul_u'.unit_spec, map_mul])
      rw [heq_u]
      exact isUnit_inv_mul_eq hb₁ hb₂ hmul_u'
    rw [map_add, map_mul, map_mul, hinv]
    calc (σ a₁ * σ b₂ + σ a₂ * σ b₁) *
          (((hb₁.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((hb₂.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
        = σ a₁ * ((hb₁.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
            ((hb₂.unit : ℤ_[p]) * ((hb₂.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) +
          σ a₂ * ((hb₂.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
            ((hb₁.unit : ℤ_[p]) * ((hb₁.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by
          rw [hb₁.unit_spec, hb₂.unit_spec]; ring
      _ = σ a₁ * ((hb₁.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) +
          σ a₂ * ((hb₂.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
          rw [Units.mul_inv, Units.mul_inv, mul_one, mul_one]

private lemma casselsLocHom_eq {p : ℕ} [Fact p.Prime] {T : Finset ℂ}
    {σ : Algebra.adjoin ℤ (T : Set ℂ) →+* ℤ_[p]}
    (z : casselsLocSubring T σ) (a b : Algebra.adjoin ℤ (T : Set ℂ))
    (hb : IsUnit (σ b)) (hz : (z : ℂ) = (a : ℂ) / (b : ℂ)) :
    casselsLocHom T σ z = σ a * ((hb.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) :=
  casselsLocFun_eq z a b hb hz

private lemma casselsLocHom_injective {p : ℕ} [Fact p.Prime] {T : Finset ℂ}
    {σ : Algebra.adjoin ℤ (T : Set ℂ) →+* ℤ_[p]} (hσ : Function.Injective σ) :
    Function.Injective (casselsLocHom T σ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, b, hb, hzab⟩ := z.2
  rw [casselsLocHom_eq z a b hb hzab] at hz
  have hσa : σ a = 0 := by
    have := congrArg (· * (hb.unit : ℤ_[p])) hz
    simpa [mul_assoc, Units.inv_mul] using this
  have ha0 : a = 0 := hσ (by rw [hσa, map_zero])
  apply Subtype.ext
  rw [hzab, ha0]
  simp

private def casselsLocIncl {p : ℕ} [Fact p.Prime] (T : Finset ℂ)
    (σ : Algebra.adjoin ℤ (T : Set ℂ) →+* ℤ_[p]) :
    Algebra.adjoin ℤ (T : Set ℂ) →+* casselsLocSubring T σ where
  toFun a := ⟨a, ⟨a, 1, by simp, by simp⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma casselsLocHom_comp_incl {p : ℕ} [Fact p.Prime] {T : Finset ℂ}
    {σ : Algebra.adjoin ℤ (T : Set ℂ) →+* ℤ_[p]} :
    (casselsLocHom T σ).comp (casselsLocIncl T σ) = σ := by
  apply RingHom.ext; intro a
  change casselsLocHom T σ ⟨a, ⟨a, 1, by simp, by simp⟩⟩ = σ a
  have h1u : IsUnit (σ 1) := by rw [map_one]; exact isUnit_one
  rw [casselsLocHom_eq _ a 1 h1u (by simp)]
  have hinv1 : ((h1u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    have hu : (h1u.unit : ℤ_[p]) = 1 := by rw [h1u.unit_spec, map_one]
    have hmul := Units.mul_inv h1u.unit
    rw [hu, one_mul] at hmul
    exact hmul
  rw [hinv1, mul_one]

private lemma casselsLocSubring_div_mem {p : ℕ} [Fact p.Prime] {T : Finset ℂ}
    {σ : Algebra.adjoin ℤ (T : Set ℂ) →+* ℤ_[p]}
    (x y : casselsLocSubring T σ) (hy : IsUnit (casselsLocHom T σ y)) :
    (x : ℂ) / (y : ℂ) ∈ casselsLocSubring T σ := by
  obtain ⟨a₁, b₁, hb₁, hx⟩ := x.2
  obtain ⟨a₂, b₂, hb₂, hyab⟩ := y.2
  have ha₂ : IsUnit (σ a₂) := by
    rw [casselsLocHom_eq y a₂ b₂ hb₂ hyab] at hy
    have := hy.mul (hb₂.unit.isUnit)
    simpa [mul_assoc, Units.inv_mul, hb₂.unit_spec] using this
  refine ⟨a₁ * b₂, b₁ * a₂, by rw [map_mul]; exact hb₁.mul ha₂, ?_⟩
  rw [hx, hyab]
  push_cast
  rw [div_div_div_eq]

private lemma casselsLocHom_div {p : ℕ} [Fact p.Prime] {T : Finset ℂ}
    {σ : Algebra.adjoin ℤ (T : Set ℂ) →+* ℤ_[p]}
    (x y : casselsLocSubring T σ) (hy : IsUnit (casselsLocHom T σ y)) :
    casselsLocHom T σ ⟨(x : ℂ) / (y : ℂ), casselsLocSubring_div_mem x y hy⟩ =
      casselsLocHom T σ x * ((hy.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
  have hy0 : (y : ℂ) ≠ 0 := by
    intro h0
    have hyz : y = 0 := Subtype.ext h0
    rw [hyz, map_zero] at hy
    exact not_isUnit_zero hy
  let q : casselsLocSubring T σ := ⟨(x : ℂ) / (y : ℂ), casselsLocSubring_div_mem x y hy⟩
  have hmul : y * q = x := Subtype.ext (by
    change (y : ℂ) * ((x : ℂ) / (y : ℂ)) = (x : ℂ)
    exact mul_div_cancel₀ _ hy0)
  have hσmul : casselsLocHom T σ y * casselsLocHom T σ q = casselsLocHom T σ x := by
    rw [← map_mul, hmul]
  calc casselsLocHom T σ q
      = ((hy.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((hy.unit : ℤ_[p]) * casselsLocHom T σ q) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ((hy.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * casselsLocHom T σ x := by rw [hy.unit_spec, hσmul]
    _ = casselsLocHom T σ x * ((hy.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := mul_comm _ _

private noncomputable def polyCoeffs {τ : Type*} (Q : MvPolynomial τ ℂ) : Finset ℂ :=
  Q.support.image Q.coeff

private noncomputable def liftPoly {τ : Type*} (R₀ : Subalgebra ℤ ℂ) (Q : MvPolynomial τ ℂ)
    (hQ : ∀ c ∈ polyCoeffs Q, c ∈ R₀) : MvPolynomial τ R₀ :=
  Q.support.attach.sum fun ⟨μ, hμ⟩ ↦
    MvPolynomial.monomial μ ⟨Q.coeff μ, hQ (Q.coeff μ) (Finset.mem_image_of_mem Q.coeff hμ)⟩

private lemma map_subtype_liftPoly {τ : Type*} (R₀ : Subalgebra ℤ ℂ) (Q : MvPolynomial τ ℂ)
    (hQ : ∀ c ∈ polyCoeffs Q, c ∈ R₀) :
    MvPolynomial.map R₀.val.toRingHom (liftPoly R₀ Q hQ) = Q := by
  classical
  simp only [liftPoly, map_sum, MvPolynomial.map_monomial]
  change (Q.support.attach.sum fun μ ↦ MvPolynomial.monomial μ.1 (Q.coeff μ.1)) = Q
  rw [Finset.sum_attach Q.support (fun μ ↦ MvPolynomial.monomial μ (Q.coeff μ))]
  exact Q.as_sum.symm

private lemma totalDegree_map_of_injective {R S τ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Injective φ) (Q : MvPolynomial τ R) :
    (MvPolynomial.map φ Q).totalDegree = Q.totalDegree := by
  classical
  have hsup : (MvPolynomial.map φ Q).support = Q.support := by
    ext μ
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ne_eq]
    exact ⟨fun h h0 ↦ h (by rw [h0, map_zero]), fun h h0 ↦ h (hφ (by rw [h0, map_zero]))⟩
  simp only [MvPolynomial.totalDegree, hsup]

/-! ### 4. Building the `PadicAtlas` from an `EtaleSmoothAtlas` and main theorems -/

private lemma exists_ideal_witness {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {U : X.affineOpens} (C : StandardSmoothChart ℂ U)
    (Q : MvPolynomial (Fin C.d ⊕ Fin C.r) ℂ)
    (hQ : MvPolynomial.aeval C.val Q = 0) :
    ∃ q : Fin C.r → MvPolynomial (Fin C.d ⊕ Fin C.r) ℂ,
      Q = ∑ l : Fin C.r, q l * C.h l := by
  have hmem : Q ∈ Ideal.span (Set.range C.h) := by
    rw [← C.ker_eq_span, RingHom.mem_ker]
    exact hQ
  obtain ⟨f, hf⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  exact ⟨f, hf.symm⟩

/-- **Smooth finite-type étale Dynamical Mordell–Lang theorem over `ℂ`**: every étale
`ℂ`-endomorphism `f : X ⟶ X` of a smooth finite-type `ℂ`-scheme `X` satisfies `f.HasDMLProperty ℂ`.
-/
theorem hasDMLProperty_of_etale_smooth (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [QuasiCompact (X ↘ Spec (.of ℂ))]
    [Smooth (X ↘ Spec (.of ℂ))] (f : X ⟶ X) [f.IsOver (Spec (.of ℂ))] [Etale f] :
    f.HasDMLProperty ℂ := by
  classical
  rw [f.hasDMLProperty_iff_isClosed ℂ]
  intro x W hW
  let c : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  -- Step 1: Finite smooth étale atlas and closed-subset defining polynomials on each chart.
  obtain ⟨At⟩ := exists_etaleSmoothAtlas ℂ X f
  have hW_poly : ∀ α : Fin At.M,
      ∃ (s : ℕ) (Zpoly : Fin s → MvPolynomial (Fin (At.chart α).d ⊕ Fin (At.chart α).r) ℂ),
        ∀ (y : (X ↘ Spec (.of ℂ)).RationalPoint ℂ) (hy : y.hom c ∈ (At.U α).1),
          y.hom c ∈ W ↔
            ∀ a : Fin s,
              MvPolynomial.eval (fun k ↦ ptEval (At.U α).1 y hy ((At.chart α).val k))
                (Zpoly a) = 0 :=
    fun α ↦ exists_closed_defining_polys (At.U α) (At.chart α) W hW
  choose sZ Zpoly hZpoly using hW_poly
  -- Step 2: Extract ideal-membership polynomial witnesses for all four chart identities.
  have hHinv_wit : ∀ (α : Fin At.M) (i j : Fin (At.chart α).r),
      ∃ q : Fin (At.chart α).r → MvPolynomial (Fin (At.chart α).d ⊕ Fin (At.chart α).r) ℂ,
        ∑ k : Fin (At.chart α).r,
            (At.chart α).Hinv i k * MvPolynomial.pderiv (Sum.inr j) ((At.chart α).h k) -
          (if i = j then 1 else 0) =
        ∑ l : Fin (At.chart α).r, q l * (At.chart α).h l := by
    intro α i j
    refine exists_ideal_witness (At.chart α) _ ?_
    simp only [map_sub, map_sum, map_mul, StandardSmoothChart.val_def,
      StandardSmoothChart.h_def, (At.chart α).Hinv_mul i j]
    split_ifs <;> simp
  choose qHinv hqHinv using hHinv_wit
  have hPart_wit : ∀ α : Fin At.M,
      ∃ q : Fin (At.chart α).r → MvPolynomial (Fin (At.chart α).d ⊕ Fin (At.chart α).r) ℂ,
        ∑ e : Fin (At.E α), At.cPoly α e * (At.trans α e).gPoly - 1 =
          ∑ l : Fin (At.chart α).r, q l * (At.chart α).h l := by
    intro α
    refine exists_ideal_witness (At.chart α) _ ?_
    simp only [map_sub, map_sum, map_mul, map_one, At.part_unity α, sub_self]
  choose qPart hqPart using hPart_wit
  have hRel_wit : ∀ (α : Fin At.M) (e : Fin (At.E α)) (i : Fin (At.chart (At.β α e)).r),
      ∃ q : Fin (At.chart α).r → MvPolynomial (Fin (At.chart α).d ⊕ Fin (At.chart α).r) ℂ,
        (At.trans α e).gPoly ^ (At.trans α e).relN *
            homogEval ((At.chart (At.β α e)).h i) (At.trans α e).P
              (At.trans α e).gPoly (At.trans α e).m =
          ∑ l : Fin (At.chart α).r, q l * (At.chart α).h l := by
    intro α e i
    refine exists_ideal_witness (At.chart α) _ ?_
    simp only [map_mul, map_pow, (At.trans α e).rel_eq i]
  choose qRel hqRel using hRel_wit
  have hJac_wit : ∀ (α : Fin At.M) (e : Fin (At.E α)) (a k : Fin (At.chart α).d),
      ∃ q : Fin (At.chart α).r → MvPolynomial (Fin (At.chart α).d ⊕ Fin (At.chart α).r) ℂ,
        (At.trans α e).gPoly ^ (At.trans α e).jacN *
          (∑ b : Fin (At.chart α).d, (At.trans α e).Mpoly a b *
            jacNumPoly (At.chart α).h (At.chart α).Hinv
              (fun j ↦ (At.trans α e).P (Sum.inl ((At.trans α e).dEq.symm ▸ j)))
              (At.trans α e).gPoly (At.trans α e).m b k -
            (if a = k then (At.trans α e).gPoly ^ (At.trans α e).jacQ else 0)) =
          ∑ l : Fin (At.chart α).r, q l * (At.chart α).h l := by
    intro α e a k
    refine exists_ideal_witness (At.chart α) _ ?_
    have hjac := (At.trans α e).jac_inv_eq a k
    simp only [map_mul, map_pow, map_sub, map_sum]
    convert hjac using 3
    split_ifs <;> simp
  choose qJac hqJac using hJac_wit
  -- Step 3: Pick starting chart `α₀` containing `x` and collect all coefficients + initial coords.
  obtain ⟨α₀, hx₀⟩ := At.cover (x.hom c)
  let w₀ : Fin (At.chart α₀).d ⊕ Fin (At.chart α₀).r → ℂ :=
    fun k ↦ ptEval (At.U α₀).1 x hx₀ ((At.chart α₀).val k)
  let T_init : Finset ℂ := Finset.univ.image w₀
  let T_chart : Finset ℂ :=
    Finset.univ.biUnion fun α : Fin At.M ↦
      (Finset.univ.biUnion fun i ↦ polyCoeffs ((At.chart α).h i)) ∪
      (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦
        polyCoeffs ((At.chart α).Hinv i j)) ∪
      (Finset.univ.biUnion fun a ↦ polyCoeffs (Zpoly α a)) ∪
      (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦ Finset.univ.biUnion fun l ↦
        polyCoeffs (qHinv α i j l)) ∪
      (Finset.univ.biUnion fun l ↦ polyCoeffs (qPart α l))
  let T_trans : Finset ℂ :=
    Finset.univ.biUnion fun α : Fin At.M ↦
      Finset.univ.biUnion fun e : Fin (At.E α) ↦
        polyCoeffs ((At.trans α e).gPoly) ∪
        polyCoeffs (At.cPoly α e) ∪
        (Finset.univ.biUnion fun k ↦ polyCoeffs ((At.trans α e).P k)) ∪
        (Finset.univ.biUnion fun a ↦ Finset.univ.biUnion fun b ↦
          polyCoeffs ((At.trans α e).Mpoly a b)) ∪
        (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun l ↦
          polyCoeffs (qRel α e i l)) ∪
        (Finset.univ.biUnion fun a ↦ Finset.univ.biUnion fun k ↦ Finset.univ.biUnion fun l ↦
          polyCoeffs (qJac α e a k l))
  let T : Finset ℂ := T_init ∪ T_chart ∪ T_trans
  -- Step 4: Ring-level Cassels `p`-adic embedding of `R₀ = ℤ[T]`.
  obtain ⟨p, hp, _, σ, hσ_inj, _⟩ :=
    Padic.exists_prime_gt_and_ringHom_padicInt T ∅ (by simp) (by simp) 2
  let R₀ : Subalgebra ℤ ℂ := Algebra.adjoin ℤ (T : Set ℂ)
  let Sloc : Subring ℂ := casselsLocSubring T σ
  let σ' : Sloc →+* ℤ_[p] := casselsLocHom T σ
  have hσ'_inj : Function.Injective σ' := casselsLocHom_injective hσ_inj
  let incl : R₀ →+* Sloc := casselsLocIncl T σ
  have hmemR₀ : ∀ z ∈ T, z ∈ R₀ := fun z hz ↦ Algebra.subset_adjoin (Finset.mem_coe.mpr hz)
  -- Helper to lift any polynomial whose coefficients lie in `T` to `R₀` and push to `ℤ_[p]`.
  let toR0 {τ : Type} (Q : MvPolynomial τ ℂ) (hQ : polyCoeffs Q ⊆ T) : MvPolynomial τ R₀ :=
    liftPoly R₀ Q (fun z hz ↦ hmemR₀ z (hQ hz))
  let toP {τ : Type} (Q : MvPolynomial τ ℂ) (hQ : polyCoeffs Q ⊆ T) : MvPolynomial τ ℤ_[p] :=
    MvPolynomial.map σ (toR0 Q hQ)
  have hmap_toR0 : ∀ {τ : Type} (Q : MvPolynomial τ ℂ) (hQ : polyCoeffs Q ⊆ T),
      MvPolynomial.map R₀.val.toRingHom (toR0 Q hQ) = Q :=
    fun Q hQ ↦ map_subtype_liftPoly R₀ Q (fun z hz ↦ hmemR₀ z (hQ hz))
  have htoR0_inj : ∀ {τ : Type}, Function.Injective
      (MvPolynomial.map (σ := τ) R₀.val.toRingHom) :=
    fun {_} ↦ MvPolynomial.map_injective R₀.val.toRingHom Subtype.val_injective
  -- Helper: evaluating `Q` at a `Sloc`-valued tuple lands in `Sloc` and maps via `σ'` to `toP Q`.
  have heval_loc : ∀ {τ : Type} (Q : MvPolynomial τ ℂ) (hQ : polyCoeffs Q ⊆ T)
      (w : τ → Sloc),
      ∃ y : Sloc, (y : ℂ) = MvPolynomial.eval (fun k ↦ (w k : ℂ)) Q ∧
        σ' y = MvPolynomial.eval (fun k ↦ σ' (w k)) (toP Q hQ) := by
    intro τ Q hQ w
    let Qloc : MvPolynomial τ Sloc := MvPolynomial.map incl (toR0 Q hQ)
    refine ⟨MvPolynomial.eval w Qloc, ?_, ?_⟩
    · have h1 : (Sloc.subtype : Sloc →+* ℂ).comp incl = R₀.val.toRingHom := rfl
      change Sloc.subtype (MvPolynomial.eval₂ (RingHom.id Sloc) w Qloc) = _
      rw [MvPolynomial.hom_eval₂ Qloc (RingHom.id Sloc) Sloc.subtype w, RingHom.comp_id,
        MvPolynomial.eval₂_map, h1, ← MvPolynomial.eval_map, hmap_toR0 Q hQ]
      rfl
    · change σ' (MvPolynomial.eval₂ (RingHom.id Sloc) w Qloc) = _
      rw [MvPolynomial.hom_eval₂ Qloc (RingHom.id Sloc) σ' w, RingHom.comp_id,
        MvPolynomial.eval₂_map, casselsLocHom_comp_incl, ← MvPolynomial.eval_map]
  -- Membership proofs in `T` for each polynomial family.
  have hsub_h : ∀ α i, polyCoeffs ((At.chart α).h i) ⊆ T := fun α i z hz ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩))))⟩))
  have hsub_Hinv : ∀ α i j, polyCoeffs ((At.chart α).Hinv i j) ⊆ T := fun α i j z hz ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hz⟩⟩))))⟩))
  have hsub_Z : ∀ α a, polyCoeffs (Zpoly α a) ⊆ T := fun α a z hz ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α,
        Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hz⟩)))⟩))
  have hsub_qHinv : ∀ α i j l, polyCoeffs (qHinv α i j l) ⊆ T := fun α i j l z hz ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α,
        Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
              Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hz⟩⟩⟩))⟩))
  have hsub_qPart : ∀ α l, polyCoeffs (qPart α l) ⊆ T := fun α l z hz ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α,
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hz⟩)⟩))
  have hsub_g : ∀ α e, polyCoeffs ((At.trans α e).gPoly) ⊆ T := fun α e z hz ↦
    Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α,
        Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e,
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ hz))))⟩⟩)
  have hsub_c : ∀ α e, polyCoeffs (At.cPoly α e) ⊆ T := fun α e z hz ↦
    Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α,
        Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e,
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ hz))))⟩⟩)
  have hsub_P : ∀ α e k, polyCoeffs ((At.trans α e).P k) ⊆ T := fun α e k z hz ↦
    Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α,
        Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e,
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hz⟩))))⟩⟩)
  have hsub_M : ∀ α e a b, polyCoeffs ((At.trans α e).Mpoly a b) ⊆ T := fun α e a b z hz ↦
    Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α,
        Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e,
          Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
              Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hz⟩⟩)))⟩⟩)
  have hsub_qRel : ∀ α e i l, polyCoeffs (qRel α e i l) ⊆ T := fun α e i l z hz ↦
    Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α,
        Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e,
          Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hz⟩⟩))⟩⟩)
  have hsub_qJac : ∀ α e a k l, polyCoeffs (qJac α e a k l) ⊆ T := fun α e a k l z hz ↦
    Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α,
        Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
            Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
              Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hz⟩⟩⟩)⟩⟩)
  -- Step 5: Assemble the `PadicAtlas p`.
  let PA : PadicAtlas p :=
    { M := At.M
      d := fun α ↦ (At.chart α).d
      r := fun α ↦ (At.chart α).r
      h := fun α i ↦ toP ((At.chart α).h i) (hsub_h α i)
      Hinv := fun α i j ↦ toP ((At.chart α).Hinv i j) (hsub_Hinv α i j)
      E := At.E
      β := At.β
      dEq := fun α e ↦ (At.trans α e).dEq
      m := fun α e ↦ (At.trans α e).m
      g := fun α e ↦ toP ((At.trans α e).gPoly) (hsub_g α e)
      c := fun α e ↦ toP (At.cPoly α e) (hsub_c α e)
      P := fun α e k ↦ toP ((At.trans α e).P k) (hsub_P α e k)
      relN := fun α e ↦ (At.trans α e).relN
      jacQ := fun α e ↦ (At.trans α e).jacQ
      jacN := fun α e ↦ (At.trans α e).jacN
      Mpoly := fun α e a b ↦ toP ((At.trans α e).Mpoly a b) (hsub_M α e a b)
      Hinv_mul := fun α i j ↦ by
        refine ⟨fun l ↦ toP (qHinv α i j l) (hsub_qHinv α i j l), ?_⟩
        have hR0 :
            ∑ k : Fin (At.chart α).r,
                toR0 ((At.chart α).Hinv i k) (hsub_Hinv α i k) *
                  MvPolynomial.pderiv (Sum.inr j) (toR0 ((At.chart α).h k) (hsub_h α k)) -
              (if i = j then 1 else 0) =
            ∑ l : Fin (At.chart α).r,
              toR0 (qHinv α i j l) (hsub_qHinv α i j l) * toR0 ((At.chart α).h l) (hsub_h α l) := by
          apply htoR0_inj
          simp only [map_sub, map_sum, map_mul, ← MvPolynomial.pderiv_map, hmap_toR0]
          rw [apply_ite (MvPolynomial.map R₀.val.toRingHom), map_one, map_zero]
          exact hqHinv α i j
        have hP := congrArg (MvPolynomial.map σ) hR0
        simp only [map_sub, map_sum, map_mul, ← MvPolynomial.pderiv_map] at hP
        rw [apply_ite (MvPolynomial.map σ), map_one, map_zero] at hP
        exact hP
      part_unity := fun α ↦ by
        refine ⟨fun l ↦ toP (qPart α l) (hsub_qPart α l), ?_⟩
        have hR0 :
            ∑ e : Fin (At.E α),
                toR0 (At.cPoly α e) (hsub_c α e) * toR0 ((At.trans α e).gPoly) (hsub_g α e) - 1 =
            ∑ l : Fin (At.chart α).r,
              toR0 (qPart α l) (hsub_qPart α l) * toR0 ((At.chart α).h l) (hsub_h α l) := by
          apply htoR0_inj
          simp only [map_sub, map_sum, map_mul, map_one, hmap_toR0]
          exact hqPart α
        simpa only [map_sub, map_sum, map_mul, map_one] using congrArg (MvPolynomial.map σ) hR0
      rel_eq := fun α e i ↦ by
        refine ⟨fun l ↦ toP (qRel α e i l) (hsub_qRel α e i l), ?_⟩
        have hdegR0 : (MvPolynomial.map R₀.val.toRingHom
            (toR0 ((At.chart (At.β α e)).h i) (hsub_h (At.β α e) i))).totalDegree =
            (toR0 ((At.chart (At.β α e)).h i) (hsub_h (At.β α e) i)).totalDegree :=
          totalDegree_map_of_injective _ Subtype.val_injective _
        have hdegP : (MvPolynomial.map σ
            (toR0 ((At.chart (At.β α e)).h i) (hsub_h (At.β α e) i))).totalDegree =
            (toR0 ((At.chart (At.β α e)).h i) (hsub_h (At.β α e) i)).totalDegree :=
          totalDegree_map_of_injective _ hσ_inj _
        have hR0 :
            toR0 ((At.trans α e).gPoly) (hsub_g α e) ^ (At.trans α e).relN *
              homogEval (toR0 ((At.chart (At.β α e)).h i) (hsub_h (At.β α e) i))
                (fun k ↦ toR0 ((At.trans α e).P k) (hsub_P α e k))
                (toR0 ((At.trans α e).gPoly) (hsub_g α e)) (At.trans α e).m =
            ∑ l : Fin (At.chart α).r,
              toR0 (qRel α e i l) (hsub_qRel α e i l) * toR0 ((At.chart α).h l) (hsub_h α l) := by
          apply htoR0_inj
          simp only [map_mul, map_pow, map_sum, homogEval_map _ _ _ _ _ hdegR0, hmap_toR0]
          exact hqRel α e i
        simpa only [map_mul, map_pow, map_sum, homogEval_map _ _ _ _ _ hdegP] using
          congrArg (MvPolynomial.map σ) hR0
      jac_inv_eq := fun α e a k ↦ by
        refine ⟨fun l ↦ toP (qJac α e a k l) (hsub_qJac α e a k l), ?_⟩
        have hR0 :
            toR0 ((At.trans α e).gPoly) (hsub_g α e) ^ (At.trans α e).jacN *
              (∑ b : Fin (At.chart α).d,
                toR0 ((At.trans α e).Mpoly a b) (hsub_M α e a b) *
                jacNumPoly (fun l ↦ toR0 ((At.chart α).h l) (hsub_h α l))
                  (fun i j ↦ toR0 ((At.chart α).Hinv i j) (hsub_Hinv α i j))
                  (fun j ↦ toR0 ((At.trans α e).P (Sum.inl ((At.trans α e).dEq.symm ▸ j)))
                    (hsub_P α e _))
                  (toR0 ((At.trans α e).gPoly) (hsub_g α e)) (At.trans α e).m b k -
                (if a = k then toR0 ((At.trans α e).gPoly) (hsub_g α e) ^ (At.trans α e).jacQ
                 else 0)) =
            ∑ l : Fin (At.chart α).r,
              toR0 (qJac α e a k l) (hsub_qJac α e a k l) *
                toR0 ((At.chart α).h l) (hsub_h α l) := by
          apply htoR0_inj
          simp only [map_mul, map_pow, map_sub, map_sum, jacNumPoly_map, hmap_toR0]
          rw [apply_ite (MvPolynomial.map R₀.val.toRingHom), map_pow,
            hmap_toR0 ((At.trans α e).gPoly) (hsub_g α e), map_zero]
          exact hqJac α e a k
        have hP := congrArg (MvPolynomial.map σ) hR0
        simp only [map_mul, map_pow, map_sub, map_sum, jacNumPoly_map] at hP
        rw [apply_ite (MvPolynomial.map σ), map_pow, map_zero] at hP
        exact hP }
  -- Step 6: Build the initial `ValidState` `st₀` and prove orbit correspondence with `f^[n](x)`.
  let w₀_loc : Fin (At.chart α₀).d ⊕ Fin (At.chart α₀).r → Sloc := fun k ↦
    incl ⟨w₀ k, hmemR₀ (w₀ k) (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem w₀ (Finset.mem_univ k))))⟩
  have hw₀_val : ∀ k, (w₀_loc k : ℂ) = w₀ k := fun _ ↦ rfl
  have hst₀_valid : PA.Valid ⟨α₀, fun k ↦ σ' (w₀_loc k)⟩ := by
    intro i
    obtain ⟨y, hyC, hyP⟩ := heval_loc ((At.chart α₀).h i) (hsub_h α₀ i) w₀_loc
    rw [← hyP]
    have hy0 : (y : ℂ) = 0 := by
      rw [hyC]
      simp only [hw₀_val]
      have hev : MvPolynomial.eval w₀ ((At.chart α₀).h i) =
          ptEval (At.U α₀).1 x hx₀ (MvPolynomial.aeval (At.chart α₀).val ((At.chart α₀).h i)) := by
        rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
      rw [hev]
      have hker : MvPolynomial.aeval (At.chart α₀).val ((At.chart α₀).h i) = 0 := by
        have hmem : (At.chart α₀).h i ∈ RingHom.ker
            (MvPolynomial.aeval (At.chart α₀).val :
              MvPolynomial _ ℂ →ₐ[ℂ] Γ(X, (At.U α₀).1)).toRingHom := by
          rw [(At.chart α₀).ker_eq_span]
          exact Ideal.subset_span ⟨i, rfl⟩
        exact RingHom.mem_ker.mp hmem
      rw [hker, map_zero]
    have hyz : y = 0 := Subtype.ext hy0
    rw [hyz, map_zero]
  let st₀ : PA.ValidState := ⟨⟨α₀, fun k ↦ σ' (w₀_loc k)⟩, hst₀_valid⟩
  -- Define iterated `ℂ`-rational points `x_n := f^[n](x)`.
  let xPt : ℕ → (X ↘ Spec (.of ℂ)).RationalPoint ℂ := fun n ↦
    ⟨x.hom ≫ f.iterateHom n, by
      induction n with
      | zero => rw [Scheme.Hom.iterateHom_zero, Category.comp_id]; exact x.comp_eq
      | succ n ih =>
        rw [Scheme.Hom.iterateHom_succ, Category.assoc, Category.assoc, comp_over f (Spec (.of ℂ)),
          ← Category.assoc, ih]⟩
  have hxPt_apply : ∀ n, (xPt n).hom c = f.iterateHom n (x.hom c) := fun _ ↦ rfl
  have hxPt_succ : ∀ n, xPt (n + 1) =
      Scheme.Hom.RationalPoint.map (comp_over f (Spec (.of ℂ))) (xPt n) := by
    intro n
    apply Scheme.Hom.RationalPoint.ext
    rw [Scheme.Hom.RationalPoint.map_hom]
    change x.hom ≫ f.iterateHom (n + 1) = (x.hom ≫ f.iterateHom n) ≫ f
    rw [Scheme.Hom.iterateHom_succ, Category.assoc]
  -- Inductive orbit correspondence: `xPt n ∈ U (α_n)` with `Sloc`-coords matching `step^[n] st₀`.
  have horbit_corr : ∀ n : ℕ,
      ∃ (hx_n : (xPt n).hom c ∈ (At.U (PA.step^[n] st₀).1.1).1)
        (w_loc : Fin (At.chart (PA.step^[n] st₀).1.1).d ⊕
          Fin (At.chart (PA.step^[n] st₀).1.1).r → Sloc),
        (∀ k, (w_loc k : ℂ) = ptEval (At.U (PA.step^[n] st₀).1.1).1 (xPt n) hx_n
          ((At.chart (PA.step^[n] st₀).1.1).val k)) ∧
        (∀ k, σ' (w_loc k) = (PA.step^[n] st₀).1.2 k) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hx₀, w₀_loc, fun k ↦ ?_, fun _ ↦ rfl⟩
      have hx0_eq : xPt 0 = x := Scheme.Hom.RationalPoint.ext (by
        change x.hom ≫ f.iterateHom 0 = x.hom
        rw [Scheme.Hom.iterateHom_zero, Category.comp_id])
      have hfn : ∀ (y₁ y₂ : (X ↘ Spec (.of ℂ)).RationalPoint ℂ)
          (hy₁ : y₁.hom c ∈ (At.U α₀).1) (hy₂ : y₂.hom c ∈ (At.U α₀).1),
          y₁ = y₂ → ptEval (At.U α₀).1 y₁ hy₁ ((At.chart α₀).val k) =
            ptEval (At.U α₀).1 y₂ hy₂ ((At.chart α₀).val k) := by
        rintro y _ _ _ rfl; rfl
      exact (hfn (xPt 0) x _ hx₀ hx0_eq).symm
    | succ n ih =>
      obtain ⟨hx_n, w_loc, hw_val, hw_σ⟩ := ih
      let st_n := PA.step^[n] st₀
      let α_n := st_n.1.1
      let e_n := PA.edgeOfState st_n
      let hu_n := PA.isUnit_eval_g_edgeOfState st_n
      -- Evaluate `gPoly` at `w_loc` to see `xPt n ∈ D(g)`.
      obtain ⟨yg, hygC, hygP⟩ := heval_loc ((At.trans α_n e_n).gPoly) (hsub_g α_n e_n) w_loc
      have hyg_u : IsUnit (σ' yg) := by
        rw [hygP, show (fun k ↦ σ' (w_loc k)) = st_n.1.2 from funext hw_σ]
        exact hu_n
      have hyg_ne0 : (yg : ℂ) ≠ 0 := by
        intro h0
        have hygz : yg = 0 := Subtype.ext h0
        rw [hygz, map_zero] at hyg_u
        exact not_isUnit_zero hyg_u
      have hpt_g : ptEval (At.U α_n).1 (xPt n) hx_n
          (MvPolynomial.aeval (At.chart α_n).val (At.trans α_n e_n).gPoly) ≠ 0 := by
        rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
        rw [show (fun i ↦ ptEval (At.U α_n).1 (xPt n) hx_n ((At.chart α_n).val i)) =
            (fun k ↦ (w_loc k : ℂ)) from funext fun k ↦ (hw_val k).symm, ← hygC]
        exact hyg_ne0
      have hxg : (xPt n).hom c ∈
          X.basicOpen (MvPolynomial.aeval (At.chart α_n).val (At.trans α_n e_n).gPoly) :=
        (ptEval_ne_zero_iff_mem_basicOpen (At.U α_n).1 (xPt n) hx_n _).mp hpt_g
      -- Apply `ptEval_transition`.
      have htr := ptEval_transition f (At.chart α_n) (At.chart (At.β α_n e_n))
        (At.trans α_n e_n) (xPt n) hx_n hxg
      have hx_next : (xPt (n + 1)).hom c ∈ (At.U (At.β α_n e_n)).1 := by
        rw [hxPt_succ n, Scheme.Hom.RationalPoint.map_hom]
        have h := (At.trans α_n e_n).g_le hxg
        rwa [Scheme.Hom.mem_preimage] at h
      -- Lift each next coordinate `P_k(w_n) / g(w_n)^m` into `Sloc`.
      have hnext_coord : ∀ k : Fin (At.chart (At.β α_n e_n)).d ⊕ Fin (At.chart (At.β α_n e_n)).r,
          ∃ z : Sloc,
            (z : ℂ) = ptEval (At.U (At.β α_n e_n)).1 (xPt (n + 1)) hx_next
              ((At.chart (At.β α_n e_n)).val k) ∧
            σ' z = MvPolynomial.eval st_n.1.2 (PA.P α_n e_n k) *
              ((hu_n.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (At.trans α_n e_n).m := by
        intro k
        obtain ⟨yP, hyPC, hyPP⟩ := heval_loc ((At.trans α_n e_n).P k) (hsub_P α_n e_n k) w_loc
        have hyg_pow_u : IsUnit (σ' (yg ^ (At.trans α_n e_n).m)) := by
          rw [map_pow]; exact hyg_u.pow _
        let z : Sloc := ⟨(yP : ℂ) / ((yg ^ (At.trans α_n e_n).m : Sloc) : ℂ),
          casselsLocSubring_div_mem yP (yg ^ (At.trans α_n e_n).m) hyg_pow_u⟩
        refine ⟨z, ?_, ?_⟩
        · have htr_k := htr k
          have hfxβ : (Scheme.Hom.RationalPoint.map (comp_over f (Spec (.of ℂ))) (xPt n)).hom c ∈
              (At.U (At.β α_n e_n)).1 := by
            rw [← hxPt_succ n]; exact hx_next
          have hfx_pt : ptEval (At.U (At.β α_n e_n)).1
              (Scheme.Hom.RationalPoint.map (comp_over f (Spec (.of ℂ))) (xPt n)) hfxβ
              ((At.chart (At.β α_n e_n)).val k) =
              ptEval (At.U (At.β α_n e_n)).1 (xPt (n + 1)) hx_next
                ((At.chart (At.β α_n e_n)).val k) := by
            have hfn : ∀ (y₁ y₂ : (X ↘ Spec (.of ℂ)).RationalPoint ℂ)
                (hy₁ : y₁.hom c ∈ (At.U (At.β α_n e_n)).1)
                (hy₂ : y₂.hom c ∈ (At.U (At.β α_n e_n)).1),
                y₁ = y₂ → ptEval (At.U (At.β α_n e_n)).1 y₁ hy₁ ((At.chart (At.β α_n e_n)).val k) =
                  ptEval (At.U (At.β α_n e_n)).1 y₂ hy₂ ((At.chart (At.β α_n e_n)).val k) := by
              rintro y _ _ _ rfl; rfl
            exact hfn _ _ hfxβ hx_next (hxPt_succ n).symm
          dsimp only at htr_k
          rw [hfx_pt] at htr_k
          have hfun_eq : (fun t ↦ ptEval (At.U α_n).1 (xPt n) hx_n ((At.chart α_n).val t)) =
              fun t ↦ (w_loc t : ℂ) := funext fun t ↦ (hw_val t).symm
          have hg_eq : MvPolynomial.eval (fun t ↦ ptEval (At.U α_n).1 (xPt n) hx_n
              ((At.chart α_n).val t)) (At.trans α_n e_n).gPoly = (yg : ℂ) := by
            rw [hygC, hfun_eq]
          have hP_eq : MvPolynomial.eval (fun t ↦ ptEval (At.U α_n).1 (xPt n) hx_n
              ((At.chart α_n).val t)) ((At.trans α_n e_n).P k) = (yP : ℂ) := by
            rw [hyPC, hfun_eq]
          rw [hg_eq, hP_eq] at htr_k
          have hpow_ne0 : (yg : ℂ) ^ (At.trans α_n e_n).m ≠ 0 := pow_ne_zero _ hyg_ne0
          change (yP : ℂ) / ((yg : ℂ) ^ (At.trans α_n e_n).m) = _
          exact (div_eq_iff hpow_ne0).mpr htr_k.symm
        · dsimp only [z]
          rw [casselsLocHom_div yP (yg ^ (At.trans α_n e_n).m) hyg_pow_u, hyPP,
            show (fun t ↦ σ' (w_loc t)) = st_n.1.2 from funext hw_σ]
          congr 1
          have hunit_eq :
              (hyg_pow_u.unit : ℤ_[p]) = (hu_n.unit : ℤ_[p]) ^ (At.trans α_n e_n).m := by
            rw [hyg_pow_u.unit_spec, map_pow, hygP,
              show (fun t ↦ σ' (w_loc t)) = st_n.1.2 from funext hw_σ, hu_n.unit_spec]
          calc ((hyg_pow_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
              = ((hyg_pow_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
                  ((hyg_pow_u.unit : ℤ_[p]) * ((hu_n.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^
                    (At.trans α_n e_n).m) := by
                rw [hunit_eq, ← mul_pow, Units.mul_inv, one_pow, mul_one]
            _ = (((hyg_pow_u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (hyg_pow_u.unit : ℤ_[p])) *
                  ((hu_n.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (At.trans α_n e_n).m := by ring
            _ = ((hu_n.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (At.trans α_n e_n).m := by
              rw [Units.inv_mul, one_mul]
      choose w_next hw_next_val hw_next_σ using hnext_coord
      rw [Function.iterate_succ_apply']
      have hst_next : (PA.step st_n).1 =
          ⟨At.β α_n e_n, fun k ↦ MvPolynomial.eval st_n.1.2 (PA.P α_n e_n k) *
            ((hu_n.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (At.trans α_n e_n).m⟩ :=
        PA.step_val st_n
      have haux : ∀ (st : PA.State),
          st = ⟨At.β α_n e_n, fun k ↦ MvPolynomial.eval st_n.1.2 (PA.P α_n e_n k) *
            ((hu_n.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (At.trans α_n e_n).m⟩ →
          ∃ (hx' : (xPt (n + 1)).hom c ∈ (At.U st.1).1)
            (w' : Fin (At.chart st.1).d ⊕ Fin (At.chart st.1).r → Sloc),
            (∀ k, (w' k : ℂ) = ptEval (At.U st.1).1 (xPt (n + 1)) hx' ((At.chart st.1).val k)) ∧
            (∀ k, σ' (w' k) = st.2 k) := by
        rintro st rfl
        exact ⟨hx_next, w_next, hw_next_val, hw_next_σ⟩
      exact haux (PA.step st_n).1 hst_next
  -- Step 7: Match the return-time set with `PA.isFiniteUnionArithProg_returnTime`!
  let Zp : ∀ α : Fin PA.M, Fin (sZ α) → MvPolynomial (Fin (PA.d α) ⊕ Fin (PA.r α)) ℤ_[p] :=
    fun α a ↦ toP (Zpoly α a) (hsub_Z α a)
  have hret_eq :
      {n : ℕ | f.iterateHom n (x.hom c) ∈ W} =
      {n : ℕ | ∀ a : Fin (sZ (PA.step^[n] st₀).1.1),
        MvPolynomial.eval (PA.step^[n] st₀).1.2 (Zp (PA.step^[n] st₀).1.1 a) = 0} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    obtain ⟨hx_n, w_loc, hw_val, hw_σ⟩ := horbit_corr n
    rw [← hxPt_apply n, hZpoly (PA.step^[n] st₀).1.1 (xPt n) hx_n]
    refine forall_congr' fun a ↦ ?_
    obtain ⟨y, hyC, hyP⟩ :=
      heval_loc (Zpoly (PA.step^[n] st₀).1.1 a) (hsub_Z (PA.step^[n] st₀).1.1 a) w_loc
    have hval_eq : MvPolynomial.eval
        (fun k ↦ ptEval (At.U (PA.step^[n] st₀).1.1).1 (xPt n) hx_n
          ((At.chart (PA.step^[n] st₀).1.1).val k))
        (Zpoly (PA.step^[n] st₀).1.1 a) = (y : ℂ) := by
      rw [hyC, show (fun k ↦ ptEval (At.U (PA.step^[n] st₀).1.1).1 (xPt n) hx_n
          ((At.chart (PA.step^[n] st₀).1.1).val k)) = fun k ↦ (w_loc k : ℂ) from
        funext fun k ↦ (hw_val k).symm]
    have hσ_eq : MvPolynomial.eval (PA.step^[n] st₀).1.2
        (Zp (PA.step^[n] st₀).1.1 a) = σ' y := by
      rw [hyP, show (PA.step^[n] st₀).1.2 = fun k ↦ σ' (w_loc k) from
        funext fun k ↦ (hw_σ k).symm]
    rw [hval_eq, hσ_eq]
    constructor
    · intro hy0
      have hyz : y = 0 := Subtype.ext hy0
      rw [hyz, map_zero]
    · intro hσ0
      have hyz : y = 0 := hσ'_inj (by rw [hσ0, map_zero])
      rw [hyz]; rfl
  rw [hret_eq]
  exact PA.isFiniteUnionArithProg_returnTime st₀ sZ Zp

/-- **Bell–Ghioca–Tucker Étale Dynamical Mordell–Lang Theorem for arbitrary finite-type
`ℂ`-schemes**: for every finite-type `ℂ`-scheme `X` (`[LocallyOfFiniteType]` and `[QuasiCompact]`)
and every étale `ℂ`-endomorphism `f : X ⟶ X`, `f` satisfies `HasDMLProperty ℂ`. -/
theorem hasDMLProperty_of_etale_complex (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [QuasiCompact (X ↘ Spec (.of ℂ))]
    (f : X ⟶ X) [f.IsOver (Spec (.of ℂ))] [Etale f] :
    f.HasDMLProperty ℂ :=
  hasDMLProperty_of_smooth_case (fun U _ _ _ _ g _ _ ↦ hasDMLProperty_of_etale_smooth U g) X f

end PaperLib.EtaleDML
