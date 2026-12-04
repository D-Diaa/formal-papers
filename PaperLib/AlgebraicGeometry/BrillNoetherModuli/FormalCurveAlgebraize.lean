module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FormalTwistedLift
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ProjClosedChart
public import TauCeti.AlgebraicGeometry.Scheme.PowerSeries
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Projective Algebraization of a Formal Two-Chart Curve Deformation

This module completes Pillar 3 of the Hartshorne–Hirschowitz unobstructed nodal smoothing proof:
given a glued formal curve deformation `L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁` of a proper closed
subscheme `i : X ↪ ℙʳ_k` covered by its first two standard charts `U₀ ⊔ U₁ = ⊤`, we construct the
homogeneous ideal `formalHomogIdeal L ◁ k⟦t⟧[Z₀, …, Zᵣ]` and algebraize `L` as the projective
scheme `𝒳 := Proj (formalHomogIdeal L).quotientGrading ⟶ Spec k⟦t⟧` with closed immersion
`I : 𝒳 ↪ ℙʳ_{k⟦t⟧}`.

## Main declarations

* `formalHomogIdeal`, `C_X_mul_mem_formalHomogIdeal_iff`,
  `C_X_mul_mem_dehomogenize_formalHomogIdeal_iff`, `moduleFlat_dehomogenize_formalHomogIdeal`:
  definition, `t`-saturation, and flatness over `k⟦t⟧` on all `r + 1` standard charts.
* `map_powerSeriesChartProj_dehomogenize_formalHomogIdeal_zero`,
  `map_powerSeriesChartProj_dehomogenize_formalHomogIdeal_one`: exact Artin-level chart recovery
  modulo `t^{q+1}` on charts `0` and `1`.
* `specialFiber_dehomogenize_eq_ker`, `specialFiber_projClosedImmersion_ker_eq`: exact recovery
  of `i.ker` on all `r + 1` charts of the special fiber.
* `formalCurveAlgebraization`: flatness, properness, finite presentation, special fiber
  isomorphism `e₀ : (specialFiber R π).left ≅ X`, and two-chart cover `D₊(Z₀) ⊔ D₊(Z₁) = ⊤` on
  both `𝒳` and its generic fiber `Proj (baseChangeHomogIdeal K J)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MvPolynomial PowerSeries
open scoped _root_.AlgebraicGeometry TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

open PaperLib.AlgebraicGeometry.BrillNoetherModuli
open PaperLib.AlgebraicGeometry.Moduli

open _root_.AlgebraicGeometry

universe u

/-! ### Section 1: `formalHomogIdeal`, `t`-Saturation, Flatness, and Chart Recovery -/

section FormalHomogIdeal

variable {k : Type u} [Field k] {r : ℕ}

/-- Multiplication by `C (artinT (q + 1))` cancels modulo a flat Artin lift chain. -/
private lemma artinT_mul_mem_of_flatChain
    {I_base : Ideal (MvPolynomial (Fin r) k)}
    (J : (q : ℕ) → Ideal (PolyArtin k r q))
    (hbase : (J 0).map (polyArtinZeroEquiv k r).toRingHom = I_base)
    (hstep : ∀ q, IsFlatLiftStep I_base q (J q) (J (q + 1)))
    (q : ℕ) (p : PolyArtin k r (q + 1))
    (hp : MvPolynomial.C (artinT k (q + 1)) * p ∈ J (q + 1)) :
    polyArtinProj k r q p ∈ J q := by
  have hkill_ker : ∀ (n : ℕ) (z : PolyArtin k r (n + 1)),
      polyArtinProj k r n z = 0 → MvPolynomial.C (artinT k (n + 1)) * z = 0 := by
    intro n z hz
    obtain ⟨u, rfl⟩ := ((polyArtinStep k r n).proj_eq_zero_iff z).mp hz
    change MvPolynomial.C (artinT k (n + 1)) *
      (MvPolynomial.C (artinT k (n + 1) ^ (n + 1)) * polyLiftBase k r (n + 1) u) = 0
    rw [← mul_assoc, ← map_mul, ← pow_succ', artinT_pow_succ_eq_zero, map_zero, zero_mul]
  induction q with
  | zero =>
    let p₀ : MvPolynomial (Fin r) k := polyArtinZeroEquiv k r (polyArtinProj k r 0 p)
    have hdiff : polyArtinProj k r 0 (p - polyLiftBase k r 1 p₀) = 0 := by
      rw [map_sub, polyArtinProj_polyLiftBase]
      apply (polyArtinZeroEquiv k r).injective
      rw [map_zero, map_sub]
      change p₀ - polyToBase k r 0 (polyLiftBase k r 0 p₀) = 0
      rw [polyToBase_polyLiftBase, sub_self]
    have hmul_eq : MvPolynomial.C (artinT k 1) * p = polyMulTop k r 0 p₀ := by
      have h0 := hkill_ker 0 (p - polyLiftBase k r 1 p₀) hdiff
      rw [mul_sub, sub_eq_zero] at h0
      rw [h0, polyMulTop_def, pow_one]
    rw [hmul_eq] at hp
    have hp₀ : p₀ ∈ I_base := ((hstep 0).mulTop_mem_iff p₀).mp hp
    rw [← hbase, Ideal.mem_map_iff_of_surjective (polyArtinZeroEquiv k r).toRingHom
      (polyArtinZeroEquiv k r).surjective] at hp₀
    obtain ⟨w, hw, hwp⟩ := hp₀
    exact (polyArtinZeroEquiv k r).injective hwp ▸ hw
  | succ q ih =>
    have hproj_mem : MvPolynomial.C (artinT k (q + 1)) * polyArtinProj k r (q + 1) p ∈
        J (q + 1) := by
      have h1 : (polyArtinProj k r (q + 1)) (MvPolynomial.C (artinT k (q + 2)) * p) ∈
          (J (q + 2)).map (polyArtinProj k r (q + 1)).toRingHom :=
        Ideal.mem_map_of_mem _ hp
      rw [(hstep (q + 1)).map_proj, map_mul, polyArtinProj_C, artinProj_artinT] at h1
      exact h1
    have hq_mem : polyArtinProj k r q (polyArtinProj k r (q + 1) p) ∈ J q :=
      ih (polyArtinProj k r (q + 1) p) hproj_mem
    rw [← (hstep q).map_proj,
      Ideal.mem_map_iff_of_surjective _ (polyArtinStep k r q).proj_surj] at hq_mem
    obtain ⟨g, hg, hg_eq⟩ := hq_mem
    have hker_g : (polyArtinStep k r q).proj (polyArtinProj k r (q + 1) p - g) = 0 := by
      rw [map_sub, hg_eq]
      exact sub_self _
    obtain ⟨u, hu⟩ := ((polyArtinStep k r q).proj_eq_zero_iff _).mp hker_g
    have hg_lift : g ∈ (J (q + 2)).map (polyArtinProj k r (q + 1)).toRingHom := by
      rw [(hstep (q + 1)).map_proj]; exact hg
    rw [Ideal.mem_map_iff_of_surjective _ (polyArtinStep k r (q + 1)).proj_surj] at hg_lift
    obtain ⟨g_lift, hg_lift_mem, hg_lift_eq⟩ := hg_lift
    let d : PolyArtin k r (q + 2) := p - g_lift
    let w : PolyArtin k r (q + 2) :=
      MvPolynomial.C (artinT k (q + 2) ^ (q + 1)) * polyLiftBase k r (q + 2) u
    have hproj_dw : polyArtinProj k r (q + 1) (d - w) = 0 := by
      change polyArtinProj k r (q + 1) g_lift = g at hg_lift_eq
      rw [map_sub, map_sub, hg_lift_eq, hu, map_mul, polyArtinProj_C, map_pow, artinProj_artinT,
        polyArtinProj_polyLiftBase]
      change polyMulTop k r q u -
        MvPolynomial.C (artinT k (q + 1) ^ (q + 1)) * polyLiftBase k r (q + 1) u = 0
      rw [polyMulTop_def, sub_self]
    have hmul_dw : MvPolynomial.C (artinT k (q + 2)) * d = polyMulTop k r (q + 1) u := by
      have h0 := hkill_ker (q + 1) (d - w) hproj_dw
      rw [mul_sub, sub_eq_zero] at h0
      rw [h0, polyMulTop_def]
      dsimp only [w]
      rw [← mul_assoc, ← map_mul, ← pow_succ']
    have hmul_d_mem : MvPolynomial.C (artinT k (q + 2)) * d ∈ J (q + 2) := by
      rw [mul_sub]
      exact Ideal.sub_mem _ hp (Ideal.mul_mem_left _ _ hg_lift_mem)
    rw [hmul_dw] at hmul_d_mem
    have hu_base : u ∈ I_base := ((hstep (q + 1)).mulTop_mem_iff u).mp hmul_d_mem
    have hu_top : polyMulTop k r q u ∈ J (q + 1) := ((hstep q).mulTop_mem_iff u).mpr hu_base
    have hsum : polyArtinProj k r (q + 1) p = g + polyMulTop k r q u := by
      change polyArtinProj k r (q + 1) p - g = polyMulTop k r q u at hu
      rw [← hu]; abel
    rw [hsum]
    exact Ideal.add_mem _ hg hu_top

/-- Degree-`d` homogeneous component of a product `G * F` equals the convolution sum of products
of homogeneous components. -/
private lemma homogeneousComponent_mul_eq_sum {A : Type*} [CommRing A] {σ : Type*}
    (d : ℕ) (G F : MvPolynomial σ A) :
    MvPolynomial.homogeneousComponent d (G * F) =
      ∑ i ∈ Finset.range (d + 1),
        MvPolynomial.homogeneousComponent i G * MvPolynomial.homogeneousComponent (d - i) F := by
  classical
  have hmono : ∀ (t : σ →₀ ℕ) (a : A),
      MvPolynomial.homogeneousComponent d (MvPolynomial.monomial t a * F) =
        ∑ i ∈ Finset.range (d + 1),
          MvPolynomial.homogeneousComponent i (MvPolynomial.monomial t a) *
            MvPolynomial.homogeneousComponent (d - i) F := by
    intro t a
    ext s
    rw [MvPolynomial.coeff_homogeneousComponent]
    simp only [MvPolynomial.coeff_sum]
    by_cases hs : s.degree = d
    · rw [ite_eq_left hs]
      have hsub : ∀ i ∈ Finset.range (d + 1),
          MvPolynomial.homogeneousComponent i (MvPolynomial.monomial t a) =
            if i = t.degree then MvPolynomial.monomial t a else 0 := fun i _ =>
        MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial a rfl)
      rw [Finset.sum_congr rfl fun i hi => by rw [hsub i hi]]
      by_cases htd : t.degree ≤ d
      · have hmem : t.degree ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le htd)
        rw [Finset.sum_eq_single t.degree]
        · simp only [↓reduceIte, MvPolynomial.coeff_monomial_mul']
          by_cases hts : t ≤ s
          · rw [ite_eq_left hts, ite_eq_left hts, MvPolynomial.coeff_homogeneousComponent]
            have hdeg_sub : (s - t).degree = d - t.degree := by
              have hadd : (s - t) + t = s := tsub_add_cancel_of_le hts
              have hdeg := congrArg Finsupp.degree hadd
              rw [map_add, hs] at hdeg
              omega
            rw [ite_eq_left hdeg_sub]
          · rw [ite_eq_right hts, ite_eq_right hts]
        · intro i _ hne
          simp [ite_eq_right hne]
        · intro hnot; exact absurd hmem hnot
      · have hzero_rhs : ∑ i ∈ Finset.range (d + 1),
            ((if i = t.degree then MvPolynomial.monomial t a else 0) *
              MvPolynomial.homogeneousComponent (d - i) F).coeff s = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hlt : i < d + 1 := Finset.mem_range.mp hi
          have hne : i ≠ t.degree := by omega
          simp [ite_eq_right hne]
        rw [hzero_rhs, MvPolynomial.coeff_monomial_mul']
        have hnotle : ¬ t ≤ s := fun hle => by
          have hdeg_le : t.degree ≤ s.degree := Finsupp.degree_mono hle
          omega
        rw [ite_eq_right hnotle]
    · rw [ite_eq_right hs]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hhom : (MvPolynomial.homogeneousComponent i (MvPolynomial.monomial t a) *
          MvPolynomial.homogeneousComponent (d - i) F).IsHomogeneous d := by
        have h := (MvPolynomial.homogeneousComponent_isHomogeneous i
          (MvPolynomial.monomial t a)).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous (d - i) F)
        rwa [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at h
      exact MvPolynomial.IsHomogeneous.coeff_eq_zero hhom hs
  induction G using MvPolynomial.induction_on' with
  | monomial t a => exact hmono t a
  | add G₁ G₂ h₁ h₂ =>
    rw [add_mul, map_add, h₁, h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, add_mul]

/-- Homogenizing a scalar multiple `C a * p` pulls out `C a`. -/
lemma homogenizeAt_C_mul {A : Type u} [CommRing A] (j : Fin (r + 1)) (D : ℕ)
    (a : A) (p : MvPolynomial (Fin r) A) :
    homogenizeAt j D (MvPolynomial.C a * p) = MvPolynomial.C a * homogenizeAt j D p := by
  have hdef : ∀ q : MvPolynomial (Fin r) A, homogenizeAt j D q =
      ∑ s ∈ q.support,
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (Fin.insertNth j (D - s.degree) (s : Fin r → ℕ)))
          (q.coeff s) := fun _ => rfl
  rw [hdef, hdef, Finset.mul_sum]
  have hsub : (MvPolynomial.C a * p).support ⊆ p.support := fun s hs => by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hs
    rw [MvPolynomial.mem_support_iff]
    intro h0; exact hs (by rw [h0, mul_zero])
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.C_mul_monomial]
  · intro s _ hs
    rw [MvPolynomial.notMem_support_iff.mp hs, MvPolynomial.monomial_zero]

/-- Homogenizing the `j`-th dehomogenization of a degree-`D` homogeneous polynomial recovers it. -/
lemma homogenizeAt_dehomogenize_eq {A : Type u} [CommRing A] (j : Fin (r + 1)) {D : ℕ}
    {Q : MvPolynomial (Fin (r + 1)) A} (hQ : Q.IsHomogeneous D) :
    homogenizeAt j D (TauCeti.dehomogenize j Q) = Q := by
  classical
  let ins : (Fin r →₀ ℕ) → (Fin (r + 1) →₀ ℕ) := fun s =>
    Finsupp.equivFunOnFinite.symm (Fin.insertNth j (D - s.degree) s)
  have hfun : ∀ (f : Fin (r + 1) → ℕ) (a : Fin (r + 1)),
      (Finsupp.equivFunOnFinite.symm f) a = f a := fun _ _ => rfl
  have hproj_ins : ∀ s : Fin r →₀ ℕ,
      Finsupp.equivFunOnFinite.symm (ins s ∘ j.succAbove) = s := fun s => by
    ext i
    change Fin.insertNth (α := fun _ => ℕ) j (D - s.degree) s (j.succAbove i) = s i
    exact Fin.insertNth_apply_succAbove (α := fun _ => ℕ) j (D - s.degree) s i
  have hdeg_proj : ∀ t : Fin (r + 1) →₀ ℕ,
      (Finsupp.equivFunOnFinite.symm (t ∘ j.succAbove)).degree + t j = t.degree := fun t => by
    rw [Finsupp.degree_eq_sum t, Fin.sum_univ_succAbove (fun a => t a) j, add_comm,
      Finsupp.degree_eq_sum (Finsupp.equivFunOnFinite.symm (t ∘ j.succAbove))]
    rfl
  have hins_proj : ∀ t : Fin (r + 1) →₀ ℕ, t.degree = D →
      ins (Finsupp.equivFunOnFinite.symm (t ∘ j.succAbove)) = t := fun t ht => by
    let s : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (t ∘ j.succAbove)
    have hs_deg : s.degree + t j = D := (hdeg_proj t).trans ht
    ext a
    change Fin.insertNth (α := fun _ => ℕ) j (D - s.degree) s a = t a
    by_cases h : a = j
    · subst h; rw [Fin.insertNth_apply_same]; omega
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h
      rw [Fin.insertNth_apply_succAbove]; rfl
  have hdehom_coeff : ∀ s : Fin r →₀ ℕ, s.degree ≤ D →
      (TauCeti.dehomogenize j Q).coeff s = Q.coeff (ins s) := by
    intro s hs
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ t ∈ Q.support,
        (TauCeti.dehomogenize j (MvPolynomial.monomial t (Q.coeff t))).coeff s =
          if t = ins s then Q.coeff t else 0 := by
      intro t ht
      rw [TauCeti.dehomogenize_monomial, MvPolynomial.coeff_monomial]
      have htD : t.degree = D := by
        rw [Finsupp.degree_eq_weight_one]
        exact hQ (MvPolynomial.mem_support_iff.mp ht)
      have hiff : Finsupp.equivFunOnFinite.symm (t ∘ j.succAbove) = s ↔ t = ins s := by
        constructor
        · intro h; rw [← h, hins_proj t htD]
        · intro h; subst h; exact hproj_ins s
      by_cases h : t = ins s
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h1 => h (hiff.mp h1)), ite_eq_right h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hmem : ins s ∈ Q.support
    · rw [ite_eq_left hmem]
    · rw [ite_eq_right hmem, MvPolynomial.notMem_support_iff.mp hmem]
  have hdehom_deg : ∀ s ∈ (TauCeti.dehomogenize j Q).support, s.degree ≤ D := by
    intro s hs
    by_contra hgt
    push Not at hgt
    have h0 : (TauCeti.dehomogenize j Q).coeff s = 0 := by
      conv_lhs => rw [Q.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [TauCeti.dehomogenize_monomial, MvPolynomial.coeff_monomial]
      have htD : t.degree = D := by
        rw [Finsupp.degree_eq_weight_one]
        exact hQ (MvPolynomial.mem_support_iff.mp ht)
      have hne : Finsupp.equivFunOnFinite.symm (t ∘ j.succAbove) ≠ s := by
        intro heq
        have hle : (Finsupp.equivFunOnFinite.symm (t ∘ j.succAbove)).degree ≤ D := by
          have := hdeg_proj t; omega
        rw [heq] at hle; omega
      rw [ite_eq_right hne]
    exact MvPolynomial.mem_support_iff.mp hs h0
  ext t
  change (∑ s ∈ (TauCeti.dehomogenize j Q).support,
      MvPolynomial.monomial (ins s) ((TauCeti.dehomogenize j Q).coeff s)).coeff t = Q.coeff t
  rw [MvPolynomial.coeff_sum]
  by_cases ht : t.degree = D
  · let s : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (t ∘ j.succAbove)
    have hs_le : s.degree ≤ D := by
      have := hdeg_proj t
      dsimp only [s]
      omega
    have hins_s : ins s = t := hins_proj t ht
    have hterm : ∀ u ∈ (TauCeti.dehomogenize j Q).support,
        (MvPolynomial.monomial (ins u) ((TauCeti.dehomogenize j Q).coeff u)).coeff t =
          if u = s then (TauCeti.dehomogenize j Q).coeff u else 0 := by
      intro u hu
      rw [MvPolynomial.coeff_monomial]
      have hiff : ins u = t ↔ u = s := by
        constructor
        · intro h
          have h1 := congrArg (fun v : Fin (r + 1) →₀ ℕ =>
            Finsupp.equivFunOnFinite.symm (v ∘ j.succAbove)) h
          rwa [hproj_ins u] at h1
        · intro h; subst h; exact hins_s
      by_cases h : u = s
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h1 => h (hiff.mp h1)), ite_eq_right h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hmem : s ∈ (TauCeti.dehomogenize j Q).support
    · rw [ite_eq_left hmem, hdehom_coeff s hs_le, hins_s]
    · rw [ite_eq_right hmem]
      have h0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hdehom_coeff s hs_le, hins_s] at h0
      exact h0.symm
  · have hQ0 : Q.coeff t = 0 := MvPolynomial.IsHomogeneous.coeff_eq_zero hQ ht
    rw [hQ0]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [MvPolynomial.coeff_monomial]
    have hdeg_ins : (ins u).degree = D := by
      have hu_le := hdehom_deg u hu
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_succAbove _ j]
      simp only [ins, hfun, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have hu_sum : ∑ i : Fin r, u i = u.degree := (Finsupp.degree_eq_sum u).symm
      omega
    have hne : ins u ≠ t := fun h => ht (h ▸ hdeg_ins)
    rw [ite_eq_right hne]

/-- **Formal homogeneous ideal** of a glued formal curve deformation
`L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁`: polynomials `F ∈ k⟦t⟧[Z₀, …, Zᵣ]` whose homogeneous
components vanish in `L.ideal₀ q` and `L.ideal₁ q` after dehomogenizing at `Z₀ = 1` and `Z₁ = 1`
for every order `q : ℕ`. -/
def formalHomogIdeal [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (PowerSeries k)) where
  carrier := { F | ∀ (d q : ℕ),
    TauCeti.dehomogenize 0 (powerSeriesPolyProj k r q (MvPolynomial.homogeneousComponent d F)) ∈
      L.ideal₀ q ∧
    TauCeti.dehomogenize 1 (powerSeriesPolyProj k r q (MvPolynomial.homogeneousComponent d F)) ∈
      L.ideal₁ q }
  add_mem' := fun {F₁ F₂} h₁ h₂ d q => by
    rw [map_add, map_add, map_add, map_add]
    exact ⟨Ideal.add_mem _ (h₁ d q).1 (h₂ d q).1, Ideal.add_mem _ (h₁ d q).2 (h₂ d q).2⟩
  zero_mem' := fun d q => by
    simp
  smul_mem' := fun G {F} hF d q => by
    change TauCeti.dehomogenize 0
        (powerSeriesPolyProj k r q (MvPolynomial.homogeneousComponent d (G * F))) ∈ L.ideal₀ q ∧
      TauCeti.dehomogenize 1
        (powerSeriesPolyProj k r q (MvPolynomial.homogeneousComponent d (G * F))) ∈ L.ideal₁ q
    rw [homogeneousComponent_mul_eq_sum d G F, map_sum, map_sum, map_sum]
    refine ⟨Ideal.sum_mem _ fun i _ => ?_, Ideal.sum_mem _ fun i _ => ?_⟩
    · rw [map_mul, map_mul]
      exact Ideal.mul_mem_left _ _ (hF (d - i) q).1
    · rw [map_mul, map_mul]
      exact Ideal.mul_mem_left _ _ (hF (d - i) q).2
  is_homogeneous' := fun i F hF d q => by
    have hdec : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (r + 1))
        (PowerSeries k)) F i : MvPolynomial (Fin (r + 1)) (PowerSeries k))) =
        MvPolynomial.homogeneousComponent i F :=
      MvPolynomial.decomposition.decompose'_apply F i
    change TauCeti.dehomogenize 0 (powerSeriesPolyProj k r q
        (MvPolynomial.homogeneousComponent d
          ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (r + 1))
            (PowerSeries k)) F i : MvPolynomial (Fin (r + 1)) (PowerSeries k))))) ∈ L.ideal₀ q ∧
      TauCeti.dehomogenize 1 (powerSeriesPolyProj k r q
        (MvPolynomial.homogeneousComponent d
          ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (r + 1))
            (PowerSeries k)) F i : MvPolynomial (Fin (r + 1)) (PowerSeries k))))) ∈ L.ideal₁ q
    rw [hdec, MvPolynomial.homogeneousComponent_of_mem
      (MvPolynomial.homogeneousComponent_isHomogeneous i F)]
    by_cases hdi : d = i
    · rw [ite_eq_left hdi]; exact hF i q
    · rw [ite_eq_right hdi]; simp

@[simp]
lemma mem_formalHomogIdeal_iff [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (F : MvPolynomial (Fin (r + 1)) (PowerSeries k)) :
    F ∈ formalHomogIdeal L ↔ ∀ (d q : ℕ),
      TauCeti.dehomogenize 0 (powerSeriesPolyProj k r q (MvPolynomial.homogeneousComponent d F)) ∈
        L.ideal₀ q ∧
      TauCeti.dehomogenize 1 (powerSeriesPolyProj k r q (MvPolynomial.homogeneousComponent d F)) ∈
        L.ideal₁ q := Iff.rfl

lemma mem_formalHomogIdeal_of_isHomogeneous [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) {m : ℕ}
    {F : MvPolynomial (Fin (r + 1)) (PowerSeries k)} (hF : F.IsHomogeneous m) :
    F ∈ formalHomogIdeal L ↔ ∀ q : ℕ,
      TauCeti.dehomogenize 0 (powerSeriesPolyProj k r q F) ∈ L.ideal₀ q ∧
      TauCeti.dehomogenize 1 (powerSeriesPolyProj k r q F) ∈ L.ideal₁ q := by
  constructor
  · intro h q
    have h1 := (mem_formalHomogIdeal_iff L F).mp h m q
    rwa [MvPolynomial.homogeneousComponent_eq_self hF] at h1
  · intro h d q
    rw [MvPolynomial.homogeneousComponent_of_mem hF]
    by_cases hdm : d = m
    · rw [ite_eq_left hdm]; exact h q
    · rw [ite_eq_right hdm]; simp

/-- `formalHomogIdeal L` is `t`-saturated: `C X * F ∈ formalHomogIdeal L ↔ F ∈ formalHomogIdeal L`.
-/
theorem C_X_mul_mem_formalHomogIdeal_iff [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (F : MvPolynomial (Fin (r + 1)) (PowerSeries k)) :
    MvPolynomial.C PowerSeries.X * F ∈ formalHomogIdeal L ↔ F ∈ formalHomogIdeal L := by
  constructor
  · intro h d q
    have h1 := (mem_formalHomogIdeal_iff L _).mp h d (q + 1)
    rw [MvPolynomial.homogeneousComponent_C_mul, map_mul, map_mul, map_mul] at h1
    have hCX : powerSeriesPolyProj k r (q + 1) (MvPolynomial.C PowerSeries.X) =
        MvPolynomial.C (artinT k (q + 1)) := by
      change MvPolynomial.map
          (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ (q + 2)}))
          (MvPolynomial.C PowerSeries.X) = _
      rw [MvPolynomial.map_C]; rfl
    rw [hCX, MvPolynomial.algHom_C, MvPolynomial.algHom_C] at h1
    have h0 := artinT_mul_mem_of_flatChain L.ideal₀ L.base₀ L.step₀ q _ h1.1
    have h2 := artinT_mul_mem_of_flatChain L.ideal₁ L.base₁ L.step₁ q _ h1.2
    rw [dehomogenize_powerSeriesPolyProj, polyArtinProj_comp_powerSeriesChartProj,
      ← dehomogenize_powerSeriesPolyProj] at h0 h2
    exact ⟨h0, h2⟩
  · intro h
    exact (formalHomogIdeal L).toIdeal.mul_mem_left (MvPolynomial.C PowerSeries.X) h

/-- Every dehomogenized chart ideal of `formalHomogIdeal L` (for ALL `j : Fin (r + 1)`) is
`t`-saturated. -/
theorem C_X_mul_mem_dehomogenize_formalHomogIdeal_iff [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (j : Fin (r + 1))
    (p : MvPolynomial (Fin r) (PowerSeries k)) :
    MvPolynomial.C PowerSeries.X * p ∈
        (formalHomogIdeal L).toIdeal.map (TauCeti.dehomogenize j) ↔
      p ∈ (formalHomogIdeal L).toIdeal.map (TauCeti.dehomogenize j) := by
  constructor
  · intro hp
    have hsurj : Function.Surjective
        (TauCeti.dehomogenize (R := PowerSeries k) j) :=
      fun q => ⟨homogenizeAt j q.totalDegree q, dehomogenize_homogenizeAt j q.totalDegree q⟩
    rw [Ideal.mem_map_iff_of_surjective (TauCeti.dehomogenize j) hsurj] at hp
    obtain ⟨q, hq_mem, hq_eq⟩ := hp
    let D := max q.totalDegree p.totalDegree
    let Q : MvPolynomial (Fin (r + 1)) (PowerSeries k) :=
      ∑ d ∈ Finset.range (D + 1),
        MvPolynomial.X j ^ (D - d) * MvPolynomial.homogeneousComponent d q
    have hQ_mem : Q ∈ formalHomogIdeal L := by
      refine (formalHomogIdeal L).toIdeal.sum_mem fun d _ => ?_
      refine (formalHomogIdeal L).toIdeal.mul_mem_left _ ?_
      exact MvPolynomial.homogeneousComponent_mem_of_mem (formalHomogIdeal L).is_homogeneous'
        hq_mem d
    have hQ_hom : Q.IsHomogeneous D := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
      have hdD : d ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have h1 := ((MvPolynomial.isHomogeneous_X (PowerSeries k) j).pow (D - d)).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous d q)
      rwa [show 1 * (D - d) + d = D by omega] at h1
    have hQ_dehom : TauCeti.dehomogenize j Q = MvPolynomial.C PowerSeries.X * p := by
      rw [map_sum]
      have hterm : ∀ d ∈ Finset.range (D + 1),
          TauCeti.dehomogenize j
            (MvPolynomial.X j ^ (D - d) * MvPolynomial.homogeneousComponent d q) =
            TauCeti.dehomogenize j (MvPolynomial.homogeneousComponent d q) := fun d _ => by
        rw [map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow, one_mul]
      rw [Finset.sum_congr rfl hterm, ← map_sum]
      have hsum_q : ∑ d ∈ Finset.range (D + 1), MvPolynomial.homogeneousComponent d q = q := by
        conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := q)]
        symm
        refine Finset.sum_subset
          (Finset.range_mono (Nat.add_le_add_right (le_max_left q.totalDegree p.totalDegree) 1)) ?_
        intro d _ hd
        exact MvPolynomial.homogeneousComponent_eq_zero (n := d) (φ := q) (by
          rw [Finset.mem_range] at hd; omega)
      rw [hsum_q, hq_eq]
    have hQ_eq : Q = MvPolynomial.C PowerSeries.X * homogenizeAt j D p := by
      rw [← homogenizeAt_dehomogenize_eq j hQ_hom, hQ_dehom, homogenizeAt_C_mul]
    rw [hQ_eq, C_X_mul_mem_formalHomogIdeal_iff] at hQ_mem
    rw [← dehomogenize_homogenizeAt j D p]
    exact Ideal.mem_map_of_mem _ hQ_mem
  · intro hp
    exact Ideal.mul_mem_left _ _ hp

/-- Every dehomogenized chart ring of `Proj (formalHomogIdeal L).quotientGrading` is flat over
`PowerSeries k`. -/
theorem moduleFlat_dehomogenize_formalHomogIdeal [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (j : Fin (r + 1)) :
    Module.Flat (PowerSeries k)
      (MvPolynomial (Fin r) (PowerSeries k) ⧸
        (formalHomogIdeal L).toIdeal.map (TauCeti.dehomogenize j)) := by
  let Ij : Ideal (MvPolynomial (Fin r) (PowerSeries k)) :=
    (formalHomogIdeal L).toIdeal.map (TauCeti.dehomogenize j)
  let B := MvPolynomial (Fin r) (PowerSeries k) ⧸ Ij
  have hX_reg : IsSMulRegular B (PowerSeries.X : PowerSeries k) := by
    intro x y hxy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    dsimp only at hxy
    have hsub : (PowerSeries.X : PowerSeries k) • Ideal.Quotient.mk Ij (p - q) = 0 := by
      rw [map_sub, smul_sub, hxy, sub_self]
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (PowerSeries k)
      (MvPolynomial (Fin r) (PowerSeries k)) B, Ideal.Quotient.algebraMap_eq, ← map_mul,
      MvPolynomial.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
      C_X_mul_mem_dehomogenize_formalHomogIdeal_iff L j (p - q)] at hsub
    exact sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr hsub)
  have _ : Module.IsTorsionFree (PowerSeries k) B := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro f x hfx
    by_cases hf0 : f = 0
    · exact Or.inl hf0
    · right
      let u := PowerSeries.Unit_of_divided_by_X_pow_order f
      have hfu : (PowerSeries.X : PowerSeries k) ^ f.order.toNat * (u : PowerSeries k) = f := by
        rw [PowerSeries.Unit_of_divided_by_X_pow_order_nonzero hf0,
          PowerSeries.X_pow_order_mul_divXPowOrder]
      have h1 : (PowerSeries.X : PowerSeries k) ^ f.order.toNat •
          (u : PowerSeries k) • x = 0 := by
        rw [smul_smul, hfu]; exact hfx
      have h2 : (u : PowerSeries k) • x = 0 :=
        (hX_reg.pow f.order.toNat) (h1.trans (smul_zero _).symm)
      have h3 := congrArg ((↑u⁻¹ : PowerSeries k) • ·) h2
      simpa [smul_smul] using h3
  infer_instance

/-- **Exact chart-0 recovery**: modulo `t^{q+1}`, the 0-th dehomogenized chart ideal of
`formalHomogIdeal L` recovers `L.ideal₀ q` for every `q : ℕ`. -/
theorem map_powerSeriesChartProj_dehomogenize_formalHomogIdeal_zero [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁)
    {M₁ : ℕ}
    (hM₁ : ∀ m ≥ M₁,
      Function.Surjective (twoChartCechDiff hglue m) ∧ Function.Surjective (twoChartEval hglue m))
    (q : ℕ) :
    ((formalHomogIdeal L).toIdeal.map (TauCeti.dehomogenize 0)).map
        (powerSeriesChartProj k r q) = L.ideal₀ q := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro F hF
    change powerSeriesChartProj k r q (TauCeti.dehomogenize 0 F) ∈ L.ideal₀ q
    rw [← dehomogenize_powerSeriesPolyProj, ← MvPolynomial.sum_homogeneousComponent (φ := F),
      map_sum, map_sum]
    exact Ideal.sum_mem _ fun d _ => ((mem_formalHomogIdeal_iff L F).mp hF d q).1
  · intro p hp
    obtain ⟨N₁, hN₁⟩ := exists_pow_kill_ker_chartLocHom I₁
    have hkill₁ := pow_kill_ker_chartLocHom_artin hN₁ (L.chain₁ q)
    let D := max p.totalDegree M₁
    let F_raw : MvPolynomial (Fin (r + 1)) (ArtinRing k q) := homogenizeAt 0 D p
    have hF_raw_hom : F_raw.IsHomogeneous D := homogenizeAt_isHomogeneous 0 (le_max_left _ _)
    have hF_raw_0 : TauCeti.dehomogenize 0 F_raw = p := dehomogenize_homogenizeAt 0 D p
    have hker₁ : chartLocHom (L.ideal₁ q)
        (Ideal.Quotient.mk (L.ideal₁ q) (TauCeti.dehomogenize 1 F_raw)) = 0 := by
      rw [chartLocHom_mk, Ideal.Quotient.eq_zero_iff_mem]
      have hov := projChartOverlapEquiv_dehomogenize_zero hF_raw_hom
      rw [hov]
      refine Ideal.mul_mem_left _ _ ?_
      rw [← L.glued q]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (hF_raw_0.symm ▸ hp))
    have hpow₁ : Ideal.Quotient.mk (L.ideal₁ q) (MvPolynomial.X 0) ^ ((q + 1) * N₁) *
        Ideal.Quotient.mk (L.ideal₁ q) (TauCeti.dehomogenize 1 F_raw) = 0 :=
      hkill₁ _ hker₁
    have hmem₁ : MvPolynomial.X 0 ^ ((q + 1) * N₁) * TauCeti.dehomogenize 1 F_raw ∈
        L.ideal₁ q := by
      rw [← map_pow, ← map_mul] at hpow₁
      exact Ideal.Quotient.eq_zero_iff_mem.mp hpow₁
    let m := (q + 1) * N₁ + D
    let F_q : MvPolynomial (Fin (r + 1)) (ArtinRing k q) :=
      MvPolynomial.X 0 ^ ((q + 1) * N₁) * F_raw
    have hF_q_hom : F_q.IsHomogeneous m := by
      have hh := ((MvPolynomial.isHomogeneous_X (ArtinRing k q) (0 : Fin (r + 1))).pow
        ((q + 1) * N₁)).mul hF_raw_hom
      rwa [one_mul] at hh
    have hF_q_0 : TauCeti.dehomogenize 0 F_q = p := by
      rw [map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow, one_mul,
        hF_raw_0]
    have hF_q_1 : TauCeti.dehomogenize 1 F_q ∈ L.ideal₁ q := by
      have hX0 : TauCeti.dehomogenize (R := ArtinRing k q) (1 : Fin (r + 1))
          (MvPolynomial.X (0 : Fin (r + 1))) = MvPolynomial.X (0 : Fin r) := by
        rw [← one_succAbove_zero (r := r), TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
      rw [map_mul, map_pow, hX0]
      exact hmem₁
    have hev : twoChartEval (L.glued q) m
        ⟨F_q, (MvPolynomial.mem_homogeneousSubmodule m _).mpr hF_q_hom⟩ = 0 := by
      apply Subtype.ext; apply Prod.ext
      · change Ideal.Quotient.mk (L.ideal₀ q) (TauCeti.dehomogenize 0 F_q) = 0
        rw [hF_q_0]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
      · change Ideal.Quotient.mk (L.ideal₁ q) (TauCeti.dehomogenize 1 F_q) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hF_q_1
    have hm_ge : M₁ ≤ m := (le_max_right _ _).trans (Nat.le_add_left D _)
    obtain ⟨G, hG_hom, hG_proj, hG_all⟩ :=
      exists_powerSeries_lift_of_mem_ker_twoChartEval hglue L (hM₁ m hm_ge).1 (hM₁ m hm_ge).2
        q ⟨F_q, (MvPolynomial.mem_homogeneousSubmodule m _).mpr hF_q_hom⟩ hev
    have hG_mem : G ∈ formalHomogIdeal L :=
      (mem_formalHomogIdeal_of_isHomogeneous L hG_hom).mpr hG_all
    have hp_eq : powerSeriesChartProj k r q (TauCeti.dehomogenize 0 G) = p := by
      rw [← dehomogenize_powerSeriesPolyProj, hG_proj, hF_q_0]
    rw [← hp_eq]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hG_mem)

/-- **Exact chart-1 recovery**: modulo `t^{q+1}`, the 1-st dehomogenized chart ideal of
`formalHomogIdeal L` recovers `L.ideal₁ q` for every `q : ℕ`. -/
theorem map_powerSeriesChartProj_dehomogenize_formalHomogIdeal_one [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁)
    {M₁ : ℕ}
    (hM₁ : ∀ m ≥ M₁,
      Function.Surjective (twoChartCechDiff hglue m) ∧ Function.Surjective (twoChartEval hglue m))
    (q : ℕ) :
    ((formalHomogIdeal L).toIdeal.map (TauCeti.dehomogenize 1)).map
        (powerSeriesChartProj k r q) = L.ideal₁ q := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro F hF
    change powerSeriesChartProj k r q (TauCeti.dehomogenize 1 F) ∈ L.ideal₁ q
    rw [← dehomogenize_powerSeriesPolyProj, ← MvPolynomial.sum_homogeneousComponent (φ := F),
      map_sum, map_sum]
    exact Ideal.sum_mem _ fun d _ => ((mem_formalHomogIdeal_iff L F).mp hF d q).2
  · intro p hp
    obtain ⟨N₀, hN₀⟩ := exists_pow_kill_ker_chartLocHom I₀
    have hkill₀ := pow_kill_ker_chartLocHom_artin hN₀ (L.chain₀ q)
    let D := max p.totalDegree M₁
    let F_raw : MvPolynomial (Fin (r + 1)) (ArtinRing k q) := homogenizeAt 1 D p
    have hF_raw_hom : F_raw.IsHomogeneous D := homogenizeAt_isHomogeneous 1 (le_max_left _ _)
    have hF_raw_1 : TauCeti.dehomogenize 1 F_raw = p := dehomogenize_homogenizeAt 1 D p
    have hker₀ : chartLocHom (L.ideal₀ q)
        (Ideal.Quotient.mk (L.ideal₀ q) (TauCeti.dehomogenize 0 F_raw)) = 0 := by
      rw [chartLocHom_mk, Ideal.Quotient.eq_zero_iff_mem]
      have hov := projChartOverlapEquiv_dehomogenize_one hF_raw_hom
      rw [hov]
      refine Ideal.mul_mem_left _ _ ?_
      have h1 : algebraMap (PolyArtin k r q)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r q))
          (TauCeti.dehomogenize 1 F_raw) ∈
          (L.ideal₁ q).map (algebraMap _ _) :=
        Ideal.mem_map_of_mem _ (hF_raw_1.symm ▸ hp)
      rw [← L.glued q, Ideal.mem_map_iff_of_surjective
        (projChartOverlapEquiv (ArtinRing k q) r).toRingEquiv.toRingHom
        (projChartOverlapEquiv (ArtinRing k q) r).surjective] at h1
      obtain ⟨w, hw, hw_eq⟩ := h1
      have hinv : projChartOverlapEquiv (ArtinRing k q) r
          (algebraMap _ _ (TauCeti.dehomogenize 1 F_raw)) = w := by
        change projChartOverlapEquiv (ArtinRing k q) r w = _ at hw_eq
        rw [← hw_eq, projChartOverlapEquiv_apply_apply]
      rwa [hinv]
    have hpow₀ : Ideal.Quotient.mk (L.ideal₀ q) (MvPolynomial.X 0) ^ ((q + 1) * N₀) *
        Ideal.Quotient.mk (L.ideal₀ q) (TauCeti.dehomogenize 0 F_raw) = 0 :=
      hkill₀ _ hker₀
    have hmem₀ : MvPolynomial.X 0 ^ ((q + 1) * N₀) * TauCeti.dehomogenize 0 F_raw ∈
        L.ideal₀ q := by
      rw [← map_pow, ← map_mul] at hpow₀
      exact Ideal.Quotient.eq_zero_iff_mem.mp hpow₀
    let m := (q + 1) * N₀ + D
    let F_q : MvPolynomial (Fin (r + 1)) (ArtinRing k q) :=
      MvPolynomial.X 1 ^ ((q + 1) * N₀) * F_raw
    have hF_q_hom : F_q.IsHomogeneous m := by
      have hh := ((MvPolynomial.isHomogeneous_X (ArtinRing k q) (1 : Fin (r + 1))).pow
        ((q + 1) * N₀)).mul hF_raw_hom
      rwa [one_mul] at hh
    have hF_q_1 : TauCeti.dehomogenize 1 F_q = p := by
      rw [map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow, one_mul,
        hF_raw_1]
    have hF_q_0 : TauCeti.dehomogenize 0 F_q ∈ L.ideal₀ q := by
      have hX1 : TauCeti.dehomogenize (R := ArtinRing k q) (0 : Fin (r + 1))
          (MvPolynomial.X (1 : Fin (r + 1))) = MvPolynomial.X (0 : Fin r) := by
        rw [← zero_succAbove_zero (r := r), TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
      rw [map_mul, map_pow, hX1]
      exact hmem₀
    have hev : twoChartEval (L.glued q) m
        ⟨F_q, (MvPolynomial.mem_homogeneousSubmodule m _).mpr hF_q_hom⟩ = 0 := by
      apply Subtype.ext; apply Prod.ext
      · change Ideal.Quotient.mk (L.ideal₀ q) (TauCeti.dehomogenize 0 F_q) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hF_q_0
      · change Ideal.Quotient.mk (L.ideal₁ q) (TauCeti.dehomogenize 1 F_q) = 0
        rw [hF_q_1]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
    have hm_ge : M₁ ≤ m := (le_max_right _ _).trans (Nat.le_add_left D _)
    obtain ⟨G, hG_hom, hG_proj, hG_all⟩ :=
      exists_powerSeries_lift_of_mem_ker_twoChartEval hglue L (hM₁ m hm_ge).1 (hM₁ m hm_ge).2
        q ⟨F_q, (MvPolynomial.mem_homogeneousSubmodule m _).mpr hF_q_hom⟩ hev
    have hG_mem : G ∈ formalHomogIdeal L :=
      (mem_formalHomogIdeal_of_isHomogeneous L hG_hom).mpr hG_all
    have hp_eq : powerSeriesChartProj k r q (TauCeti.dehomogenize 1 G) = p := by
      rw [← dehomogenize_powerSeriesPolyProj, hG_proj, hF_q_1]
    rw [← hp_eq]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hG_mem)

end FormalHomogIdeal

/-! ### Section 2: Special Fiber Identification, Two-Chart Lift, and Generic Fiber Export -/

section AlgebraizationMain

variable {k : Type u} [Field k] {r : ℕ}

/-- Under the `constantCoeff` base change `PowerSeries k →+* k`, the dehomogenized chart ideal of
`formalHomogIdeal L` on EVERY chart `j : Fin (r + 1)` recovers `RingHom.ker π_j`. -/
theorem specialFiber_dehomogenize_eq_ker [NeZero r]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤)
    {ξ₀ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 0)).Cotangent →ₗ[_] _}
    {ξ₁ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 1)).Cotangent →ₗ[_] _}
    (L : GluedFormalCurveLift _ _ ξ₀ ξ₁) (j : Fin (r + 1)) :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    let J₀ := baseChangeHomogIdeal k (formalHomogIdeal L)
    let Sf := (projectiveSpaceUniversalFamily k r).pullback i
    J₀.toIdeal.map (TauCeti.dehomogenize j) =
      RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections j) := by
  intro _ J₀ Sf
  let Lb := Sf.lineBundle
  let s := Sf.sections
  let π := fun l : Fin (r + 1) => InvertibleSheaf.projectiveSpaceChartHom k Lb s l
  let U := fun l : Fin (r + 1) => Lb.obj.nonvanishingLocus (s l)
  have hglue := (twoChartOverlap_ker_eq i).2.2
  have hfin := finite_poly_chart_quotient i hcov
  obtain ⟨M₁, hM₁⟩ := exists_twoChartEval_surjective hglue hfin.1 hfin.2
  have hconst_eq : (MvPolynomial.map (algebraMap (PowerSeries k) k) :
      MvPolynomial (Fin (r + 1)) (PowerSeries k) →+* MvPolynomial (Fin (r + 1)) k) =
      (MvPolynomial.map (artinZeroEquiv k).toRingHom).comp (powerSeriesPolyProj k r 0) := by
    apply MvPolynomial.ringHom_ext
    · intro f
      change MvPolynomial.map (algebraMap (PowerSeries k) k) (MvPolynomial.C f) =
        MvPolynomial.map (artinZeroEquiv k).toRingHom
          (MvPolynomial.map
            (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ 1}))
            (MvPolynomial.C f))
      rw [MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C]
      rfl
    · intro a
      change MvPolynomial.map (algebraMap (PowerSeries k) k) (MvPolynomial.X a) =
        MvPolynomial.map (artinZeroEquiv k).toRingHom
          (MvPolynomial.map
            (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ 1}))
            (MvPolynomial.X a))
      rw [MvPolynomial.map_X, MvPolynomial.map_X, MvPolynomial.map_X]
  have hzero_ker : ∀ {F : MvPolynomial (Fin (r + 1)) (PowerSeries k)}
      {d : ℕ} (hF : F.IsHomogeneous d),
      F ∈ formalHomogIdeal L →
        TauCeti.dehomogenize 0 (MvPolynomial.map (algebraMap (PowerSeries k) k) F) ∈
          RingHom.ker (π 0) ∧
        TauCeti.dehomogenize 1 (MvPolynomial.map (algebraMap (PowerSeries k) k) F) ∈
          RingHom.ker (π 1) := by
    intro F d hF hmem
    have h0 := ((mem_formalHomogIdeal_of_isHomogeneous L hF).mp hmem 0)
    have hEq0 : TauCeti.dehomogenize 0 (MvPolynomial.map (algebraMap (PowerSeries k) k) F) =
        polyArtinZeroEquiv k r (TauCeti.dehomogenize 0 (powerSeriesPolyProj k r 0 F)) := by
      rw [hconst_eq, RingHom.comp_apply, dehomogenize_map]
      rfl
    have hEq1 : TauCeti.dehomogenize 1 (MvPolynomial.map (algebraMap (PowerSeries k) k) F) =
        polyArtinZeroEquiv k r (TauCeti.dehomogenize 1 (powerSeriesPolyProj k r 0 F)) := by
      rw [hconst_eq, RingHom.comp_apply, dehomogenize_map]
      rfl
    rw [hEq0, hEq1]
    exact ⟨L.base₀ ▸ Ideal.mem_map_of_mem _ h0.1, L.base₁ ▸ Ideal.mem_map_of_mem _ h0.2⟩
  apply le_antisymm
  · rw [baseChangeHomogIdeal_toIdeal, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro F hF
    change π j (TauCeti.dehomogenize j (MvPolynomial.map (algebraMap (PowerSeries k) k) F)) = 0
    rw [← MvPolynomial.sum_homogeneousComponent (φ := F), map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    let Fd := MvPolynomial.homogeneousComponent d F
    have hFd_hom : Fd.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d F
    have hFd_mem : Fd ∈ formalHomogIdeal L :=
      MvPolynomial.homogeneousComponent_mem_of_mem (formalHomogIdeal L).is_homogeneous' hF d
    have h01 := hzero_ker hFd_hom hFd_mem
    let Gd := MvPolynomial.map (algebraMap (PowerSeries k) k) Fd
    have hGd_hom : Gd.IsHomogeneous d := hFd_hom.map _
    have hres0 : X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U 0 ≤ U j)).op
        (π j (TauCeti.dehomogenize j Gd)) = 0 := by
      rw [projectiveSpaceChartHom_dehomogenize_overlap i j 0 hGd_hom,
        RingHom.mem_ker.mp h01.1, map_zero, mul_zero]
    have hres1 : X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U 1 ≤ U j)).op
        (π j (TauCeti.dehomogenize j Gd)) = 0 := by
      rw [projectiveSpaceChartHom_dehomogenize_overlap i j 1 hGd_hom,
        RingHom.mem_ker.mp h01.2, map_zero, mul_zero]
    have hcov_j : U j ≤ (U j ⊓ U 0) ⊔ (U j ⊓ U 1) := by
      rw [← inf_sup_left, hcov, inf_top_eq]
    have hloc := X.sheaf.eq_of_locally_eq₂ (homOfLE (inf_le_left : U j ⊓ U 0 ≤ U j))
      (homOfLE (inf_le_left : U j ⊓ U 1 ≤ U j)) hcov_j (π j (TauCeti.dehomogenize j Gd)) 0
    exact hloc (hres0.trans (map_zero _).symm) (hres1.trans (map_zero _).symm)
  · intro p hp
    let D := max p.totalDegree M₁
    let H : MvPolynomial (Fin (r + 1)) k := homogenizeAt j D p
    have hH_hom : H.IsHomogeneous D := homogenizeAt_isHomogeneous j (le_max_left _ _)
    have hH_dehom : TauCeti.dehomogenize j H = p := dehomogenize_homogenizeAt j D p
    have hex_pow : ∀ l : Fin (r + 1), ∃ N : ℕ,
        TauCeti.dehomogenize l (MvPolynomial.X j ^ N * H) ∈ RingHom.ker (π l) := by
      intro l
      have haff_l : IsAffineOpen (U l) :=
        (surjective_projectiveSpaceChartHom_of_isClosedImmersion i l).1
      let r_lj : Γ(X, U l) := Lb.sectionRatio (s l) (s j) le_rfl
      have hbo : X.basicOpen r_lj = U l ⊓ U j := Lb.basicOpen_sectionRatio (s l) (s j) le_rfl
      have hloc_l : IsLocalization.Away r_lj Γ(X, X.basicOpen r_lj) :=
        haff_l.isLocalization_basicOpen r_lj
      have hres_zero : X.presheaf.map (homOfLE (X.basicOpen_le r_lj)).op
          (π l (TauCeti.dehomogenize l H)) = 0 := by
        have h1 := projectiveSpaceChartHom_dehomogenize_overlap i l j hH_hom
        dsimp only at h1
        rw [hH_dehom, RingHom.mem_ker.mp hp, map_zero, mul_zero] at h1
        have h2 := congrArg (X.presheaf.map (eqToHom hbo).op) h1
        rw [← X.presheaf.map_comp_apply, ← op_comp, map_zero] at h2
        exact h2
      let _ : Algebra Γ(X, U l) Γ(X, X.basicOpen r_lj) :=
        (X.presheaf.map (homOfLE (X.basicOpen_le r_lj)).op).hom.toAlgebra
      obtain ⟨⟨_, N, rfl⟩, hN⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers r_lj)
          Γ(X, X.basicOpen r_lj) (π l (TauCeti.dehomogenize l H))).mp hres_zero
      refine ⟨N, ?_⟩
      have hcoord : π l (TauCeti.dehomogenize l (MvPolynomial.X j)) = r_lj := by
        by_cases h : j = l
        · subst h
          rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_same, map_one]
          exact Lb.eq_sectionRatio_of_smul_eq (s j) (s j) le_rfl (one_smul _ _)
        · obtain ⟨idx, rfl⟩ := Fin.exists_succAbove_eq h
          rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove,
            InvertibleSheaf.projectiveSpaceChartHom_X]
      rw [RingHom.mem_ker, map_mul, map_mul, map_pow, map_pow, hcoord]
      exact hN
    obtain ⟨N₀, hN₀⟩ := hex_pow 0
    obtain ⟨N₁, hN₁⟩ := hex_pow 1
    let N := max N₀ N₁
    let G : MvPolynomial (Fin (r + 1)) k := MvPolynomial.X j ^ N * H
    have hG_hom : G.IsHomogeneous (N + D) := by
      have hh := ((MvPolynomial.isHomogeneous_X k j).pow N).mul hH_hom
      rwa [one_mul] at hh
    have hG_0 : TauCeti.dehomogenize 0 G ∈ RingHom.ker (π 0) := by
      have hsplit : G = MvPolynomial.X j ^ (N - N₀) * (MvPolynomial.X j ^ N₀ * H) := by
        dsimp only [G]; rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
      rw [hsplit, map_mul]
      exact Ideal.mul_mem_left _ _ hN₀
    have hG_1 : TauCeti.dehomogenize 1 G ∈ RingHom.ker (π 1) := by
      have hsplit : G = MvPolynomial.X j ^ (N - N₁) * (MvPolynomial.X j ^ N₁ * H) := by
        dsimp only [G]; rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
      rw [hsplit, map_mul]
      exact Ideal.mul_mem_left _ _ hN₁
    let G₀ : MvPolynomial (Fin (r + 1)) (ArtinRing k 0) :=
      MvPolynomial.map (artinZeroEquiv k).symm.toRingHom G
    have hG₀_hom : G₀.IsHomogeneous (N + D) := hG_hom.map _
    have hG₀_ev : twoChartEval (L.glued 0) (N + D)
        ⟨G₀, (MvPolynomial.mem_homogeneousSubmodule (N + D) _).mpr hG₀_hom⟩ = 0 := by
      have hmem0 : TauCeti.dehomogenize 0 G₀ ∈ L.ideal₀ 0 := by
        rw [dehomogenize_map]
        have h1 : TauCeti.dehomogenize 0 G ∈ (L.ideal₀ 0).map (polyArtinZeroEquiv k r).toRingHom :=
          L.base₀.symm ▸ hG_0
        rw [Ideal.mem_map_iff_of_surjective (polyArtinZeroEquiv k r).toRingHom
          (polyArtinZeroEquiv k r).surjective] at h1
        obtain ⟨w, hw, hwg⟩ := h1
        have hw_eq : MvPolynomial.map (artinZeroEquiv k).symm.toRingHom
            (TauCeti.dehomogenize 0 G) = w := by
          rw [← hwg]
          exact (polyArtinZeroEquiv k r).symm_apply_apply w
        exact hw_eq.symm ▸ hw
      have hmem1 : TauCeti.dehomogenize 1 G₀ ∈ L.ideal₁ 0 := by
        rw [dehomogenize_map]
        have h1 : TauCeti.dehomogenize 1 G ∈ (L.ideal₁ 0).map (polyArtinZeroEquiv k r).toRingHom :=
          L.base₁.symm ▸ hG_1
        rw [Ideal.mem_map_iff_of_surjective (polyArtinZeroEquiv k r).toRingHom
          (polyArtinZeroEquiv k r).surjective] at h1
        obtain ⟨w, hw, hwg⟩ := h1
        have hw_eq : MvPolynomial.map (artinZeroEquiv k).symm.toRingHom
            (TauCeti.dehomogenize 1 G) = w := by
          rw [← hwg]
          exact (polyArtinZeroEquiv k r).symm_apply_apply w
        exact hw_eq.symm ▸ hw
      apply Subtype.ext; apply Prod.ext
      · exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem0
      · exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem1
    have hND_ge : M₁ ≤ N + D := (le_max_right _ _).trans (Nat.le_add_left D N)
    obtain ⟨G_lift, hG_lift_hom, hG_lift_proj, hG_lift_all⟩ :=
      exists_powerSeries_lift_of_mem_ker_twoChartEval hglue L (hM₁ (N + D) hND_ge).1
        (hM₁ (N + D) hND_ge).2 0
        ⟨G₀, (MvPolynomial.mem_homogeneousSubmodule (N + D) _).mpr hG₀_hom⟩ hG₀_ev
    have hG_lift_mem : G_lift ∈ formalHomogIdeal L :=
      (mem_formalHomogIdeal_of_isHomogeneous L hG_lift_hom).mpr hG_lift_all
    have hG_lift_const : MvPolynomial.map (algebraMap (PowerSeries k) k) G_lift = G := by
      rw [hconst_eq, RingHom.comp_apply, hG_lift_proj]
      dsimp only [G₀]
      rw [MvPolynomial.map_map]
      have hid : (artinZeroEquiv k).toRingHom.comp (artinZeroEquiv k).symm.toRingHom =
          RingHom.id k := RingHom.ext fun c => (artinZeroEquiv k).apply_symm_apply c
      rw [hid, MvPolynomial.map_id]
    have hG_dehom : TauCeti.dehomogenize j G = p := by
      rw [map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow, one_mul,
        hH_dehom]
    rw [← hG_dehom, ← hG_lift_const]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hG_lift_mem)

/-- The special-fiber closed immersion `Proj J₀ ↪ ℙʳ_k` has the exact same ideal sheaf as `i`. -/
theorem specialFiber_projClosedImmersion_ker_eq [NeZero r]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤)
    {ξ₀ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 0)).Cotangent →ₗ[_] _}
    {ξ₁ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 1)).Cotangent →ₗ[_] _}
    (L : GluedFormalCurveLift _ _ ξ₀ ξ₁) :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    let J₀ := baseChangeHomogIdeal k (formalHomogIdeal L)
    (projClosedImmersion J₀).ker = i.ker := by
  intro _ J₀
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun j => ⟨projectiveSpaceBasicOpen k r j, isAffineOpen_projectiveSpaceBasicOpen k r j⟩)
    (iSup_projectiveSpaceBasicOpen k r) fun j => ?_
  rw [projClosedImmersion_ker_ideal J₀ j, specialFiber_dehomogenize_eq_ker i hcov L j]
  rw [Scheme.Hom.ker_apply]
  let Sf := (projectiveSpaceUniversalFamily k r).pullback i
  let V := projectiveSpaceBasicOpen k r j
  let U := Sf.lineBundle.obj.nonvanishingLocus (Sf.sections j)
  have hpre : i ⁻¹ᵁ V = U := by
    have h := Sf.lineBundle.toProjectiveSpace_preimage_basicOpen (R := k)
      Sf.sections Sf.isGeneratingSectionFamily j
    rwa [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r) i] at h
  ext f
  obtain ⟨p, rfl⟩ := (projSpaceChartRingEquiv k r j).surjective f
  rw [Ideal.mem_map_iff_of_surjective (projSpaceChartRingEquiv k r j).toRingHom
      (projSpaceChartRingEquiv k r j).surjective,
    RingHom.mem_ker]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have hpeq : q = p := (projSpaceChartRingEquiv k r j).injective hqp
    subst hpeq
    have h1 := projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv_ring i j q
    rw [RingHom.mem_ker.mp hq] at h1
    have hinj : Function.Injective (X.presheaf.map (eqToHom hpre.symm).op) :=
      (ConcreteCategory.bijective_of_isIso _).1
    exact hinj (h1.symm.trans (map_zero _).symm)
  · intro hf
    refine ⟨p, ?_, rfl⟩
    rw [RingHom.mem_ker, projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv_ring i j p,
      hf, map_zero]

/-- **Main Theorem of Pillar 3 (Projective Algebraization)**:
Given a proper closed subscheme `i : X ↪ ℙʳ_k` (`r ≥ 1`) covered by its first two standard charts
`U₀ ⊔ U₁ = ⊤` and a glued formal curve deformation `L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁`, let
`R := PowerSeries k`, `K := FractionRing R`, `J := formalHomogIdeal L`,
`𝒳 := Proj J.quotientGrading`, `π := 𝒳 ↘ Spec (.of R)`, `I := projClosedImmersion J`. Then:
1. `IsProper π`, `Flat π`, `LocallyOfFinitePresentation π`;
2. `IsClosedImmersion I` and `I.IsOver (Spec (.of R))`;
3. `D₊(Z₀) ⊔ D₊(Z₁) = ⊤` on `𝒳`, hence both chart rings are finite `R[T]`-modules;
4. Exact Artin-level recovery on charts `0` and `1` for every `q : ℕ`;
5. Special fiber isomorphism `e₀ : (specialFiber R π).left ≅ X` compatible with
   `PowerSeries.residueFieldOfPowerSeries`;
6. Two-chart cover `D₊(Z₀) ⊔ D₊(Z₁) = ⊤` on the generic fiber `Proj (baseChangeHomogIdeal K J)`. -/
theorem formalCurveAlgebraization [NeZero r]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤)
    {ξ₀ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 0)).Cotangent →ₗ[_] _}
    {ξ₁ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 1)).Cotangent →ₗ[_] _}
    (L : GluedFormalCurveLift _ _ ξ₀ ξ₁) :
    let R := PowerSeries k
    let K := FractionRing R
    let J := formalHomogIdeal L
    let 𝒳 := Proj J.quotientGrading
    let π : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
    let I : 𝒳 ⟶ projectiveSpace R r := projClosedImmersion J
    let eκ : IsLocalRing.ResidueField R ≃+* k := PowerSeries.residueFieldOfPowerSeries
    let J_K := baseChangeHomogIdeal K J
    IsProper π ∧ Flat π ∧ LocallyOfFinitePresentation π ∧
    IsClosedImmersion I ∧ I.IsOver (Spec (.of R)) ∧
    (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)) ⊔
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1)) = ⊤) ∧
    (∀ q : ℕ,
      ((J.toIdeal.map (TauCeti.dehomogenize 0)).map (powerSeriesChartProj k r q) = L.ideal₀ q) ∧
      ((J.toIdeal.map (TauCeti.dehomogenize 1)).map (powerSeriesChartProj k r q) = L.ideal₁ q)) ∧
    (∃ e₀ : (specialFiber R π).left ≅ X,
      e₀.hom ≫ (X ↘ Spec (.of k)) =
        (specialFiber R π).hom ≫ Spec.map (CommRingCat.ofHom eκ.symm.toRingHom)) ∧
    (Proj.basicOpen J_K.quotientGrading (Ideal.Quotient.mk J_K.toIdeal (MvPolynomial.X 0)) ⊔
      Proj.basicOpen J_K.quotientGrading
        (Ideal.Quotient.mk J_K.toIdeal (MvPolynomial.X 1)) = ⊤) := by
  intro R K J 𝒳 π I eκ J_K
  have hglue := (twoChartOverlap_ker_eq i).2.2
  have hfin := finite_poly_chart_quotient i hcov
  obtain ⟨M₁, hM₁⟩ := exists_twoChartEval_surjective hglue hfin.1 hfin.2
  have hprop : IsProper π := inferInstance
  have hflat : Flat π :=
    flat_proj_of_dehomogenize_flat J (moduleFlat_dehomogenize_formalHomogIdeal L)
  have hlfp : LocallyOfFinitePresentation π :=
    locallyOfFinitePresentation_proj_of_noetherian J
  have hrec : ∀ q : ℕ,
      ((J.toIdeal.map (TauCeti.dehomogenize 0)).map (powerSeriesChartProj k r q) = L.ideal₀ q) ∧
      ((J.toIdeal.map (TauCeti.dehomogenize 1)).map (powerSeriesChartProj k r q) = L.ideal₁ q) :=
    fun q =>
      ⟨map_powerSeriesChartProj_dehomogenize_formalHomogIdeal_zero hglue L hM₁ q,
       map_powerSeriesChartProj_dehomogenize_formalHomogIdeal_one hglue L hM₁ q⟩
  -- Special fiber via `constantCoeff : PowerSeries k →+* k`.
  let _ : Algebra R k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let J₀ := baseChangeHomogIdeal k J
  have hker_eq : (projClosedImmersion J₀).ker = i.ker :=
    specialFiber_projClosedImmersion_ker_eq i hcov L
  let lift_hom : Proj J₀.quotientGrading ⟶ X :=
    IsClosedImmersion.lift i (projClosedImmersion J₀) hker_eq.symm.le
  have _ : IsIso lift_hom := IsClosedImmersion.isIso_lift i (projClosedImmersion J₀) hker_eq.symm
  let e_proj : Proj J₀.quotientGrading ≅ X := asIso lift_hom
  have he_proj_i : e_proj.hom ≫ i = projClosedImmersion J₀ :=
    IsClosedImmersion.lift_fac i (projClosedImmersion J₀) hker_eq.symm.le
  have he_proj_over : e_proj.hom ≫ (X ↘ Spec (.of k)) =
      (Proj J₀.quotientGrading ↘ Spec (.of k)) := by
    rw [← comp_over i (Spec (.of k)), ← Category.assoc, he_proj_i,
      comp_over (projClosedImmersion J₀) (Spec (.of k))]
  -- Compare `specialFiber R π` with `Proj J₀.quotientGrading` via `eκ`.
  have hpb0 := isPullback_proj_baseChange k J
  have hpb_spec : IsPullback (specialFiberι R π)
      ((specialFiber R π).hom ≫ Spec.map (CommRingCat.ofHom eκ.symm.toRingHom))
      π (Spec.map (CommRingCat.ofHom (algebraMap R k))) := by
    have h1 := isPullback_specialFiber R π
    let eSpec : Spec (.of (IsLocalRing.ResidueField R)) ≅ Spec (.of k) :=
      Scheme.Spec.mapIso eκ.symm.toCommRingCatIso.op
    have heSpec_hom : eSpec.hom = Spec.map (CommRingCat.ofHom eκ.symm.toRingHom) := rfl
    refine h1.of_iso (Iso.refl _) (Iso.refl _) eSpec (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    · rw [Iso.refl_hom, Category.id_comp, heSpec_hom]
    · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    · rw [Iso.refl_hom, Category.comp_id, heSpec_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; ext f
      apply eκ.injective
      change eκ (IsLocalRing.residue R f) = eκ (eκ.symm (PowerSeries.constantCoeff f))
      rw [eκ.apply_symm_apply]; rfl
  let e_spec : (specialFiber R π).left ≅ Proj J₀.quotientGrading :=
    hpb_spec.isoPullback ≪≫ hpb0.isoPullback.symm
  let e₀ : (specialFiber R π).left ≅ X := e_spec ≪≫ e_proj
  have he₀_over : e₀.hom ≫ (X ↘ Spec (.of k)) =
      (specialFiber R π).hom ≫ Spec.map (CommRingCat.ofHom eκ.symm.toRingHom) := by
    change (e_spec.hom ≫ e_proj.hom) ≫ (X ↘ Spec (.of k)) = _
    rw [Category.assoc, he_proj_over]
    dsimp only [e_spec]
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_snd,
      IsPullback.isoPullback_hom_snd]
  -- Two-chart cover on `Proj J₀`, then upgrade to `𝒳` via properness, then restrict to `Proj J_K`.
  have hcov₀ :
      Proj.basicOpen J₀.quotientGrading (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X 0)) ⊔
        Proj.basicOpen J₀.quotientGrading
          (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X 1)) = ⊤ := by
    let Sf := (projectiveSpaceUniversalFamily k r).pullback i
    have hpre_i : ∀ a : Fin (r + 1),
        i ⁻¹ᵁ projectiveSpaceBasicOpen k r a =
          Sf.lineBundle.obj.nonvanishingLocus (Sf.sections a) := fun a => by
      have h := Sf.lineBundle.toProjectiveSpace_preimage_basicOpen (R := k)
        Sf.sections Sf.isGeneratingSectionFamily a
      rwa [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r) i] at h
    have hpre_j0 : ∀ a : Fin (r + 1),
        Proj.basicOpen J₀.quotientGrading (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X a)) =
          e_proj.hom ⁻¹ᵁ (Sf.lineBundle.obj.nonvanishingLocus (Sf.sections a)) := fun a => by
      rw [← hpre_i a, ← Scheme.Hom.comp_preimage, he_proj_i,
        projClosedImmersion_preimage_basicOpen J₀ a]
    rw [hpre_j0 0, hpre_j0 1, ← Scheme.Hom.preimage_sup, hcov]
    rfl
  let U_X : 𝒳.Opens :=
    Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)) ⊔
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1))
  have hcov_X : U_X = ⊤ := by
    let Z : Set 𝒳 := (U_X : Set 𝒳)ᶜ
    have hZ_cl : IsClosed Z := U_X.isOpen.isClosed_compl
    have hπZ_cl : IsClosed (π '' Z) := π.isClosedMap Z hZ_cl
    let W : (Spec (.of R)).Opens := ⟨(π '' Z)ᶜ, hπZ_cl.isOpen_compl⟩
    have hsubW : Set.range (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := k)))) ⊆
        (W : Set (Spec (.of R))) := by
      rintro y ⟨z, rfl⟩
      change Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := k))) z ∉ π '' Z
      rintro ⟨x, hxZ, hπx⟩
      obtain ⟨w, hwx, _⟩ := Scheme.Pullback.exists_preimage_pullback x z hπx
      let w₀ : Proj J₀.quotientGrading := hpb0.isoPullback.inv w
      let q0 : Proj J₀.quotientGrading ⟶ 𝒳 :=
        Proj.map (baseChangeQuotientGradedHom k J)
          (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange J.quotientGrading
            (baseChangeQuotientGradedHom k J) (baseChangeQuotientGradedHom_algebraMap k J)
            (isBaseChange_baseChangeQuotientGradedHom k J))
      have hw₀_map : q0 w₀ = x := by
        have hcomp := hpb0.isoPullback_inv_fst
        have h1 := congrArg (fun f : _ ⟶ 𝒳 => f w) hcomp
        change (hpb0.isoPullback.inv ≫ q0) w = _ at h1
        rw [Scheme.Hom.comp_apply] at h1
        exact h1.trans hwx
      have hw₀_top : w₀ ∈
          Proj.basicOpen J₀.quotientGrading (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X 0)) ⊔
            Proj.basicOpen J₀.quotientGrading
              (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X 1)) := by
        rw [hcov₀]; trivial
      have hpre_map : ∀ a : Fin (r + 1),
          q0 ⁻¹ᵁ Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X a)) =
            Proj.basicOpen J₀.quotientGrading
              (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X a)) := fun a => by
        dsimp only [q0, J₀]
        rw [Proj.map_preimage_basicOpen, baseChangeQuotientGradedHom_mk, MvPolynomial.map_X]
      rcases hw₀_top with h0 | h1
      · rw [← hpre_map 0] at h0
        have hx0 : x ∈ Proj.basicOpen J.quotientGrading
            (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)) := hw₀_map ▸ h0
        exact hxZ (Or.inl hx0)
      · rw [← hpre_map 1] at h1
        have hx1 : x ∈ Proj.basicOpen J.quotientGrading
            (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1)) := hw₀_map ▸ h1
        exact hxZ (Or.inr hx1)
    have hW_top : W = ⊤ :=
      PowerSeries.range_SpecMap_constantCoeff_subset_iff_eq_top.mp hsubW
    apply le_antisymm le_top
    intro x _
    by_contra hx
    have hmemW : π x ∈ (W : Set (Spec (.of R))) := by rw [hW_top]; trivial
    exact hmemW ⟨x, hx, rfl⟩
  have hcov_K :
      Proj.basicOpen J_K.quotientGrading (Ideal.Quotient.mk J_K.toIdeal (MvPolynomial.X 0)) ⊔
        Proj.basicOpen J_K.quotientGrading
          (Ideal.Quotient.mk J_K.toIdeal (MvPolynomial.X 1)) = ⊤ := by
    let fK := baseChangeQuotientGradedHom K J
    let qK := Proj.map fK (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange J.quotientGrading fK
      (baseChangeQuotientGradedHom_algebraMap K J) (isBaseChange_baseChangeQuotientGradedHom K J))
    have hpreK : ∀ a : Fin (r + 1),
        qK ⁻¹ᵁ Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X a)) =
          Proj.basicOpen J_K.quotientGrading
            (Ideal.Quotient.mk J_K.toIdeal (MvPolynomial.X a)) := by
      intro a
      rw [Proj.map_preimage_basicOpen]
      dsimp only [fK, J_K]
      rw [baseChangeQuotientGradedHom_mk, MvPolynomial.map_X]
    rw [← hpreK 0, ← hpreK 1, ← Scheme.Hom.preimage_sup]
    change qK ⁻¹ᵁ U_X = ⊤
    rw [hcov_X]
    rfl
  exact ⟨hprop, hflat, hlfp, inferInstance, inferInstance, hcov_X, hrec, ⟨e₀, he₀_over⟩, hcov_K⟩

end AlgebraizationMain

end TauCeti.AlgebraicGeometry.BrillNoetherModuli
