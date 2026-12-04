module

public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.UnramifiedBaseChange
public import PaperLib.RepresentationTheory.UnramifiedUnitaryDoublingEuler.CayleyDoublingEmbedding
public import TauCeti.MeasureTheory.Group.LocalFieldScaling

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Quadratic

/-!
# Inert Siegel Iwasawa Decomposition and Quasi-Split Unitary Compact Subgroups

This module develops the inert-place compact open subgroups $K_{2n}, K_n$, the canonical
integral skew-Hermitian form $H_n \in \mathrm{GL}_n(\mathcal{O}_E)$ valid in all residue
characteristics (including $2$), the identification with
`ConjugateSelfDualBaseChange.quasiSplitUnitaryGroup`, Cayley doubling integrality compatibility,
the inert Siegel Iwasawa decomposition $\mathrm{U}(n, n)(E) = P_S(E) \cdot K_{2n}$, and
uniqueness of the Levi determinant valuation over unramified quadratic extensions of
non-Archimedean local fields, proved unconditionally from standard Lean axioms.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open UnitarySimilitude PaperLib.UnitarySiegelEisenstein

namespace UnitaryDoubling

section InertSiegelIwasawa

/-- Maximal compact subgroup $K_{2n} = \mathrm{U}(n, n)(\mathcal{O}_E)$ at an inert place. -/
noncomputable def inertSiegelCompact (n : ℕ) (E : Type*) [CommRing E] [ValuativeRel E]
    [StarRing E] : Subgroup (unitaryGroupNN n E) :=
  (GeneralLinearGroup.integralSubgroup (Fin n ⊕ Fin n) 𝒪[E]).subgroupOf
    (unitaryGroupNN n E)

/-- Maximal compact subgroup $K_n = \mathrm{U}(H)(\mathcal{O}_E)$ at an inert place. -/
noncomputable def inertUnitaryCompact {n : ℕ} {E : Type*} [CommRing E] [ValuativeRel E]
    [StarRing E] (H : Matrix (Fin n) (Fin n) E) : Subgroup (U H) :=
  (GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[E]).subgroupOf (U H)

@[simp, grind =] theorem mem_inertSiegelCompact_iff {n : ℕ} {E : Type*} [CommRing E]
    [ValuativeRel E] [StarRing E] {g : unitaryGroupNN n E} :
    g ∈ inertSiegelCompact n E ↔
      g.1 ∈ GeneralLinearGroup.integralSubgroup (Fin n ⊕ Fin n) 𝒪[E] :=
  Iff.rfl

@[simp, grind =] theorem mem_inertUnitaryCompact_iff {n : ℕ} {E : Type*} [CommRing E]
    [ValuativeRel E] [StarRing E] {H : Matrix (Fin n) (Fin n) E} {g : U H} :
    g ∈ inertUnitaryCompact H ↔
      g.1 ∈ GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[E] :=
  Iff.rfl

/-- Canonical skew-Hermitian form $H_n \in \mathrm{GL}_n(\mathcal{O}_E)$ at an inert place:
$J_n$ when $n$ is even, and $\eta J_n$ when $n$ is odd. -/
noncomputable def canonicalInertSkewForm (n : ℕ) (E : Type*) [Field E] (η : Eˣ) :
    GL (Fin n) E :=
  if Even n then ConjugateSelfDualBaseChange.antiDiagAltGL E n
  else Units.map (Matrix.scalar (Fin n)).toMonoidHom η *
    ConjugateSelfDualBaseChange.antiDiagAltGL E n

theorem canonicalInertSkewForm_def (n : ℕ) (E : Type*) [Field E] (η : Eˣ) :
    canonicalInertSkewForm n E η =
      if Even n then ConjugateSelfDualBaseChange.antiDiagAltGL E n
      else Units.map (Matrix.scalar (Fin n)).toMonoidHom η *
        ConjugateSelfDualBaseChange.antiDiagAltGL E n := by rfl

@[simp] theorem canonicalInertSkewForm_even {n : ℕ} (hn : Even n) (E : Type*) [Field E]
    (η : Eˣ) :
    canonicalInertSkewForm n E η = ConjugateSelfDualBaseChange.antiDiagAltGL E n := by
  simp [canonicalInertSkewForm, hn]

@[simp] theorem canonicalInertSkewForm_odd {n : ℕ} (hn : Odd n) (E : Type*) [Field E]
    (η : Eˣ) :
    canonicalInertSkewForm n E η =
      Units.map (Matrix.scalar (Fin n)).toMonoidHom η *
        ConjugateSelfDualBaseChange.antiDiagAltGL E n := by
  simp [canonicalInertSkewForm, Nat.not_even_iff_odd.mpr hn]

theorem canonicalInertSkewForm_even_conjTranspose {n : ℕ} {E : Type*} [Field E] [StarRing E]
    (hn : Even n) (η : Eˣ) :
    (canonicalInertSkewForm n E η).valᴴ = -(canonicalInertSkewForm n E η).val := by
  have hJ_star : (ConjugateSelfDualBaseChange.antiDiagAltMatrix E n).map star =
      ConjugateSelfDualBaseChange.antiDiagAltMatrix E n := by
    ext i j
    simp only [Matrix.map_apply, ConjugateSelfDualBaseChange.antiDiagAltMatrix_apply]
    split_ifs
    · have : ((-1 : E) ^ i.1) = (((-1 : ℤ) ^ i.1 : ℤ) : E) := by push_cast; rfl
      rw [this, star_intCast]
    · exact star_zero E
  have hJH : (ConjugateSelfDualBaseChange.antiDiagAltMatrix E n)ᴴ =
      ((-1 : E) ^ (n - 1)) • ConjugateSelfDualBaseChange.antiDiagAltMatrix E n := by
    change ((ConjugateSelfDualBaseChange.antiDiagAltMatrix E n).map star)ᵀ = _
    rw [hJ_star, ConjugateSelfDualBaseChange.antiDiagAltMatrix_transpose]
  rw [canonicalInertSkewForm_even hn, ConjugateSelfDualBaseChange.antiDiagAltGL_val, hJH]
  rcases Nat.eq_zero_or_pos n with rfl | _
  · ext i; exact Fin.elim0 i
  · obtain ⟨k, rfl⟩ := hn
    have hodd : k + k - 1 = 2 * (k - 1) + 1 := by omega
    rw [hodd, pow_add, pow_mul]
    simp

section InertFormsAndIwasawa

variable {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Algebra.IsQuadraticExtension F E]

/-- Existence of an integral unit $\eta \in \mathcal{O}_E^\times$ with $\sigma(\eta) = -\eta$
in any unramified quadratic extension $E/F$ (valid in all residue characteristics,
including $2$). -/
theorem exists_skew_unit_mem_integerRing [TauCeti.IsUnramified F E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) :
    ∃ η : 𝒪[E]ˣ, σ (η : E) = -(η : E) := by
  have hsig : ∀ x : 𝒪[E], σ (x : E) ∈ 𝒪[E] := fun x ↦ by
    rw [Valuation.mem_integer_iff, AlgEquiv.valuation_eq]; exact x.2
  have h_inv_mem : ∀ x : 𝒪[E], σ (σ (x : E)) = (x : E) := fun x ↦ by
    have htr := Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ (x : E)
    have h1 := congrArg σ htr; rw [σ.commutes, map_add] at h1
    linear_combination -(htr.symm.trans h1)
  by_cases h2 : IsUnit (2 : 𝒪[F])
  · have hnsurj : ¬ Function.Surjective (algebraMap 𝓀[F] 𝓀[E]) := by
      intro hsurj
      have hspan : Submodule.span 𝓀[F] ({(1 : 𝓀[E])} : Set 𝓀[E]) = ⊤ := by
        rw [eq_top_iff]; intro r _
        obtain ⟨x, hx⟩ := hsurj r
        rw [← hx, ← mul_one (algebraMap 𝓀[F] 𝓀[E] x), ← Algebra.smul_def]
        exact Submodule.smul_mem _ x (Submodule.subset_span (Set.mem_singleton _))
      have hle : Module.finrank 𝓀[F] 𝓀[E] ≤ 1 := by
        calc Module.finrank 𝓀[F] 𝓀[E]
            = Module.finrank 𝓀[F] (Submodule.span 𝓀[F] ({(1 : 𝓀[E])} : Set 𝓀[E])) := by
                rw [hspan]; exact (finrank_top 𝓀[F] 𝓀[E]).symm
          _ ≤ 1 := by simpa using finrank_span_le_card (R := 𝓀[F]) ({(1 : 𝓀[E])} : Set 𝓀[E])
      have h2eq : Module.finrank 𝓀[F] 𝓀[E] = 2 := by
        rw [← TauCeti.inertiaDegree_def, TauCeti.IsUnramified.inertiaDegree_eq_finrank,
          Algebra.IsQuadraticExtension.finrank_eq_two]
      omega
    obtain ⟨rbar, hrbar⟩ : ∃ r : 𝓀[E], r ∉ Set.range (algebraMap 𝓀[F] 𝓀[E]) := by
      by_contra h
      push Not at h
      exact hnsurj fun r ↦ h r
    obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective rbar
    let ysig : 𝒪[E] := ⟨σ (y : E), hsig y⟩
    let η₀ : 𝒪[E] := y - ysig
    have hη_unit : IsUnit η₀ := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hm
      have hres0 : IsLocalRing.residue 𝒪[E] η₀ = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr hm
      have h2y : (2 : 𝒪[E]) * y = algebraMap 𝒪[F] 𝒪[E] (Algebra.trace 𝒪[F] 𝒪[E] y) + η₀ := by
        apply Subtype.ext
        have hcoe : algebraMap F E ((Algebra.trace 𝒪[F] 𝒪[E] y : 𝒪[F]) : F) =
            algebraMap F E (Algebra.trace F E (y : E)) :=
          congrArg (algebraMap F E) (TauCeti.coe_trace_integerRing y)
        have htr : algebraMap F E (Algebra.trace F E (y : E)) = (y : E) + σ (y : E) :=
          Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ (y : E)
        change (2 : E) * (y : E) =
          algebraMap F E ((Algebra.trace 𝒪[F] 𝒪[E] y : 𝒪[F]) : F) + ((y : E) - σ (y : E))
        rw [hcoe, htr]; ring
      have hres_eq := congrArg (IsLocalRing.residue 𝒪[E]) h2y
      rw [map_mul, map_add, hres0, add_zero, hy, map_ofNat] at hres_eq
      have h2ne : (2 : 𝓀[E]) ≠ 0 := by
        have h2E : IsUnit (2 : 𝒪[E]) := by
          rw [← map_ofNat (algebraMap 𝒪[F] 𝒪[E]) 2]
          exact h2.map (algebraMap 𝒪[F] 𝒪[E]).toMonoidHom
        exact (h2E.map (IsLocalRing.residue 𝒪[E]).toMonoidHom).ne_zero
      have htrres : IsLocalRing.residue 𝒪[E]
            (algebraMap 𝒪[F] 𝒪[E] (Algebra.trace 𝒪[F] 𝒪[E] y)) =
          algebraMap 𝓀[F] 𝓀[E] (IsLocalRing.residue 𝒪[F] (Algebra.trace 𝒪[F] 𝒪[E] y)) :=
        rfl
      have hr_eq : rbar = algebraMap 𝓀[F] 𝓀[E]
          ((2 : 𝓀[F])⁻¹ * IsLocalRing.residue 𝒪[F] (Algebra.trace 𝒪[F] 𝒪[E] y)) := by
        have hmul := congrArg ((2 : 𝓀[E])⁻¹ * ·) hres_eq
        rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul, htrres,
          ← map_ofNat (algebraMap 𝓀[F] 𝓀[E]) 2, ← map_inv₀ (algebraMap 𝓀[F] 𝓀[E]),
          ← map_mul (algebraMap 𝓀[F] 𝓀[E])] at hmul
        exact hmul
      exact hrbar ⟨_, hr_eq.symm⟩
    refine ⟨hη_unit.unit, ?_⟩
    change σ ((η₀ : 𝒪[E]) : E) = -((η₀ : 𝒪[E]) : E)
    push_cast [η₀, ysig]
    rw [map_sub, h_inv_mem y]; ring
  · obtain ⟨δ, hδ⟩ := exists_trace_one_mem_integerRing σ hσ
    let δsig : 𝒪[E] := ⟨σ (δ : E), hsig δ⟩
    let η₀ : 𝒪[E] := δ - δsig
    have h2mF : (2 : 𝒪[F]) ∈ 𝓂[F] := by
      rw [← IsLocalRing.notMem_maximalIdeal] at h2
      exact not_not.mp h2
    have h2mE : (2 : 𝒪[E]) ∈ 𝓂[E] := by
      have hmap : algebraMap 𝒪[F] 𝒪[E] (2 : 𝒪[F]) ∈ 𝓂[F].map (algebraMap 𝒪[F] 𝒪[E]) :=
        Ideal.mem_map_of_mem _ h2mF
      rw [TauCeti.IsUnramified.map_maximalIdeal (K := F) (L := E), map_ofNat] at hmap
      exact hmap
    have hη_unit : IsUnit η₀ := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hm
      have h1 : (1 : 𝒪[E]) = η₀ + 2 * δsig := by
        apply Subtype.ext
        change (1 : E) = ((δ : E) - σ (δ : E)) + 2 * σ (δ : E)
        rw [← hδ]; ring
      have h1m : (1 : 𝒪[E]) ∈ 𝓂[E] := by
        rw [h1]
        exact Ideal.add_mem _ hm (Ideal.mul_mem_right _ _ h2mE)
      exact (Ideal.IsMaximal.ne_top inferInstance) ((Ideal.eq_top_iff_one _).mpr h1m)
    refine ⟨hη_unit.unit, ?_⟩
    change σ ((η₀ : 𝒪[E]) : E) = -((η₀ : 𝒪[E]) : E)
    push_cast [η₀, δsig]
    rw [map_sub, h_inv_mem δ]; ring

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem canonicalInertSkewForm_conjTranspose [StarRing E]
    {n : ℕ} {η : Eˣ} (hη : star (η : E) = -(η : E)) :
    (canonicalInertSkewForm n E η).valᴴ = -(canonicalInertSkewForm n E η).val := by
  have hJ_star : (ConjugateSelfDualBaseChange.antiDiagAltMatrix E n).map star =
      ConjugateSelfDualBaseChange.antiDiagAltMatrix E n := by
    ext i j
    simp only [Matrix.map_apply, ConjugateSelfDualBaseChange.antiDiagAltMatrix_apply]
    split_ifs
    · have : ((-1 : E) ^ i.1) = (((-1 : ℤ) ^ i.1 : ℤ) : E) := by push_cast; rfl
      rw [this, star_intCast]
    · exact star_zero E
  have hJH : (ConjugateSelfDualBaseChange.antiDiagAltMatrix E n)ᴴ =
      ((-1 : E) ^ (n - 1)) • ConjugateSelfDualBaseChange.antiDiagAltMatrix E n := by
    change ((ConjugateSelfDualBaseChange.antiDiagAltMatrix E n).map star)ᵀ = _
    rw [hJ_star, ConjugateSelfDualBaseChange.antiDiagAltMatrix_transpose]
  by_cases hn : Even n
  · simp only [canonicalInertSkewForm, hn, ↓reduceIte,
      ConjugateSelfDualBaseChange.antiDiagAltGL_val, hJH]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · ext i; exact Fin.elim0 i
    · obtain ⟨k, rfl⟩ := hn
      have hodd : k + k - 1 = 2 * (k - 1) + 1 := by omega
      rw [hodd, pow_add, pow_mul]
      simp
  · simp only [canonicalInertSkewForm, hn, ↓reduceIte, Units.val_mul,
      ConjugateSelfDualBaseChange.antiDiagAltGL_val]
    have hsc : (Units.map (Matrix.scalar (Fin n)).toMonoidHom η : Matrix (Fin n) (Fin n) E) =
        (η : E) • 1 := by
      change Matrix.scalar (Fin n) (η : E) = _; rw [Matrix.scalar_apply, ← smul_one_eq_diagonal]
    rw [hsc, Matrix.smul_mul, Matrix.one_mul, conjTranspose_smul, hη, hJH]
    have hev : (-1 : E) ^ (n - 1) = 1 := by
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
      rw [hk, show 2 * k + 1 - 1 = 2 * k by omega, pow_mul]
      simp
    rw [hev, one_smul, neg_smul]

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem canonicalInertSkewForm_mem_integral {n : ℕ} {η : Eˣ}
    (hη1 : (η : E) ∈ 𝒪[E]) (hη2 : (↑η⁻¹ : E) ∈ 𝒪[E]) :
    canonicalInertSkewForm n E η ∈ GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[E] := by
  have hJ : ConjugateSelfDualBaseChange.antiDiagAltGL E n ∈
      GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[E] := by
    have hJ1 : ∀ i j, ConjugateSelfDualBaseChange.antiDiagAltMatrix E n i j ∈ 𝒪[E] := fun i j ↦ by
      rw [ConjugateSelfDualBaseChange.antiDiagAltMatrix_apply]
      split_ifs
      · exact (𝒪[E]).pow_mem (neg_mem (𝒪[E]).one_mem) _
      · exact (𝒪[E]).zero_mem
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [ConjugateSelfDualBaseChange.antiDiagAltGL_val]; exact hJ1 i j
    · rw [ConjugateSelfDualBaseChange.antiDiagAltGL_inv_val, Matrix.transpose_apply]
      exact hJ1 j i
  by_cases hn : Even n
  · simp only [canonicalInertSkewForm, hn, ↓reduceIte]; exact hJ
  · simp only [canonicalInertSkewForm, hn, ↓reduceIte]
    refine Subgroup.mul_mem _ ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ hJ
    · change Matrix.scalar (Fin n) (η : E) i j ∈ 𝒪[E]
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> [exact hη1; exact (𝒪[E]).zero_mem]
    · change Matrix.scalar (Fin n) (↑η⁻¹ : E) i j ∈ 𝒪[E]
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> [exact hη2; exact (𝒪[E]).zero_mem]

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem u_canonicalInertSkewForm_eq_quasiSplitUnitaryGroup [StarRing E]
    (n : ℕ) (η : Eˣ) (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hstar : ∀ x : E, star x = σ x) :
    U (canonicalInertSkewForm n E η).val =
      ConjugateSelfDualBaseChange.quasiSplitUnitaryGroup σ hσ n := by
  ext g
  rw [mem_U_iff, ConjugateSelfDualBaseChange.mem_quasiSplitUnitaryGroup_iff_form]
  have hmap : (g : Matrix (Fin n) (Fin n) E).map σ = (g : Matrix (Fin n) (Fin n) E).map star := by
    ext i j; exact (hstar _).symm
  rw [hmap]
  change _ ↔ g.valᴴ * ConjugateSelfDualBaseChange.antiDiagAltMatrix E n * g.val =
    ConjugateSelfDualBaseChange.antiDiagAltMatrix E n
  have hJ_equiv : g.val * ConjugateSelfDualBaseChange.antiDiagAltMatrix E n * g.valᴴ =
      ConjugateSelfDualBaseChange.antiDiagAltMatrix E n ↔
      g.valᴴ * ConjugateSelfDualBaseChange.antiDiagAltMatrix E n * g.val =
      ConjugateSelfDualBaseChange.antiDiagAltMatrix E n := by
    have hmul := ConjugateSelfDualBaseChange.antiDiagAltMatrix_mul_self E n
    have hJinv : ConjugateSelfDualBaseChange.antiDiagAltMatrix E n *
        (((-1 : E) ^ (n - 1)) • ConjugateSelfDualBaseChange.antiDiagAltMatrix E n) = 1 := by
      rw [Matrix.mul_smul, hmul, smul_smul, ← pow_add, ← two_mul, pow_mul]; simp
    have hinvJ : (((-1 : E) ^ (n - 1)) • ConjugateSelfDualBaseChange.antiDiagAltMatrix E n) *
        ConjugateSelfDualBaseChange.antiDiagAltMatrix E n = 1 := by
      rw [Matrix.smul_mul, hmul, smul_smul, ← pow_add, ← two_mul, pow_mul]; simp
    let JGL : GL (Fin n) E :=
      ⟨ConjugateSelfDualBaseChange.antiDiagAltMatrix E n,
        ((-1 : E) ^ (n - 1)) • ConjugateSelfDualBaseChange.antiDiagAltMatrix E n,
        hJinv, hinvJ⟩
    let gH : GL (Fin n) E :=
      ⟨g.valᴴ, ((g⁻¹).val)ᴴ,
        by rw [← conjTranspose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
             conjTranspose_one],
        by rw [← conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
             conjTranspose_one]⟩
    have hJinv_eq : ((-1 : E) ^ (n - 1)) • (JGL⁻¹).val =
        ConjugateSelfDualBaseChange.antiDiagAltMatrix E n := by
      change ((-1 : E) ^ (n - 1)) • (((-1 : E) ^ (n - 1)) • _) = _
      rw [smul_smul, ← pow_add, ← two_mul, pow_mul]; simp
    constructor <;> intro h
    · have hu : g * JGL * gH = JGL := Units.ext (by simpa [JGL, gH] using h)
      have hinv : gH⁻¹ * JGL⁻¹ * g⁻¹ = JGL⁻¹ := by
        have := congrArg Inv.inv hu
        simpa [_root_.mul_inv_rev, mul_assoc] using this
      have h2 : gH * JGL⁻¹ * g = JGL⁻¹ := by
        calc gH * JGL⁻¹ * g = gH * (gH⁻¹ * JGL⁻¹ * g⁻¹) * g := by rw [hinv]
          _ = JGL⁻¹ := by simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one]
      have h2m := congrArg (fun x : GL (Fin n) E ↦ ((-1 : E) ^ (n - 1)) • x.val) h2
      rw [Units.val_mul, Units.val_mul, ← Matrix.smul_mul, ← Matrix.mul_smul, hJinv_eq] at h2m
      exact h2m
    · have hu : gH * JGL * g = JGL := Units.ext (by simpa [JGL, gH] using h)
      have hinv : g⁻¹ * JGL⁻¹ * gH⁻¹ = JGL⁻¹ := by
        have := congrArg Inv.inv hu
        simpa [_root_.mul_inv_rev, mul_assoc] using this
      have h2 : g * JGL⁻¹ * gH = JGL⁻¹ := by
        calc g * JGL⁻¹ * gH = g * (g⁻¹ * JGL⁻¹ * gH⁻¹) * gH := by rw [hinv]
          _ = JGL⁻¹ := by simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one]
      have h2m := congrArg (fun x : GL (Fin n) E ↦ ((-1 : E) ^ (n - 1)) • x.val) h2
      rw [Units.val_mul, Units.val_mul, ← Matrix.smul_mul, ← Matrix.mul_smul, hJinv_eq] at h2m
      exact h2m
  by_cases hn : Even n
  · simpa only [canonicalInertSkewForm, hn, ↓reduceIte,
      ConjugateSelfDualBaseChange.antiDiagAltGL_val] using hJ_equiv
  · simp only [canonicalInertSkewForm, hn, ↓reduceIte, Units.val_mul,
      ConjugateSelfDualBaseChange.antiDiagAltGL_val]
    have hsc : (Units.map (Matrix.scalar (Fin n)).toMonoidHom η : Matrix (Fin n) (Fin n) E) =
        (η : E) • 1 := by
      change Matrix.scalar (Fin n) (η : E) = _; rw [Matrix.scalar_apply, ← smul_one_eq_diagonal]
    rw [hsc, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hη_inj : ∀ A B : Matrix (Fin n) (Fin n) E, (η : E) • A = (η : E) • B ↔ A = B :=
      fun A B ↦ ⟨fun h ↦ by
        have := congrArg (fun M ↦ (↑η⁻¹ : E) • M) h
        simpa [smul_smul] using this, fun h ↦ congrArg _ h⟩
    rw [hη_inj]
    exact hJ_equiv

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem cayleyDoublingEmbed_inert_mem_compact [StarRing E]
    {n : ℕ} {H : GL (Fin n) E} (hH : H.valᴴ = -H.val)
    (hHint : H ∈ GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[E])
    {δ : 𝒪[E]} (hδ : (δ : E) + star (δ : E) = 1)
    (hstar_int : ∀ x : E, x ∈ 𝒪[E] → star x ∈ 𝒪[E])
    {k₁ k₂ : U H.val} (hk₁ : k₁ ∈ inertUnitaryCompact H.val)
    (hk₂ : k₂ ∈ inertUnitaryCompact H.val) :
    cayleyDoublingEmbed H hH (δ : E) hδ (k₁, k₂) ∈ inertSiegelCompact n E := by
  rw [mem_inertSiegelCompact_iff]
  set S := cayleyDoublingGL H (δ : E) hδ
  have hS : S ∈ GeneralLinearGroup.integralSubgroup (Fin n ⊕ Fin n) 𝒪[E] := by
    have hδs : star (δ : E) ∈ 𝒪[E] := hstar_int δ δ.2
    have h1 : ∀ i j : Fin n, (1 : Matrix (Fin n) (Fin n) E) i j ∈ 𝒪[E] := fun i j ↦ by
      rw [Matrix.one_apply]; split_ifs <;> [exact (𝒪[E]).one_mem; exact (𝒪[E]).zero_mem]
    rw [GeneralLinearGroup.mem_integralSubgroup_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [coe_cayleyDoublingGL, cayleyDoublingMatrix_def]
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      · exact h1 i j
      · exact neg_mem (mul_mem δ.2 (hHint.1 i j))
      · exact neg_mem (h1 i j)
      · exact neg_mem (mul_mem hδs (hHint.1 i j))
    · rw [coe_cayleyDoublingGL_inv]
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      · exact mul_mem hδs (h1 i j)
      · exact neg_mem (mul_mem δ.2 (h1 i j))
      · exact neg_mem (hHint.2 i j)
      · exact neg_mem (hHint.2 i j)
  have hbinv : (blockDiagPairGL k₁.1 k₂.1)⁻¹ = blockDiagPairGL k₁.1⁻¹ k₂.1⁻¹ := by
    have hmul : blockDiagPairGL k₁.1 k₂.1 * blockDiagPairGL k₁.1⁻¹ k₂.1⁻¹ = 1 := by
      rw [← blockDiagPairGL_mul, mul_inv_cancel, mul_inv_cancel]
      exact Units.ext <| by
        rw [coe_blockDiagPairGL, Units.val_one, Units.val_one, fromBlocks_one]
    exact inv_eq_of_mul_eq_one_right hmul
  have hblk : blockDiagPairGL k₁.1 k₂.1 ∈
      GeneralLinearGroup.integralSubgroup (Fin n ⊕ Fin n) 𝒪[E] := by
    rw [mem_inertUnitaryCompact_iff, GeneralLinearGroup.mem_integralSubgroup_iff] at hk₁ hk₂
    rw [GeneralLinearGroup.mem_integralSubgroup_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rcases i with i | i <;> rcases j with j | j <;>
        simp only [coe_blockDiagPairGL, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂]
      · exact hk₁.1 i j
      · exact (𝒪[E]).zero_mem
      · exact (𝒪[E]).zero_mem
      · exact hk₂.1 i j
    · rw [hbinv]
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [coe_blockDiagPairGL, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂]
      · exact hk₁.2 i j
      · exact (𝒪[E]).zero_mem
      · exact (𝒪[E]).zero_mem
      · exact hk₂.2 i j
  have hcoe : (cayleyDoublingEmbed H hH (δ : E) hδ (k₁, k₂)).1 =
      S⁻¹ * blockDiagPairGL k₁.1 k₂.1 * S :=
    Units.ext <| by
      rw [cayleyDoublingEmbed_coe, Units.val_mul, Units.val_mul, coe_blockDiagPairGL,
        coe_cayleyDoublingGL]
  rw [hcoe]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hS) hblk) hS

/-- **Inert Siegel Iwasawa decomposition**: $\mathrm{U}(n, n)(E) = P_S(E) \cdot K_{2n}$
for any unramified quadratic extension $E/F$ of non-Archimedean local fields (valid in all
residue characteristics, including $2$). -/
theorem exists_inert_siegel_iwasawa [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ x : E, star x = σ x)
    (n : ℕ) (g : unitaryGroupNN n E) :
    ∃ p ∈ siegelParabolic n E, ∃ k ∈ inertSiegelCompact n E, g = p * k := by
  have hstar_int : ∀ x : E, x ∈ 𝒪[E] → star x ∈ 𝒪[E] := fun x hx ↦ by
    rw [hstar, Valuation.mem_integer_iff, AlgEquiv.valuation_eq]; exact hx
  obtain ⟨δ, hδ⟩ := exists_trace_one_mem_integerRing σ hσ
  have hδ_star : (δ : E) + star (δ : E) = 1 := by rw [hstar]; exact hδ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  let M := g.1.val
  let C := M.toBlocks₂₁
  let D := M.toBlocks₂₂
  let A₀ := M.toBlocks₁₁
  let B₀ := M.toBlocks₁₂
  have hM_blk : M = Matrix.fromBlocks A₀ B₀ C D := (fromBlocks_toBlocks M).symm
  have hCD : C * Dᴴ = D * Cᴴ := (unitaryGroupNN_blocks_iff.mp g.2).2.2
  have hunit_right : C * (-B₀ᴴ) + D * A₀ᴴ = 1 := by
    have hmul : M * (g⁻¹).1.val = 1 := by
      change g.1.val * (g.1⁻¹).val = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [unitaryGroupNN_inv_blocks g, hM_blk, fromBlocks_multiply, ← fromBlocks_one] at hmul
    exact (fromBlocks_inj.mp hmul).2.2.2
  obtain ⟨m₁, hm₁⟩ := TauCeti.exists_mem_scaledIntegerBox (K := E) hϖ
    (fun p : Fin n × Fin n ⊕ Fin n × Fin n ↦
      Sum.elim (fun ij ↦ C ij.1 ij.2) (fun ij ↦ D ij.1 ij.2) p)
  obtain ⟨m₂, hm₂⟩ := TauCeti.exists_mem_scaledIntegerBox (K := E) hϖ
    (fun p : Fin n × Fin n ⊕ Fin n × Fin n ↦
      Sum.elim (fun ij ↦ (-B₀ᴴ) ij.1 ij.2) (fun ij ↦ A₀ᴴ ij.1 ij.2) p)
  let c : 𝒪[E] := ϖ ^ m₁
  let c' : 𝒪[E] := ϖ ^ m₂
  have hc_ne : (c : E) ≠ 0 := by
    have : c ≠ 0 := pow_ne_zero _ hϖ.ne_zero
    exact fun h0 ↦ this (Subtype.ext h0)
  have hc'_ne : (c' : E) ≠ 0 := by
    have : c' ≠ 0 := pow_ne_zero _ hϖ.ne_zero
    exact fun h0 ↦ this (Subtype.ext h0)
  have hC1 : ∀ i j, (c : E) * C i j ∈ 𝒪[E] := fun i j ↦
    (TauCeti.mem_scaledIntegerBox.mp hm₁) (Sum.inl (i, j))
  have hD1 : ∀ i j, (c : E) * D i j ∈ 𝒪[E] := fun i j ↦
    (TauCeti.mem_scaledIntegerBox.mp hm₁) (Sum.inr (i, j))
  have hU1 : ∀ i j, (c' : E) * (-B₀ᴴ) i j ∈ 𝒪[E] := fun i j ↦
    (TauCeti.mem_scaledIntegerBox.mp hm₂) (Sum.inl (i, j))
  have hU2 : ∀ i j, (c' : E) * A₀ᴴ i j ∈ 𝒪[E] := fun i j ↦
    (TauCeti.mem_scaledIntegerBox.mp hm₂) (Sum.inr (i, j))
  let C₁ : Matrix (Fin n) (Fin n) 𝒪[E] := Matrix.of fun i j ↦ ⟨(c : E) * C i j, hC1 i j⟩
  let D₁ : Matrix (Fin n) (Fin n) 𝒪[E] := Matrix.of fun i j ↦ ⟨(c : E) * D i j, hD1 i j⟩
  let U₁ : Matrix (Fin n) (Fin n) 𝒪[E] := Matrix.of fun i j ↦ ⟨(c' : E) * (-B₀ᴴ) i j, hU1 i j⟩
  let U₂ : Matrix (Fin n) (Fin n) 𝒪[E] := Matrix.of fun i j ↦ ⟨(c' : E) * A₀ᴴ i j, hU2 i j⟩
  have hCU : C₁ * U₁ + D₁ * U₂ = (c * c') • (1 : Matrix (Fin n) (Fin n) 𝒪[E]) := by
    ext i j
    change (𝒪[E]).subtype ((C₁ * U₁ + D₁ * U₂) i j) =
      (𝒪[E]).subtype (((c * c') • (1 : Matrix (Fin n) (Fin n) 𝒪[E])) i j)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, map_add, map_sum, map_mul, Subring.subtype_apply]
    have hij := congrFun (congrFun hunit_right i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] at hij
    calc ∑ k, ((c : E) * C i k) * ((c' : E) * (-B₀ᴴ) k j) +
          ∑ k, ((c : E) * D i k) * ((c' : E) * A₀ᴴ k j)
        = (c : E) * (c' : E) * (∑ k, C i k * (-B₀ᴴ) k j + ∑ k, D i k * A₀ᴴ k j) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
            (Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ = (c : E) * (c' : E) * (if i = j then 1 else 0) := by rw [hij]
      _ = (c : E) * (c' : E) * ((if i = j then (1 : 𝒪[E]) else 0 : 𝒪[E]) : E) := by
          split_ifs <;> simp only [Subring.coe_one, Subring.coe_zero, mul_one, mul_zero]
  let colC : Fin n → (Fin n → 𝒪[E]) := fun j i ↦ C₁ i j
  let colD : Fin n → (Fin n → 𝒪[E]) := fun j i ↦ D₁ i j
  let L : Submodule 𝒪[E] (Fin n → 𝒪[E]) :=
    Submodule.span 𝒪[E] (Set.range colC ∪ Set.range colD)
  have hsingle_mem : ∀ j : Fin n, (c * c') • Pi.single j (1 : 𝒪[E]) ∈ L := fun j ↦ by
    have heq : (c * c') • Pi.single j (1 : 𝒪[E]) =
        ∑ k : Fin n, U₁ k j • colC k + ∑ k : Fin n, U₂ k j • colD k := by
      funext i
      have h := congrFun (congrFun hCU i) j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at h
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.single_apply,
        colC, colD]
      calc (c * c') * (if i = j then (1 : 𝒪[E]) else 0)
          = ∑ k, C₁ i k * U₁ k j + ∑ k, D₁ i k * U₂ k j := h.symm
        _ = ∑ k, U₁ k j * C₁ i k + ∑ k, U₂ k j * D₁ i k := by
            congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [heq]
    exact add_mem
      (sum_mem fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_union_left _ ⟨k, rfl⟩)))
      (sum_mem fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_union_right _ ⟨k, rfl⟩)))
  let b0 := Pi.basisFun 𝒪[E] (Fin n)
  obtain ⟨r, bL⟩ := Submodule.basisOfPid b0 L
  let vecE : Fin r → (Fin n → E) := fun k i ↦ ((bL k : Fin n → 𝒪[E]) i : E)
  have hvec_indep : LinearIndependent E vecE := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    obtain ⟨m₃, hm₃⟩ := TauCeti.exists_mem_scaledIntegerBox (K := E) hϖ α
    let d₀ : 𝒪[E] := ϖ ^ m₃
    have hd₀_ne : (d₀ : E) ≠ 0 := by
      have : d₀ ≠ 0 := pow_ne_zero _ hϖ.ne_zero
      exact fun h0 ↦ this (Subtype.ext h0)
    let a : Fin r → 𝒪[E] := fun k ↦ ⟨(d₀ : E) * α k, (TauCeti.mem_scaledIntegerBox.mp hm₃) k⟩
    have ha_sum : ∑ k : Fin r, a k • (bL k : L) = 0 := by
      apply Subtype.ext; funext i; apply Subtype.ext
      change (𝒪[E]).subtype ((∑ k : Fin r, a k • (bL k : L) : L).1 i) = 0
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul, map_sum, map_mul, Subring.subtype_apply]
      have hi := congrFun hα i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecE] at hi
      calc ∑ k, ((d₀ : E) * α k) * ((bL k : Fin n → 𝒪[E]) i : E)
          = (d₀ : E) * ∑ k, α k * ((bL k : Fin n → 𝒪[E]) i : E) := by
            simp only [Finset.mul_sum, mul_assoc]
        _ = 0 := by rw [hi, mul_zero]
    have ha0 := (Fintype.linearIndependent_iff.mp bL.linearIndependent) a ha_sum
    intro k
    have hak : (d₀ : E) * α k = 0 := congrArg Subtype.val (ha0 k)
    exact (mul_eq_zero.mp hak).resolve_left hd₀_ne
  have hvec_span : Submodule.span E (Set.range vecE) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hsingleE : ∀ j : Fin n, Pi.single j (1 : E) ∈ Submodule.span E (Set.range vecE) := by
      intro j
      let z : L := ⟨(c * c') • Pi.single j (1 : 𝒪[E]), hsingle_mem j⟩
      have hz_eq := bL.sum_repr z
      have hcoord : ((c : E) * (c' : E)) • Pi.single j (1 : E) =
          ∑ k : Fin r, ((bL.repr z k : 𝒪[E]) : E) • vecE k := by
        ext i
        have h := congrFun (congrArg Subtype.val hz_eq) i
        have h' := congrArg (𝒪[E]).subtype h
        simp only [z, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Submodule.coe_sum,
          Finset.sum_apply, Submodule.coe_smul, map_sum, map_mul,
          Subring.subtype_apply, vecE] at h' ⊢
        split_ifs at h' ⊢
        · simpa [mul_comm] using h'.symm
        · simpa using h'.symm
      have hcc_ne : (c : E) * (c' : E) ≠ 0 := mul_ne_zero hc_ne hc'_ne
      have hmem : ((c : E) * (c' : E)) • Pi.single j (1 : E) ∈
          Submodule.span E (Set.range vecE) := by
        rw [hcoord]
        exact sum_mem fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      have hmem2 := Submodule.smul_mem _ ((c : E) * (c' : E))⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hcc_ne, one_smul] at hmem2
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : E) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (hsingleE j)
  have hrn : r = n := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hvec_indep (by rw [hvec_span]))
    simp at h1
    exact h1.symm
  let e : Fin r ≃ Fin n := finCongr hrn
  let bL' : Module.Basis (Fin n) 𝒪[E] L := bL.reindex e
  let vecE' : Fin n → (Fin n → E) := fun k i ↦ ((bL' k : Fin n → 𝒪[E]) i : E)
  have hvec'_eq : vecE' = vecE ∘ e.symm := by
    funext k i
    simp [vecE', vecE, bL']
  have hvec'_indep : LinearIndependent E vecE' := by
    rw [hvec'_eq]
    exact hvec_indep.comp e.symm e.symm.injective
  have hvec'_span : Submodule.span E (Set.range vecE') = ⊤ := by
    rw [hvec'_eq, Set.range_comp, e.symm.range_eq_univ, Set.image_univ]
    exact hvec_span
  have hcoe_alg : ∀ x : 𝒪[E], algebraMap 𝒪[E] E x = (x : E) := fun _ ↦ rfl
  let B_E : Module.Basis (Fin n) E (Fin n → E) :=
    Module.Basis.mk hvec'_indep (by rw [hvec'_span])
  let d₀E : Matrix (Fin n) (Fin n) E := Matrix.of fun i j ↦ vecE' j i
  have hd₀E_eq : d₀E = (Pi.basisFun E (Fin n)).toMatrix B_E := by
    ext i j; simp [d₀E, B_E, Module.Basis.toMatrix_apply]
  let d₀GL : GL (Fin n) E :=
    ⟨d₀E, B_E.toMatrix (Pi.basisFun E (Fin n)),
      by rw [hd₀E_eq, Module.Basis.toMatrix_mul_toMatrix_flip],
      by rw [hd₀E_eq, Module.Basis.toMatrix_mul_toMatrix_flip]⟩
  let dInv := (d₀GL⁻¹ : GL (Fin n) E).val
  have hd_mul : dInv * d₀E = 1 := by
    change (d₀GL⁻¹).val * d₀GL.val = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  let V : Matrix (Fin n) (Fin n) 𝒪[E] :=
    Matrix.of fun i j ↦ bL'.repr ⟨colC j, Submodule.subset_span (Set.mem_union_left _ ⟨j, rfl⟩)⟩ i
  let W : Matrix (Fin n) (Fin n) 𝒪[E] :=
    Matrix.of fun i j ↦ bL'.repr ⟨colD j, Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩)⟩ i
  have hC1_eq : (d₀E * V.map (algebraMap 𝒪[E] E)) = C₁.map (algebraMap 𝒪[E] E) := by
    ext i j
    have hsum := bL'.sum_repr
      ⟨colC j, Submodule.subset_span (Set.mem_union_left _ ⟨j, rfl⟩)⟩
    have hi := congrArg (𝒪[E]).subtype (congrFun (congrArg Subtype.val hsum) i)
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, Submodule.coe_sum,
      Finset.sum_apply, Submodule.coe_smul, map_sum,
      Subring.subtype_apply, hcoe_alg, d₀E, vecE', V, colC] at hi ⊢
    simpa [mul_comm] using hi
  have hD1_eq : (d₀E * W.map (algebraMap 𝒪[E] E)) = D₁.map (algebraMap 𝒪[E] E) := by
    ext i j
    have hsum := bL'.sum_repr
      ⟨colD j, Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩)⟩
    have hi := congrArg (𝒪[E]).subtype (congrFun (congrArg Subtype.val hsum) i)
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, Submodule.coe_sum,
      Finset.sum_apply, Submodule.coe_smul, map_sum,
      Subring.subtype_apply, hcoe_alg, d₀E, vecE', W, colD] at hi ⊢
    simpa [mul_comm] using hi
  let cGL : GL (Fin n) E := Units.map (Matrix.scalar (Fin n)).toMonoidHom
    (Units.mk0 (c : E) hc_ne)
  let d : GL (Fin n) E := cGL * d₀GL⁻¹
  have hd_val : (d : Matrix (Fin n) (Fin n) E) = (c : E) • dInv := by
    change (Matrix.scalar (Fin n) (c : E) : Matrix _ _ E) * dInv = _
    rw [Matrix.scalar_apply, ← smul_one_eq_diagonal, Matrix.smul_mul, Matrix.one_mul]
  have hdC : (d : Matrix (Fin n) (Fin n) E) * C = V.map (algebraMap 𝒪[E] E) := by
    have hC1_val : C₁.map (algebraMap 𝒪[E] E) = (c : E) • C := by
      ext i j; simp [C₁, hcoe_alg]
    rw [hd_val, Matrix.smul_mul, ← Matrix.mul_smul, ← hC1_val, ← hC1_eq, ← Matrix.mul_assoc,
      hd_mul, Matrix.one_mul]
  have hdD : (d : Matrix (Fin n) (Fin n) E) * D = W.map (algebraMap 𝒪[E] E) := by
    have hD1_val : D₁.map (algebraMap 𝒪[E] E) = (c : E) • D := by
      ext i j; simp [D₁, hcoe_alg]
    rw [hd_val, Matrix.smul_mul, ← Matrix.mul_smul, ← hD1_val, ← hD1_eq, ← Matrix.mul_assoc,
      hd_mul, Matrix.one_mul]
  let ψ : (Fin n → 𝒪[E]) × (Fin n → 𝒪[E]) →ₗ[𝒪[E]] (Fin n → 𝒪[E]) :=
    { toFun := fun p ↦ ∑ l, p.1 l • colC l + ∑ l, p.2 l • colD l
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r p ↦ by
        change ∑ l, (r * p.1 l) • colC l + ∑ l, (r * p.2 l) • colD l =
          r • (∑ l, p.1 l • colC l + ∑ l, p.2 l • colD l)
        rw [smul_add, Finset.smul_sum, Finset.smul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ mul_smul _ _ _ }
  have hL_le : L ≤ LinearMap.range ψ := by
    refine Submodule.span_le.mpr ?_
    rintro x (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · refine ⟨(Pi.single l (1 : 𝒪[E]), 0), ?_⟩
      dsimp [ψ]
      change ∑ m, (Pi.single l (1 : 𝒪[E]) : Fin n → 𝒪[E]) m • colC m +
        ∑ m, (0 : 𝒪[E]) • colD m = colC l
      simp [Pi.single_apply]
    · refine ⟨(0, Pi.single l (1 : 𝒪[E])), ?_⟩
      dsimp [ψ]
      change ∑ m, (0 : 𝒪[E]) • colC m +
        ∑ m, (Pi.single l (1 : 𝒪[E]) : Fin n → 𝒪[E]) m • colD m = colD l
      simp [Pi.single_apply]
  have hmem_span : ∀ k : Fin n, ∃ p : (Fin n → 𝒪[E]) × (Fin n → 𝒪[E]),
      (bL' k : Fin n → 𝒪[E]) = ∑ l, p.1 l • colC l + ∑ l, p.2 l • colD l := fun k ↦ by
    obtain ⟨p, hp⟩ := hL_le (bL' k).2
    exact ⟨p, hp.symm⟩
  choose p_k hp_k using hmem_span
  let P₁ : Matrix (Fin n) (Fin n) 𝒪[E] := Matrix.of fun l k ↦ (p_k k).1 l
  let P₂ : Matrix (Fin n) (Fin n) 𝒪[E] := Matrix.of fun l k ↦ (p_k k).2 l
  have hd₀_eq : d₀E = C₁.map (algebraMap 𝒪[E] E) * P₁.map (algebraMap 𝒪[E] E) +
      D₁.map (algebraMap 𝒪[E] E) * P₂.map (algebraMap 𝒪[E] E) := by
    ext i k
    have hi := congrArg (𝒪[E]).subtype (congrFun (hp_k k) i)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul,
      Subring.subtype_apply, hcoe_alg, d₀E, vecE', colC, colD, P₁, P₂] at hi ⊢
    rw [hi]
    congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ ?_ <;> ring
  have hVPW : V.map (algebraMap 𝒪[E] E) * P₁.map (algebraMap 𝒪[E] E) +
      W.map (algebraMap 𝒪[E] E) * P₂.map (algebraMap 𝒪[E] E) = 1 := by
    have hm := congrArg (dInv * ·) hd₀_eq
    have hV1 : dInv * C₁.map (algebraMap 𝒪[E] E) = V.map (algebraMap 𝒪[E] E) := by
      rw [← hC1_eq, ← Matrix.mul_assoc, hd_mul, Matrix.one_mul]
    have hW1 : dInv * D₁.map (algebraMap 𝒪[E] E) = W.map (algebraMap 𝒪[E] E) := by
      rw [← hD1_eq, ← Matrix.mul_assoc, hd_mul, Matrix.one_mul]
    rw [hd_mul, Matrix.mul_add, ← Matrix.mul_assoc, hV1, ← Matrix.mul_assoc, hW1] at hm
    exact hm.symm
  let VE := V.map (algebraMap 𝒪[E] E)
  let WE := W.map (algebraMap 𝒪[E] E)
  let P₁E := P₁.map (algebraMap 𝒪[E] E)
  let P₂E := P₂.map (algebraMap 𝒪[E] E)
  have hVW_herm : VE * WEᴴ = WE * VEᴴ := by
    change V.map (algebraMap 𝒪[E] E) * (W.map (algebraMap 𝒪[E] E))ᴴ =
      W.map (algebraMap 𝒪[E] E) * (V.map (algebraMap 𝒪[E] E))ᴴ
    rw [← hdC, ← hdD, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc d.val * C * (Dᴴ * d.valᴴ) = d.val * (C * Dᴴ) * d.valᴴ := by simp only [Matrix.mul_assoc]
      _ = d.val * (D * Cᴴ) * d.valᴴ := by rw [hCD]
      _ = d.val * D * (Cᴴ * d.valᴴ) := by simp only [Matrix.mul_assoc]
  let A₀' := P₂Eᴴ
  let B₀' := -P₁Eᴴ
  have hAB0 : A₀' * WEᴴ - B₀' * VEᴴ = 1 := by
    have h1 := congrArg Matrix.conjTranspose hVPW
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_one] at h1
    dsimp [A₀', B₀']
    rw [Matrix.neg_mul, sub_neg_eq_add, add_comm]
    exact h1
  let S₀ := A₀' * B₀'ᴴ - B₀' * A₀'ᴴ
  have hS₀ : S₀ᴴ = -S₀ := by
    dsimp [S₀]
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose]
    abel
  let H := -((δ : E) • S₀)
  let A := A₀' - H * VE
  let B := B₀' - H * WE
  have hAB_12 : A * WEᴴ - B * VEᴴ = 1 := by
    dsimp [A, B]
    calc (A₀' - H * VE) * WEᴴ - (B₀' - H * WE) * VEᴴ
        = (A₀' * WEᴴ - B₀' * VEᴴ) - H * (VE * WEᴴ - WE * VEᴴ) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = 1 - H * 0 := by rw [hAB0, hVW_herm, sub_self]
      _ = 1 := by rw [Matrix.mul_zero, sub_zero]
  have hAB_11 : A * Bᴴ = B * Aᴴ := by
    apply sub_eq_zero.mp
    have hVE_BE : VE * B₀'ᴴ - WE * A₀'ᴴ = -1 := by
      have h1 := congrArg Matrix.conjTranspose hAB0
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_one] at h1
      have h1' : WE * A₀'ᴴ - VE * B₀'ᴴ = 1 := by
        simpa only [conjTranspose_conjTranspose] using h1
      calc VE * B₀'ᴴ - WE * A₀'ᴴ = -(WE * A₀'ᴴ - VE * B₀'ᴴ) := by abel
        _ = -1 := by rw [h1']
    have hHH : H - Hᴴ = -S₀ := by
      dsimp [H]
      rw [conjTranspose_neg, conjTranspose_smul, hS₀, smul_neg, neg_neg, sub_eq_add_neg,
        ← neg_add, ← add_smul, hδ_star, one_smul]
    dsimp [A, B]
    rw [conjTranspose_sub, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul]
    calc (A₀' - H * VE) * (B₀'ᴴ - WEᴴ * Hᴴ) - (B₀' - H * WE) * (A₀'ᴴ - VEᴴ * Hᴴ)
        = (A₀' * B₀'ᴴ - B₀' * A₀'ᴴ) - (A₀' * WEᴴ - B₀' * VEᴴ) * Hᴴ -
            H * (VE * B₀'ᴴ - WE * A₀'ᴴ) + H * (VE * WEᴴ - WE * VEᴴ) * Hᴴ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = S₀ - 1 * Hᴴ - H * (-1) + H * 0 * Hᴴ := by
          rw [hAB0, hVE_BE, hVW_herm, sub_self]
      _ = S₀ + (H - Hᴴ) := by
          simp only [Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_zero,
            Matrix.zero_mul, sub_neg_eq_add, add_zero]
          abel
      _ = 0 := by rw [hHH, add_neg_cancel]
  let k₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := Matrix.fromBlocks A B VE WE
  let k₀Inv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E :=
    -(splitSkewForm n E * k₀ᴴ * splitSkewForm n E)
  have hk₀_unitary : k₀ * splitSkewForm n E * k₀ᴴ = splitSkewForm n E := by
    rw [splitSkewForm_def, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
      zero_add, add_zero, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hAB_11, neg_add_cancel]
    · rw [neg_add_eq_sub]; exact hAB_12
    · have h21 := congrArg Matrix.conjTranspose hAB_12
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_conjTranspose, conjTranspose_one] at h21
      calc -(WE * Aᴴ) + VE * Bᴴ = -(WE * Aᴴ - VE * Bᴴ) := by abel
        _ = -1 := by rw [h21]
    · rw [hVW_herm, neg_add_cancel]
  have hk₀_mul : k₀ * k₀Inv = 1 := by
    dsimp [k₀Inv]
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hk₀_unitary,
      splitSkewForm_mul_self, neg_neg]
  have hk₀_inv_mul : k₀Inv * k₀ = 1 := mul_eq_one_comm.mpr hk₀_mul
  let kGL : GL (Fin n ⊕ Fin n) E := ⟨k₀, k₀Inv, hk₀_mul, hk₀_inv_mul⟩
  let k : unitaryGroupNN n E := ⟨kGL, (mem_unitaryGroupNN_iff).mpr hk₀_unitary⟩
  have hk_mem : k ∈ inertSiegelCompact n E := by
    have hVE : ∀ i j, VE i j ∈ 𝒪[E] := fun i j ↦ (V i j).2
    have hWE : ∀ i j, WE i j ∈ 𝒪[E] := fun i j ↦ (W i j).2
    have hP1 : ∀ i j, P₁E i j ∈ 𝒪[E] := fun i j ↦ (P₁ i j).2
    have hP2 : ∀ i j, P₂E i j ∈ 𝒪[E] := fun i j ↦ (P₂ i j).2
    have hA₀' : ∀ i j, A₀' i j ∈ 𝒪[E] := fun i j ↦ hstar_int _ (hP2 j i)
    have hB₀' : ∀ i j, B₀' i j ∈ 𝒪[E] := fun i j ↦ neg_mem (hstar_int _ (hP1 j i))
    have hS₀m : ∀ i j, S₀ i j ∈ 𝒪[E] := fun i j ↦ by
      dsimp [S₀, Matrix.sub_apply, Matrix.mul_apply]
      exact sub_mem (sum_mem fun l _ ↦ mul_mem (hA₀' i l) (hstar_int _ (hB₀' j l)))
        (sum_mem fun l _ ↦ mul_mem (hB₀' i l) (hstar_int _ (hA₀' j l)))
    have hHm : ∀ i j, H i j ∈ 𝒪[E] := fun i j ↦
      neg_mem (mul_mem δ.2 (hS₀m i j))
    have hAm : ∀ i j, A i j ∈ 𝒪[E] := fun i j ↦ by
      dsimp [A, Matrix.sub_apply, Matrix.mul_apply]
      exact sub_mem (hA₀' i j) (sum_mem fun l _ ↦ mul_mem (hHm i l) (hVE l j))
    have hBm : ∀ i j, B i j ∈ 𝒪[E] := fun i j ↦ by
      dsimp [B, Matrix.sub_apply, Matrix.mul_apply]
      exact sub_mem (hB₀' i j) (sum_mem fun l _ ↦ mul_mem (hHm i l) (hWE l j))
    have hk₀m : ∀ i j, k₀ i j ∈ 𝒪[E] := fun i j ↦ by
      rcases i with i | i <;> rcases j with j | j <;>
        [exact hAm i j; exact hBm i j; exact hVE i j; exact hWE i j]
    have hk₀_invm : ∀ i j, k₀Inv i j ∈ 𝒪[E] := fun i j ↦ by
      have hinv := unitaryGroupNN_inv_blocks k
      change (k⁻¹).1.val i j ∈ 𝒪[E]
      rw [hinv]
      rcases i with i | i <;> rcases j with j | j
      · exact hstar_int _ (hWE j i)
      · exact neg_mem (hstar_int _ (hBm j i))
      · exact neg_mem (hstar_int _ (hVE j i))
      · exact hstar_int _ (hAm j i)
    exact ⟨hk₀m, hk₀_invm⟩
  refine ⟨g * k⁻¹, ?_, k, hk_mem, by group⟩
  rw [PaperLib.UnitarySiegelEisenstein.mem_siegelParabolic_iff]
  have hkinv : (k⁻¹).1.val = Matrix.fromBlocks WEᴴ (-Bᴴ) (-VEᴴ) Aᴴ := by
    simpa [k, kGL, k₀] using unitaryGroupNN_inv_blocks k
  change (M * (k⁻¹).1.val).toBlocks₂₁ = 0
  rw [hM_blk, hkinv, fromBlocks_multiply, toBlocks_fromBlocks₂₁]
  change C * WEᴴ + D * (-VEᴴ) = 0
  dsimp [VE, WE]
  rw [← hdC, ← hdD, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_neg,
    ← sub_eq_add_neg]
  calc C * (Dᴴ * d.valᴴ) - D * (Cᴴ * d.valᴴ)
      = (C * Dᴴ - D * Cᴴ) * d.valᴴ := by
        simp only [Matrix.mul_assoc, Matrix.sub_mul]
    _ = 0 := by rw [hCD, sub_self, Matrix.zero_mul]

end InertFormsAndIwasawa

/-- Well-definedness of the inert Levi determinant valuation under Siegel Iwasawa decomposition. -/
theorem inert_siegel_iwasawa_levi_det_valuation {n : ℕ} {E : Type*} [Field E] [ValuativeRel E]
    [StarRing E] {p₁ p₂ : siegelParabolic n E} {k₁ k₂ : inertSiegelCompact n E}
    (heq : (p₁ : unitaryGroupNN n E) * k₁ = p₂ * k₂)
    {b₁ b₂ : HermitianMat n E} {a₁ a₂ : GL (Fin n) E}
    (hp₁ : (p₁ : unitaryGroupNN n E) = siegelUnipotent b₁ * siegelLeviHom n E a₁)
    (hp₂ : (p₂ : unitaryGroupNN n E) = siegelUnipotent b₂ * siegelLeviHom n E a₂) :
    valuation E a₁.val.det = valuation E a₂.val.det := by
  have hcomp : (p₂⁻¹ * p₁ : unitaryGroupNN n E) ∈ inertSiegelCompact n E := by
    have hmul : (p₂ : unitaryGroupNN n E)⁻¹ * p₁ = k₂ * k₁⁻¹ :=
      eq_mul_inv_of_mul_eq <| by rw [mul_assoc, heq, inv_mul_cancel_left]
    change (p₂ : unitaryGroupNN n E)⁻¹ * p₁ ∈ inertSiegelCompact n E
    rw [hmul]
    exact (inertSiegelCompact n E).mul_mem k₂.2 ((inertSiegelCompact n E).inv_mem k₁.2)
  have hq : (p₂⁻¹ * p₁ : unitaryGroupNN n E) =
      siegelUnipotent (hermCongruence (a₂⁻¹).val (b₁ - b₂)) *
        siegelLeviHom n E (a₂⁻¹ * a₁) := by
    have h1 : (p₂ : unitaryGroupNN n E)⁻¹ * p₁ =
        ((siegelLeviHom n E a₂)⁻¹ * siegelUnipotent (-b₂)) *
          (siegelUnipotent b₁ * siegelLeviHom n E a₁) := by
      rw [hp₁, hp₂, _root_.mul_inv_rev, ← siegelUnipotent_neg]
    change (p₂ : unitaryGroupNN n E)⁻¹ * p₁ = _
    rw [h1, ← map_inv, mul_assoc (siegelLeviHom n E a₂⁻¹),
      ← mul_assoc (siegelUnipotent (-b₂)), ← siegelUnipotent_add,
      show (-b₂ + b₁ : HermitianMat n E) = b₁ - b₂ by abel,
      ← mul_assoc (siegelLeviHom n E a₂⁻¹),
      show siegelLeviHom n E a₂⁻¹ * siegelUnipotent (b₁ - b₂) * siegelLeviHom n E a₁ =
        (siegelLeviHom n E a₂⁻¹ * siegelUnipotent (b₁ - b₂) * (siegelLeviHom n E a₂⁻¹)⁻¹) *
          (siegelLeviHom n E a₂⁻¹ * siegelLeviHom n E a₁) by
        rw [mul_assoc (_ * siegelUnipotent (b₁ - b₂)), inv_mul_cancel_left],
      siegelLeviHom_conj_siegelUnipotent, ← map_mul]
  have ha_mem : a₂⁻¹ * a₁ ∈ GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[E] := by
    rw [GeneralLinearGroup.mem_integralSubgroup_iff]
    rw [mem_inertSiegelCompact_iff, hq, GeneralLinearGroup.mem_integralSubgroup_iff] at hcomp
    have h11 : ((siegelUnipotent (hermCongruence (a₂⁻¹).val (b₁ - b₂)) *
        siegelLeviHom n E (a₂⁻¹ * a₁)).1.val.toBlocks₁₁) = (a₂⁻¹ * a₁).val := by
      change ((siegelUnipotent (hermCongruence (a₂⁻¹).val (b₁ - b₂))).1.val *
        (siegelLeviHom n E (a₂⁻¹ * a₁)).1.val).toBlocks₁₁ = _
      rw [siegelUnipotent_coe, siegelLeviHom_coe, fromBlocks_multiply]
      simp
    have h11_inv : (((siegelUnipotent (hermCongruence (a₂⁻¹).val (b₁ - b₂)) *
        siegelLeviHom n E (a₂⁻¹ * a₁)).1⁻¹).val.toBlocks₁₁) =
        ((a₂⁻¹ * a₁)⁻¹).val := by
      rw [← Subgroup.coe_inv, _root_.mul_inv_rev, ← map_inv, ← siegelUnipotent_neg,
        Subgroup.coe_mul, Units.val_mul, siegelLeviHom_coe, siegelUnipotent_coe,
        fromBlocks_multiply]
      simp
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have := hcomp.1 (Sum.inl i) (Sum.inl j)
      simpa only [← h11, toBlocks₁₁, Matrix.of_apply] using this
    · have := hcomp.2 (Sum.inl i) (Sum.inl j)
      simpa only [← h11_inv, toBlocks₁₁, Matrix.of_apply] using this
  have hdet_mem : ∀ (v : GL (Fin n) E),
      v ∈ GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[E] → v.val.det ∈ 𝒪[E] := by
    intro v hv
    rw [Matrix.det_apply]
    exact (𝒪[E]).sum_mem fun σ _ ↦
      (𝒪[E]).zsmul_mem ((𝒪[E]).prod_mem fun i _ ↦ hv.1 (σ i) i) _
  have hdm := (Valuation.mem_integer_iff _ _).mp (hdet_mem (a₂⁻¹ * a₁) ha_mem)
  have hdim := (Valuation.mem_integer_iff _ _).mp
    (hdet_mem (a₂⁻¹ * a₁)⁻¹ ((GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[E]).inv_mem ha_mem))
  have hmul : (a₂⁻¹ * a₁).val.det * ((a₂⁻¹ * a₁)⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have hprod : valuation E (a₂⁻¹ * a₁).val.det *
      valuation E ((a₂⁻¹ * a₁)⁻¹).val.det = 1 := by
    rw [← map_mul, hmul, map_one]
  have hval_one : valuation E (a₂⁻¹ * a₁).val.det = 1 := by
    have hpos : 0 < valuation E ((a₂⁻¹ * a₁)⁻¹).val.det :=
      pos_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hprod; exact zero_ne_one hprod
    by_contra hne
    have hlt := lt_of_le_of_ne hdm hne
    have : valuation E (a₂⁻¹ * a₁).val.det *
        valuation E ((a₂⁻¹ * a₁)⁻¹).val.det < 1 := by
      calc valuation E (a₂⁻¹ * a₁).val.det *
            valuation E ((a₂⁻¹ * a₁)⁻¹).val.det
          < 1 * valuation E ((a₂⁻¹ * a₁)⁻¹).val.det :=
            mul_lt_mul_of_pos_right hlt hpos
        _ = valuation E ((a₂⁻¹ * a₁)⁻¹).val.det := one_mul _
        _ ≤ 1 := hdim
    exact this.ne hprod
  have ha2_det : (a₂⁻¹).val.det = (a₂.val.det)⁻¹ := by
    have h1 : a₂.val.det * (a₂⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    exact eq_inv_of_mul_eq_one_right h1
  rw [Units.val_mul, Matrix.det_mul, ha2_det, map_mul, map_inv₀] at hval_one
  exact (eq_of_inv_mul_eq_one hval_one).symm

end InertSiegelIwasawa

end UnitaryDoubling
