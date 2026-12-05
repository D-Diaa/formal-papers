module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Riley Normal-Form $\mathrm{SL}_2$ Matrices, Centralizers, and Irreducibility

Riley normal-form matrices $G(m), H(m, u), A_{=}(m, t) \in \mathrm{SL}_2(F)$, commutator trace
identity, trefoil braid locus, semisimple and parabolic centralizer classifications, invariant
subspace characterization of reducibility, and four-way `List.TFAE` irreducibility criterion for
two-bridge Riley pairs.

## Main definitions

- `PaperLib.KnotTheory.Riley.rileyG`, `PaperLib.KnotTheory.Riley.rileyH`,
  `PaperLib.KnotTheory.Riley.rileyCentralizer`,
  `PaperLib.KnotTheory.Riley.IsReducibleSL2Family`,
  `PaperLib.KnotTheory.Riley.IsReducibleSL2Rep`.

## Main results

- `PaperLib.KnotTheory.Riley.trace_commutator_rileyG_rileyH_sub_two`,
  `PaperLib.KnotTheory.Riley.riley_braid_iff`,
  `PaperLib.KnotTheory.Riley.commute_rileyG_iff_of_ne`,
  `PaperLib.KnotTheory.Riley.commute_rileyG_iff_of_eq`,
  `PaperLib.KnotTheory.Riley.isReducibleSL2Rep_iff_exists_invariant_submodule`,
  `PaperLib.KnotTheory.Riley.isReducibleSL2Rep_freeGroup_lift_iff`,
  `PaperLib.KnotTheory.Riley.isReducibleSL2Family_rileyPair_iff`,
  `PaperLib.KnotTheory.Riley.commutator_trace_rileyG_rileyH_eq_two_iff`,
  `PaperLib.KnotTheory.Riley.riley_reducible_tfae`,
  `PaperLib.KnotTheory.Riley.isReducibleSL2Rep_rileyPair_iff_trace_eq_two`,
  `PaperLib.KnotTheory.Riley.isReducibleSL2Family_rileyPair_one_zero`,
  `PaperLib.KnotTheory.Riley.not_isReducibleSL2Family_rileyPair_one_one`.

## References

- R. Riley, *Nonabelian representations of 2-bridge knot groups*, Quart. J. Math. Oxford Ser. (2)
  35 (1984), 191–208, doi:10.1093/qmath/35.2.191.
- R. Riley, *Parabolic Representations of Knot Groups, I*, Proc. London Math. Soc. (3) 24 (1972),
  217–242, doi:10.1112/plms/s3-24.2.217.
- G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Studies in Mathematics 5, 2003,
  doi:10.1515/9783110198034.
-/

public section

open scoped commutatorElement MatrixGroups

namespace PaperLib.KnotTheory

/-! ### Riley Normal-Form $\mathrm{SL}_2$ Matrices, Centralizers, and Irreducibility -/

namespace Riley

section CommRing

variable {F : Type*} [CommRing F]

/-- Upper-triangular Riley meridian matrix $G(m) = \begin{psmallmatrix} m & 1 \\ 0 & m^{-1}
\end{psmallmatrix} \in \mathrm{SL}_2(F)$ for $m \in F^\times$. -/
def rileyG (m : Fˣ) : SL(2, F) :=
  ⟨Matrix.of ![![(m : F), 1], ![0, (↑m⁻¹ : F)]], by rw [Matrix.det_fin_two_of]; simp⟩

lemma rileyG_def (m : Fˣ) : rileyG m =
    ⟨Matrix.of ![![(m : F), 1], ![0, (↑m⁻¹ : F)]], by rw [Matrix.det_fin_two_of]; simp⟩ := by
  rw [rileyG]

@[simp, grind =] lemma coe_rileyG (m : Fˣ) :
    (rileyG m : Matrix (Fin 2) (Fin 2) F) = Matrix.of ![![(m : F), 1], ![0, (↑m⁻¹ : F)]] := by
  rw [rileyG]

/-- Lower-triangular Riley meridian matrix $H(m, u) = \begin{psmallmatrix} m & 0 \\ u & m^{-1}
\end{psmallmatrix} \in \mathrm{SL}_2(F)$ for $m \in F^\times$ and $u \in F$. -/
def rileyH (m : Fˣ) (u : F) : SL(2, F) :=
  ⟨Matrix.of ![![(m : F), 0], ![u, (↑m⁻¹ : F)]], by rw [Matrix.det_fin_two_of]; simp⟩

lemma rileyH_def (m : Fˣ) (u : F) : rileyH m u =
    ⟨Matrix.of ![![(m : F), 0], ![u, (↑m⁻¹ : F)]], by rw [Matrix.det_fin_two_of]; simp⟩ := by
  rw [rileyH]

@[simp, grind =] lemma coe_rileyH (m : Fˣ) (u : F) :
    (rileyH m u : Matrix (Fin 2) (Fin 2) F) = Matrix.of ![![(m : F), 0], ![u, (↑m⁻¹ : F)]] := by
  rw [rileyH]

/-- Upper-triangular Riley centralizer matrix $A_{=}(m, t) = \begin{psmallmatrix} m & t \\ 0 &
m^{-1} \end{psmallmatrix} \in \mathrm{SL}_2(F)$ for $m \in F^\times$ and $t \in F$. -/
def rileyCentralizer (m : Fˣ) (t : F) : SL(2, F) :=
  ⟨Matrix.of ![![(m : F), t], ![0, (↑m⁻¹ : F)]], by rw [Matrix.det_fin_two_of]; simp⟩

lemma rileyCentralizer_def (m : Fˣ) (t : F) : rileyCentralizer m t =
    ⟨Matrix.of ![![(m : F), t], ![0, (↑m⁻¹ : F)]], by rw [Matrix.det_fin_two_of]; simp⟩ := by
  rw [rileyCentralizer]

@[simp, grind =] lemma coe_rileyCentralizer (m : Fˣ) (t : F) :
    (rileyCentralizer m t : Matrix (Fin 2) (Fin 2) F) =
      Matrix.of ![![(m : F), t], ![0, (↑m⁻¹ : F)]] := by rw [rileyCentralizer]

@[simp, grind =] lemma rileyCentralizer_one_right (m : Fˣ) : rileyCentralizer m 1 = rileyG m := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] lemma rileyCentralizer_one_zero : rileyCentralizer (1 : Fˣ) 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] lemma rileyCentralizer_mul (m₁ m₂ : Fˣ) (t₁ t₂ : F) :
    rileyCentralizer m₁ t₁ * rileyCentralizer m₂ t₂ =
      rileyCentralizer (m₁ * m₂) ((m₁ : F) * t₂ + t₁ * (↑m₂⁻¹ : F)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Units.val_mul, mul_comm]

@[simp, grind =] lemma rileyCentralizer_inv (m : Fˣ) (t : F) :
    (rileyCentralizer m t)⁻¹ = rileyCentralizer m⁻¹ (-t) := by
  symm; refine eq_inv_of_mul_eq_one_left ?_
  rw [rileyCentralizer_mul, inv_mul_cancel]
  have ht : (↑m⁻¹ : F) * t + -t * (↑m⁻¹ : F) = 0 := by ring
  rw [ht, rileyCentralizer_one_zero]

/-- Over any commutative ring $F$, $\mathrm{tr}[G(m), H(m, u)] - 2 = u((m - m^{-1})^2 + u)$. -/
theorem trace_commutator_rileyG_rileyH_sub_two (m : Fˣ) (u : F) :
    ((⁅rileyG m, rileyH m u⁆ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).trace - 2 =
      u * (((m : F) - (↑m⁻¹ : F)) ^ 2 + u) := by
  have hm : (m : F) * (↑m⁻¹ : F) = 1 := Units.mul_inv m
  rw [commutatorElement_def]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two_of, coe_rileyG, coe_rileyH, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (2 * (m : F) * (↑m⁻¹ : F) + 2) * hm

/-- Over any commutative ring $F$, $G(m) H(m, u) G(m) = H(m, u) G(m) H(m, u)$ holds in
$\mathrm{SL}_2(F)$ if and only if $u + m^2 - 1 + m^{-2} = 0$. -/
theorem riley_braid_iff (m : Fˣ) (u : F) :
    rileyG m * rileyH m u * rileyG m = rileyH m u * rileyG m * rileyH m u ↔
      u + (m : F) ^ 2 - 1 + (↑m⁻¹ : F) ^ 2 = 0 := by
  have hm : (m : F) * (↑m⁻¹ : F) = 1 := Units.mul_inv m
  constructor
  · intro h
    have h01 := congr_arg (fun M : SL(2, F) ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 1) h
    simp only [Matrix.SpecialLinearGroup.coe_mul, coe_rileyG, coe_rileyH, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    linear_combination h01 + hm
  · intro hu; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.SpecialLinearGroup.coe_mul, coe_rileyG,
        coe_rileyH, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · ring
    · linear_combination hu - hm
    · linear_combination -u * hu + u * hm
    · ring

end CommRing

section Field

variable {F : Type*} [Field F]

/-- Semisimple centralizer classification: over a field $F$ with $m \neq m^{-1}$, $A \in
\mathrm{SL}_2(F)$ commutes with $G(m)$ iff $A = A_{=}(t, (t - t^{-1}) / (m - m^{-1}))$ for some
$t \in F^\times$. -/
theorem commute_rileyG_iff_of_ne {m : Fˣ} (hm : (m : F) ≠ (↑m⁻¹ : F)) (A : SL(2, F)) :
    Commute A (rileyG m) ↔
      ∃ t : Fˣ, A = rileyCentralizer t (((t : F) - (↑t⁻¹ : F)) / ((m : F) - (↑m⁻¹ : F))) := by
  have hsub : (m : F) - (↑m⁻¹ : F) ≠ 0 := sub_ne_zero.mpr hm
  constructor
  · intro hcomm
    have hmat : (A : Matrix (Fin 2) (Fin 2) F) * (rileyG m : Matrix (Fin 2) (Fin 2) F) =
        (rileyG m : Matrix (Fin 2) (Fin 2) F) * (A : Matrix (Fin 2) (Fin 2) F) := by
      simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val hcomm.eq
    have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 1 0) hmat
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 1) hmat
    simp only [coe_rileyG, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h01
    have ha10 : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination h10 :
        ((m : F) - (↑m⁻¹ : F)) * (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)).resolve_left hsub
    have hdet : (A : Matrix (Fin 2) (Fin 2) F) 0 0 * (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
      have hd := A.2; rw [Matrix.det_fin_two, ha10, mul_zero, sub_zero] at hd; exact hd
    let t : Fˣ := ⟨(A : Matrix (Fin 2) (Fin 2) F) 0 0, (A : Matrix (Fin 2) (Fin 2) F) 1 1, hdet,
      mul_comm ((A : Matrix (Fin 2) (Fin 2) F) 1 1) ((A : Matrix (Fin 2) (Fin 2) F) 0 0) ▸ hdet⟩
    have ha01 : (A : Matrix (Fin 2) (Fin 2) F) 0 1 =
        ((t : F) - (↑t⁻¹ : F)) / ((m : F) - (↑m⁻¹ : F)) :=
      (eq_div_iff hsub).mpr (by
        change (A : Matrix (Fin 2) (Fin 2) F) 0 1 * ((m : F) - (↑m⁻¹ : F)) =
          (A : Matrix (Fin 2) (Fin 2) F) 0 0 - (A : Matrix (Fin 2) (Fin 2) F) 1 1
        linear_combination -h01)
    refine ⟨t, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [t, ha01, ha10]
  · rintro ⟨t, rfl⟩
    rw [Commute, SemiconjBy, ← rileyCentralizer_one_right, rileyCentralizer_mul,
      rileyCentralizer_mul, mul_comm t m]
    congr 1; field_simp [hsub]; ring

/-- Parabolic centralizer classification: over a field $F$ with $m = m^{-1}$, $A \in
\mathrm{SL}_2(F)$ commutes with $G(m)$ iff $A = A_{=}(\varepsilon, t)$ for some $\varepsilon \in
F^\times$ with $\varepsilon = \varepsilon^{-1}$ and $t \in F$. -/
theorem commute_rileyG_iff_of_eq {m : Fˣ} (hm : (m : F) = (↑m⁻¹ : F)) (A : SL(2, F)) :
    Commute A (rileyG m) ↔
      ∃ (ε : Fˣ) (t : F), (ε : F) = (↑ε⁻¹ : F) ∧ A = rileyCentralizer ε t := by
  constructor
  · intro hcomm
    have hmat : (A : Matrix (Fin 2) (Fin 2) F) * (rileyG m : Matrix (Fin 2) (Fin 2) F) =
        (rileyG m : Matrix (Fin 2) (Fin 2) F) * (A : Matrix (Fin 2) (Fin 2) F) := by
      simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val hcomm.eq
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 0) hmat
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 1) hmat
    simp only [coe_rileyG, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
    have ha10 : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by linear_combination -h00
    have ha11 : (A : Matrix (Fin 2) (Fin 2) F) 0 0 = (A : Matrix (Fin 2) (Fin 2) F) 1 1 := by
      linear_combination h01 + (A : Matrix (Fin 2) (Fin 2) F) 0 1 * hm
    have hdet : (A : Matrix (Fin 2) (Fin 2) F) 0 0 * (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
      have hd := A.2; rw [Matrix.det_fin_two, ha10, mul_zero, sub_zero] at hd; exact hd
    let ε : Fˣ := ⟨(A : Matrix (Fin 2) (Fin 2) F) 0 0, (A : Matrix (Fin 2) (Fin 2) F) 1 1, hdet,
      mul_comm ((A : Matrix (Fin 2) (Fin 2) F) 1 1) ((A : Matrix (Fin 2) (Fin 2) F) 0 0) ▸ hdet⟩
    refine ⟨ε, (A : Matrix (Fin 2) (Fin 2) F) 0 1, ha11, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [ε, ha10]
  · rintro ⟨ε, t, hε, rfl⟩
    rw [Commute, SemiconjBy, ← rileyCentralizer_one_right, rileyCentralizer_mul,
      rileyCentralizer_mul, mul_comm ε m]
    congr 1; rw [← hm, ← hε]; ring

/-- Over a field $F$, an indexed family $\{M_i\}_{i \in \iota} \subseteq \mathrm{SL}_2(F)$ is
**reducible** if every $M_i$ shares a common nonzero eigenvector in $F^2$. -/
def IsReducibleSL2Family {ι : Type*} (M : ι → SL(2, F)) : Prop :=
  ∃ v : Fin 2 → F, v ≠ 0 ∧ ∀ i : ι, ∃ c : F, (M i : Matrix (Fin 2) (Fin 2) F).mulVec v = c • v

lemma isReducibleSL2Family_def {ι : Type*} (M : ι → SL(2, F)) : IsReducibleSL2Family M =
    (∃ v : Fin 2 → F, v ≠ 0 ∧
      ∀ i : ι, ∃ c : F, (M i : Matrix (Fin 2) (Fin 2) F).mulVec v = c • v) := by
  rw [IsReducibleSL2Family]

@[grind =] lemma isReducibleSL2Family_iff {ι : Type*} {M : ι → SL(2, F)} :
    IsReducibleSL2Family M ↔
      ∃ v : Fin 2 → F, v ≠ 0 ∧
        ∀ i : ι, ∃ c : F, (M i : Matrix (Fin 2) (Fin 2) F).mulVec v = c • v := by
  rw [IsReducibleSL2Family]

/-- Over a field $F$, a group representation $\rho : \Gamma \to \mathrm{SL}_2(F)$ is **reducible**
if all $\rho(\gamma)$ share a common nonzero eigenvector in $F^2$. -/
def IsReducibleSL2Rep {Γ : Type*} [Group Γ] (ρ : Γ →* SL(2, F)) : Prop := IsReducibleSL2Family ρ

lemma isReducibleSL2Rep_def {Γ : Type*} [Group Γ] (ρ : Γ →* SL(2, F)) :
    IsReducibleSL2Rep ρ = IsReducibleSL2Family ρ := by rw [IsReducibleSL2Rep]

@[grind =] lemma isReducibleSL2Rep_iff {Γ : Type*} [Group Γ] {ρ : Γ →* SL(2, F)} :
    IsReducibleSL2Rep ρ ↔
      ∃ v : Fin 2 → F, v ≠ 0 ∧
        ∀ γ : Γ, ∃ c : F, (ρ γ : Matrix (Fin 2) (Fin 2) F).mulVec v = c • v := by
  rw [IsReducibleSL2Rep, IsReducibleSL2Family]

/-- Over a field $F$, a representation $\rho : \Gamma \to \mathrm{SL}_2(F)$ is reducible if and
only if $F^2$ admits a proper nonzero $\rho$-invariant subspace. -/
theorem isReducibleSL2Rep_iff_exists_invariant_submodule {Γ : Type*} [Group Γ]
    (ρ : Γ →* SL(2, F)) :
    IsReducibleSL2Rep ρ ↔
      ∃ W : Submodule F (Fin 2 → F), W ≠ ⊥ ∧ W ≠ ⊤ ∧
        ∀ (γ : Γ) (w : Fin 2 → F), w ∈ W → (ρ γ : Matrix (Fin 2) (Fin 2) F).mulVec w ∈ W := by
  constructor
  · rintro ⟨v, hv, heig⟩
    refine ⟨F ∙ v, fun hbot ↦ hv ?_, ?_, fun γ w hw ↦ ?_⟩
    · have hmem : v ∈ (⊥ : Submodule F (Fin 2 → F)) := hbot ▸ Submodule.mem_span_singleton_self v
      rwa [Submodule.mem_bot] at hmem
    · intro htop
      by_cases hv0 : v 0 = 0
      · have hmem : (![(1 : F), 0] : Fin 2 → F) ∈ F ∙ v := htop ▸ Submodule.mem_top
        rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
        simpa [hv0] using congr_fun hc 0
      · have hmem : (![(0 : F), 1] : Fin 2 → F) ∈ F ∙ v := htop ▸ Submodule.mem_top
        rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
        have h0 := congr_fun hc 0; have h1 := congr_fun hc 1
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        rw [(mul_eq_zero.mp h0).resolve_right hv0, zero_mul] at h1; exact zero_ne_one h1
    · rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
      rcases heig γ with ⟨c, hc⟩; rw [Matrix.mulVec_smul, hc, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨a * c, rfl⟩
  · rintro ⟨W, hbot, htop, hinv⟩
    obtain ⟨v, hvW, hv0⟩ : ∃ v ∈ W, v ≠ 0 := by
      by_contra h; push Not at h
      exact hbot (le_antisymm (fun x hx ↦ (Submodule.mem_bot (R := F)).mpr (h x hx)) bot_le)
    have hspan : W = F ∙ v := by
      refine le_antisymm (fun w hw ↦ ?_) fun _ hmem ↦ ?_
      · by_cases hdet : w 0 * v 1 - w 1 * v 0 = 0
        · by_cases hv_zero : v 0 = 0
          · have hv_one : v 1 ≠ 0 := fun h1 ↦ hv0 (funext fun i ↦ by fin_cases i <;> assumption)
            have hw_zero : w 0 = 0 := by
              rw [hv_zero, mul_zero, sub_zero] at hdet
              exact (mul_eq_zero.mp hdet).resolve_right hv_one
            refine Submodule.mem_span_singleton.mpr ⟨w 1 / v 1, funext fun i ↦ ?_⟩
            fin_cases i <;> simp [hv_zero, hw_zero, div_mul_cancel₀ _ hv_one]
          · refine Submodule.mem_span_singleton.mpr ⟨w 0 / v 0, funext fun i ↦ ?_⟩
            fin_cases i
            · simp [div_mul_cancel₀ _ hv_zero]
            · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
              exact (div_eq_iff hv_zero).mpr (by linear_combination hdet)
        · exfalso; apply htop; rw [eq_top_iff]; intro u _
          let d := w 0 * v 1 - w 1 * v 0
          let a := (u 0 * v 1 - u 1 * v 0) / d; let b := (w 0 * u 1 - w 1 * u 0) / d
          have hu : a • w + b • v = u := by
            ext i; fin_cases i <;>
              simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
            · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; ring
            · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; ring
          exact hu ▸ W.add_mem (W.smul_mem a hw) (W.smul_mem b hvW)
      · rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩; exact W.smul_mem c hvW
    refine ⟨v, hv0, fun γ ↦ ?_⟩
    rcases Submodule.mem_span_singleton.mp (hspan ▸ hinv γ v hvW) with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩

private def eigenlineStabilizer (v : Fin 2 → F) : Subgroup SL(2, F) where
  carrier := {A | ∃ c : F, (A : Matrix (Fin 2) (Fin 2) F).mulVec v = c • v}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro A B ⟨cA, hA⟩ ⟨cB, hB⟩
    exact ⟨cB * cA, by rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hB,
      Matrix.mulVec_smul, hA, smul_smul]⟩
  inv_mem' := by
    rintro A ⟨c, hA⟩
    by_cases hv : v = 0
    · exact ⟨0, by simp [hv]⟩
    · have h1 : (((A⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) *
          (A : Matrix (Fin 2) (Fin 2) F)).mulVec v = v := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, hA, Matrix.mulVec_smul] at h1
      have hc : c ≠ 0 := fun hc0 ↦ hv (by rw [hc0, zero_smul] at h1; exact h1.symm)
      exact ⟨c⁻¹, by simpa [inv_smul_smul₀ hc] using congr_arg (fun w ↦ c⁻¹ • w) h1⟩

/-- Over a field $F$, a free-group representation `FreeGroup.lift M` into $\mathrm{SL}_2(F)$ is
reducible if and only if its generating family $M$ is reducible. -/
theorem isReducibleSL2Rep_freeGroup_lift_iff {α : Type*} (M : α → SL(2, F)) :
    IsReducibleSL2Rep (FreeGroup.lift M) ↔ IsReducibleSL2Family M := by
  refine ⟨fun ⟨v, hv, heig⟩ ↦ ⟨v, hv, fun i ↦ by simpa using heig (FreeGroup.of i)⟩, ?_⟩
  rintro ⟨v, hv, heig⟩; refine ⟨v, hv, fun w ↦ ?_⟩
  have hle : Subgroup.closure (Set.range (FreeGroup.of : α → FreeGroup α)) ≤
      (eigenlineStabilizer v).comap (FreeGroup.lift M) := by
    rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; simpa [eigenlineStabilizer] using heig i
  rw [FreeGroup.closure_range_of] at hle; exact hle (Subgroup.mem_top w)

/-- Over a field $F$, the Riley meridian pair $(G(m), H(m, u))$ is reducible if and only if
$u = 0$ or $(m - m^{-1})^2 + u = 0$. -/
theorem isReducibleSL2Family_rileyPair_iff (m : Fˣ) (u : F) :
    IsReducibleSL2Family ![rileyG m, rileyH m u] ↔
      u = 0 ∨ ((m : F) - (↑m⁻¹ : F)) ^ 2 + u = 0 := by
  constructor
  · rintro ⟨v, hv, heig⟩
    rcases heig 0 with ⟨cG, hcG⟩; rcases heig 1 with ⟨cH, hcH⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, coe_rileyG, coe_rileyH] at hcG hcH
    have hg0 := congr_fun hcG 0; have hg1 := congr_fun hcG 1
    have hh0 := congr_fun hcH 0; have hh1 := congr_fun hcH 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      zero_mul, zero_add, add_zero, one_mul] at hg0 hg1 hh0 hh1
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      exact Or.inl ((mul_eq_zero.mp (by rw [hv1] at hh1; linear_combination hh1 :
        u * v 0 = 0)).resolve_right hv0)
    · have hcG_eq : cG = (↑m⁻¹ : F) := mul_right_cancel₀ hv1 (by linear_combination -hg1)
      have hv1_eq : v 1 = -((m : F) - (↑m⁻¹ : F)) * v 0 := by
        rw [hcG_eq] at hg0; linear_combination hg0
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv1 (by rw [hv1_eq, h0, mul_zero])
      have hcH_eq : cH = (m : F) := mul_right_cancel₀ hv0 (by linear_combination -hh0)
      exact Or.inr (mul_right_cancel₀ hv0 (by rw [hcH_eq, hv1_eq] at hh1; linear_combination hh1))
  · rintro (rfl | hu)
    · refine ⟨![1, 0], fun h ↦ one_ne_zero (congr_fun h 0), fun i ↦ ?_⟩
      fin_cases i <;> refine ⟨(m : F), funext fun j ↦ ?_⟩ <;>
        fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1, -((m : F) - (↑m⁻¹ : F))], fun h ↦ one_ne_zero (congr_fun h 0), fun i ↦ ?_⟩
      fin_cases i
      · refine ⟨(↑m⁻¹ : F), funext fun j ↦ ?_⟩
        fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            coe_rileyG, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Pi.smul_apply, smul_eq_mul] <;> ring
      · refine ⟨(m : F), funext fun j ↦ ?_⟩
        fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            coe_rileyH, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Pi.smul_apply, smul_eq_mul]
        · ring
        · linear_combination hu

/-- Over a field $F$, $\mathrm{tr}[G(m), H(m, u)] = 2$ iff $u = 0$ or $(m - m^{-1})^2 + u = 0$. -/
theorem commutator_trace_rileyG_rileyH_eq_two_iff (m : Fˣ) (u : F) :
    ((⁅rileyG m, rileyH m u⁆ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).trace = 2 ↔
      u = 0 ∨ ((m : F) - (↑m⁻¹ : F)) ^ 2 + u = 0 := by
  rw [← sub_eq_zero, trace_commutator_rileyG_rileyH_sub_two, mul_eq_zero]

/-- Four-way equivalence (`List.TFAE`) for Riley $\mathrm{SL}_2(F)$ reducibility:
1. the $F_2$-representation generated by $(G(m), H(m, u))$ is reducible;
2. the pair $(G(m), H(m, u))$ is reducible over $F$;
3. $u = 0$ or $(m - m^{-1})^2 + u = 0$;
4. $\mathrm{tr}(G(m) H(m, u) G(m)^{-1} H(m, u)^{-1}) = 2$. -/
theorem riley_reducible_tfae (m : Fˣ) (u : F) :
    [IsReducibleSL2Rep (FreeGroup.lift ![rileyG m, rileyH m u]),
     IsReducibleSL2Family ![rileyG m, rileyH m u],
     u = 0 ∨ ((m : F) - (↑m⁻¹ : F)) ^ 2 + u = 0,
     ((⁅rileyG m, rileyH m u⁆ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).trace = 2].TFAE := by
  tfae_have 1 ↔ 2 := isReducibleSL2Rep_freeGroup_lift_iff ![rileyG m, rileyH m u]
  tfae_have 2 ↔ 3 := isReducibleSL2Family_rileyPair_iff m u
  tfae_have 3 ↔ 4 := (commutator_trace_rileyG_rileyH_eq_two_iff m u).symm
  tfae_finish

/-- Over a field $F$, the $F_2$-representation generated by $(G(m), H(m, u))$ is reducible if and
only if $\mathrm{tr}[G(m), H(m, u)] = 2$. -/
theorem isReducibleSL2Rep_rileyPair_iff_trace_eq_two (m : Fˣ) (u : F) :
    IsReducibleSL2Rep (FreeGroup.lift ![rileyG m, rileyH m u]) ↔
      ((⁅rileyG m, rileyH m u⁆ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).trace = 2 :=
  (isReducibleSL2Rep_freeGroup_lift_iff ![rileyG m, rileyH m u]).trans
    ((isReducibleSL2Family_rileyPair_iff m u).trans
      (commutator_trace_rileyG_rileyH_eq_two_iff m u).symm)

/-- Over any field $F$, the parabolic Riley pair $(G(1), H(1, 0))$ is reducible. -/
theorem isReducibleSL2Family_rileyPair_one_zero :
    IsReducibleSL2Family ![rileyG (1 : Fˣ), rileyH (1 : Fˣ) 0] :=
  (isReducibleSL2Family_rileyPair_iff (1 : Fˣ) 0).mpr (Or.inl rfl)

/-- Over any field $F$, the parabolic Riley pair $(G(1), H(1, 1))$ is irreducible. -/
theorem not_isReducibleSL2Family_rileyPair_one_one :
    ¬ IsReducibleSL2Family ![rileyG (1 : Fˣ), rileyH (1 : Fˣ) 1] := by
  rw [isReducibleSL2Family_rileyPair_iff]; simp [one_ne_zero]

end Field

end Riley

end PaperLib.KnotTheory
