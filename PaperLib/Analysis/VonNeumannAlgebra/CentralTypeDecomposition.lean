module

public import PaperLib.Analysis.VonNeumannAlgebra.TypeInMatrix
public import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection

import PaperLib.Analysis.OperatorAlgebraClassification.AbelianCorner
import PaperLib.Analysis.OperatorAlgebraClassification.NormalTrace
import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition.CantorBernstein
import Mathlib.Order.Zorn

/-!
# Central Type Decomposition and General Finite Additivity

Proves (under standard Lean axioms) the Kadison--Ringrose central type decomposition and general
finite projection additivity for arbitrary concrete von Neumann algebras `M : VonNeumannAlgebra H`:

* General Murray--von Neumann cancellation for finite projections
  (`PaperLib.VonNeumannAlgebra.murrayVonNeumannEquiv_sub_of_isFiniteProjection_general`).
* Orthogonal additivity of finite projections in arbitrary von Neumann algebras
  (`PaperLib.VonNeumannAlgebra.isFiniteProjection_add_general`).
* Uniqueness of the Type $\mathrm{I}_n$ index (`PaperLib.VonNeumannAlgebra.isTypeIn_unique`).
* Central type decomposition $1 = \bigvee_{n \ge 1} z_{\mathrm{I}, n} + z_{\mathrm{II}_1} +
  z_\infty$ into pairwise orthogonal Type $\mathrm{I}_n$, Type $\mathrm{II}_1$, and properly
  infinite central direct summands
  (`PaperLib.VonNeumannAlgebra.exists_central_type_decomposition`).

## References

* R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vol. II,
  Academic Press / AMS, 1986/1997, Theorems 6.5.2, 6.6.5, and 6.3.8.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 2002, Chapter V.
-/

open scoped ComplexOrder InnerProductSpace
open TauCeti StarProjection

namespace PaperLib.VonNeumannAlgebra

open _root_.VonNeumannAlgebra

public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Section 1: General Finite Cancellation and Orthogonal Additivity -/

section FiniteAdditivity

variable {M : VonNeumannAlgebra H}

private lemma projLe_add_left {p q : M} (hp : IsStarProjection p) (hpq : p * q = 0) :
    ProjLe p (p + q) :=
  projLe_iff.mpr <| by rw [mul_add, hp.isIdempotentElem.eq, hpq, add_zero]

private lemma projLe_add_right {p q : M} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : p * q = 0) : ProjLe q (p + q) :=
  projLe_iff.mpr <| by
    rw [mul_add, mul_eq_zero_symm_of_isStarProjection hp hq hpq, hq.isIdempotentElem.eq, zero_add]

private lemma projLe_sub_self {p q : M} (hq : IsStarProjection q) (hpq : ProjLe p q) :
    ProjLe (q - p) q :=
  projLe_iff.mpr <| by rw [sub_mul, hq.isIdempotentElem.eq, hpq.mul_eq]

private lemma projLe_add_of_projLe {p q r : M} (hp : ProjLe p r) (hq : ProjLe q r) :
    ProjLe (p + q) r :=
  projLe_iff.mpr <| by rw [add_mul, hp.mul_eq, hq.mul_eq]

private lemma mul_eq_zero_of_projLe {p q r s : M} (hq : IsStarProjection q)
    (hs : IsStarProjection s) (hpr : ProjLe p r) (hqs : ProjLe q s) (hrs : r * s = 0) :
    p * q = 0 := by
  rw [← hpr.mul_eq, ← hqs.mul_eq_right hq hs, mul_assoc p r, ← mul_assoc r, hrs]
  simp

private lemma isCentral_one_sub {z : M} (hz : IsCentralStarProjection z) :
    IsCentralStarProjection (1 - z) := by
  have hz1 : ProjLe z (1 : M) := projLe_iff.mpr (mul_one z)
  refine ⟨hz1.isStarProjection_sub hz.1 (.one M), fun x ↦ ?_⟩
  rw [mul_sub, sub_mul, mul_one, one_mul, hz.2 x]

private lemma isCentral_mul {z w : M} (hz : IsCentralStarProjection z)
    (hw : IsCentralStarProjection w) : IsCentralStarProjection (z * w) :=
  ⟨hz.isStarProjection_mul hw.1, fun x ↦ by
    rw [← mul_assoc, hz.2 x, mul_assoc, hw.2 x, ← mul_assoc]⟩

private lemma isCentral_sub {z w : M} (hz : IsCentralStarProjection z)
    (hw : IsCentralStarProjection w) (hwz : ProjLe w z) :
    IsCentralStarProjection (z - w) :=
  ⟨hwz.isStarProjection_sub hw.1 hz.1, fun x ↦ by
    rw [mul_sub, sub_mul, hz.2 x, hw.2 x]⟩

private lemma projLe_mul_central {z p : M} (_hz : IsCentralStarProjection z)
    (hp : IsStarProjection p) : ProjLe (z * p) p :=
  projLe_iff.mpr <| by rw [mul_assoc, hp.isIdempotentElem.eq]

private lemma projLe_mul_central_left {z p : M} (hz : IsCentralStarProjection z) :
    ProjLe (z * p) z :=
  projLe_iff.mpr <| by rw [mul_assoc, hz.2 p, ← mul_assoc, hz.1.isIdempotentElem.eq]

private lemma projLe_mul_central_of_projLe {z p q : M} (hz : IsCentralStarProjection z)
    (hpq : ProjLe p q) : ProjLe (z * p) (z * q) :=
  projLe_iff.mpr <| by
    rw [← mul_assoc (z * p) z q, mul_assoc z p z, hz.2 p, ← mul_assoc z z p,
      hz.1.isIdempotentElem.eq, mul_assoc, hpq.mul_eq]

private lemma mul_central_mul_central {z : M} (hz : IsCentralStarProjection z) (a b : M) :
    (z * a) * (z * b) = z * (a * b) := by
  calc (z * a) * (z * b)
      = z * (a * z) * b := by simp only [mul_assoc]
    _ = z * (z * a) * b := by rw [hz.2 a]
    _ = (z * z) * (a * b) := by simp only [mul_assoc]
    _ = z * (a * b) := by rw [hz.1.isIdempotentElem.eq]

private lemma isFinite_of_equiv {p q : M} (hp : IsFiniteProjection p) (hq : IsStarProjection q)
    (h : MurrayVonNeumannEquiv p q) : IsFiniteProjection q := by
  refine ⟨hq, fun r hr hrq hqr ↦ ?_⟩
  let v := h.normalizedWitness
  have hv_i : star v * v = p := h.star_normalizedWitness_mul_self hp.1 hq
  have hv_f : v * star v = q := h.normalizedWitness_mul_star_self hp.1 hq
  have hv_r : v * p = v := h.normalizedWitness_mul_right hp.1
  let r₀ := star v * r * star (star v)
  have hr_sv : ProjLe r (star (star v) * star v) := by rwa [star_star, hv_f]
  have hr₀ := isStarProjection_conj_of_projLe hr hr_sv
  have hr₀_le : ProjLe r₀ p := by
    dsimp only [r₀]
    rw [star_star]
    simpa [hv_i] using projLe_conj_mul_star_self (w := star v) (r := r) (by rwa [star_star, hv_f])
  have hr₀_eq : r₀ = p :=
    hp.eq_of_projLe_of_equiv hr₀ hr₀_le
      ((h.trans hp.1 hq hr hqr).trans hp.1 hr hr₀ (murrayVonNeumannEquiv_conj_of_projLe hr hr_sv))
  rw [← hrq.mul_eq, ← hrq.mul_eq_right hr hq,
    show q * r * q = v * r₀ * star v by simp [r₀, ← hv_f, mul_assoc], hr₀_eq, hv_r, hv_f]

private lemma isFinite_of_projLe {p q : M} (hq : IsFiniteProjection q) (hp : IsStarProjection p)
    (hpq : ProjLe p q) : IsFiniteProjection p := by
  refine ⟨hp, fun r hr hrp hpr ↦ ?_⟩
  have hsub := hpq.isStarProjection_sub hp hq.1
  have hor := mul_eq_zero_of_projLe hr hp (projLe_refl hsub) hrp (hpq.sub_mul hp hq.1)
  have heq := (murrayVonNeumannEquiv_refl hsub).add hsub hp hsub hr (hpq.sub_mul hp hq.1) hor hpr
  rw [sub_add_cancel] at heq
  exact add_left_cancel ((hq.eq_of_projLe_of_equiv (hsub.add hr hor)
    (projLe_add_of_projLe (projLe_sub_self hq.1 hpq) (hrp.trans hpq)) heq).trans
    (sub_add_cancel q p).symm)

private lemma equiv_sub_of_subequiv {p p₁ a a₁ : M} (hp₁ : IsFiniteProjection p₁)
    (hp : IsStarProjection p) (ha : IsStarProjection a) (ha₁ : IsStarProjection a₁)
    (hap : ProjLe a p) (ha₁p₁ : ProjLe a₁ p₁) (hpp₁ : MurrayVonNeumannEquiv p p₁)
    (haa₁ : MurrayVonNeumannEquiv a a₁) (hsub : MurrayVonNeumannSubequiv (p - a) (p₁ - a₁)) :
    MurrayVonNeumannEquiv (p - a) (p₁ - a₁) := by
  rcases hsub with ⟨b₁, hb₁, hb₁_le, hpa_b₁⟩
  have ha₁_orth := mul_eq_zero_of_projLe hb₁ (ha₁p₁.isStarProjection_sub ha₁ hp₁.1)
    (projLe_refl ha₁) hb₁_le (ha₁p₁.mul_sub ha₁)
  have hab_eq := hp₁.eq_of_projLe_of_equiv (ha₁.add hb₁ ha₁_orth)
    (projLe_add_of_projLe ha₁p₁ (hb₁_le.trans (projLe_sub_self hp₁.1 ha₁p₁)))
    (hpp₁.symm.trans hp₁.1 hp (ha₁.add hb₁ ha₁_orth) (by
      simpa [add_sub_cancel] using haa₁.add ha (hap.isStarProjection_sub ha hp) ha₁ hb₁
        (hap.mul_sub ha) ha₁_orth hpa_b₁))
  exact (add_left_cancel (hab_eq.trans (add_sub_cancel a₁ p₁).symm)) ▸ hpa_b₁

/-- General Murray--von Neumann cancellation for finite projections in an arbitrary concrete
von Neumann algebra. -/
theorem murrayVonNeumannEquiv_sub_of_isFiniteProjection_general
    {M : VonNeumannAlgebra H} {p p₁ a a₁ : M}
    (hp : StarProjection.IsFiniteProjection p) (hp₁ : IsStarProjection p₁)
    (ha : IsStarProjection a) (ha₁ : IsStarProjection a₁)
    (hap : StarProjection.ProjLe a p) (ha₁p₁ : StarProjection.ProjLe a₁ p₁)
    (hpp₁ : StarProjection.MurrayVonNeumannEquiv p p₁)
    (haa₁ : StarProjection.MurrayVonNeumannEquiv a a₁) :
    StarProjection.MurrayVonNeumannEquiv (p - a) (p₁ - a₁) := by
  have hpa := hap.isStarProjection_sub ha hp.1
  have hp₁a₁ := ha₁p₁.isStarProjection_sub ha₁ hp₁
  obtain ⟨z, hz, hle1, hle2⟩ := generalized_projection_comparison M hpa hp₁a₁
  have h1z := isCentral_one_sub hz
  have hp₁_fin := isFinite_of_equiv hp hp₁ hpp₁
  have heq1 : MurrayVonNeumannEquiv (z * (p - a)) (z * (p₁ - a₁)) := by
    rw [mul_sub, mul_sub] at hle1 ⊢
    exact equiv_sub_of_subequiv
      (isFinite_of_projLe hp₁_fin (hz.isStarProjection_mul hp₁) (projLe_mul_central hz hp₁))
      (hz.isStarProjection_mul hp.1) (hz.isStarProjection_mul ha) (hz.isStarProjection_mul ha₁)
      (projLe_mul_central_of_projLe hz hap) (projLe_mul_central_of_projLe hz ha₁p₁)
      (hz.murrayVonNeumannEquiv_mul hpp₁) (hz.murrayVonNeumannEquiv_mul haa₁) hle1
  have heq2 : MurrayVonNeumannEquiv ((1 - z) * (p - a)) ((1 - z) * (p₁ - a₁)) := by
    rw [mul_sub, mul_sub] at hle2 ⊢
    exact (equiv_sub_of_subequiv
      (isFinite_of_projLe hp (h1z.isStarProjection_mul hp.1) (projLe_mul_central h1z hp.1))
      (h1z.isStarProjection_mul hp₁) (h1z.isStarProjection_mul ha₁) (h1z.isStarProjection_mul ha)
      (projLe_mul_central_of_projLe h1z ha₁p₁) (projLe_mul_central_of_projLe h1z hap)
      (h1z.murrayVonNeumannEquiv_mul hpp₁.symm) (h1z.murrayVonNeumannEquiv_mul haa₁.symm)
      hle2).symm
  have hz1z : z * (1 - z) = 0 := by
    rw [mul_sub, mul_one, hz.1.isIdempotentElem.eq, sub_self]
  have horth_l : (z * (p - a)) * ((1 - z) * (p - a)) = 0 := by
    calc (z * (p - a)) * ((1 - z) * (p - a))
        = z * ((p - a) * (1 - z) * (p - a)) := by simp only [mul_assoc]
      _ = z * ((1 - z) * (p - a) * (p - a)) := by rw [h1z.2 (p - a)]
      _ = (z * (1 - z)) * ((p - a) * (p - a)) := by simp only [mul_assoc]
      _ = 0 := by rw [hz1z, zero_mul]
  have horth_r : (z * (p₁ - a₁)) * ((1 - z) * (p₁ - a₁)) = 0 := by
    calc (z * (p₁ - a₁)) * ((1 - z) * (p₁ - a₁))
        = z * ((p₁ - a₁) * (1 - z) * (p₁ - a₁)) := by simp only [mul_assoc]
      _ = z * ((1 - z) * (p₁ - a₁) * (p₁ - a₁)) := by rw [h1z.2 (p₁ - a₁)]
      _ = (z * (1 - z)) * ((p₁ - a₁) * (p₁ - a₁)) := by simp only [mul_assoc]
      _ = 0 := by rw [hz1z, zero_mul]
  have hadd := heq1.add (hz.isStarProjection_mul hpa) (h1z.isStarProjection_mul hpa)
    (hz.isStarProjection_mul hp₁a₁) (h1z.isStarProjection_mul hp₁a₁) horth_l horth_r heq2
  simpa [← add_mul] using hadd

omit [CompleteSpace H] in
private lemma starProj_congr {U V : Submodule ℂ H} [hU : U.HasOrthogonalProjection]
    [hV : V.HasOrthogonalProjection] (h : U = V) : U.starProjection = V.starProjection := by
  subst h
  exact congrArg (@Submodule.starProjection ℂ H _ _ _ U) (Subsingleton.elim hU hV)

private lemma projLattice_props {p q e : M} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (he : IsStarProjection e) (hpe : ProjLe p e) (hqe : ProjLe q e) :
    ProjLe (projMeet p q) p ∧ ProjLe (projMeet p q) q ∧
    ProjLe p (projJoin p q) ∧ ProjLe q (projJoin p q) ∧ ProjLe (projJoin p q) e ∧
    projJoin q p = projJoin p q ∧ projMeet q p = projMeet p q := by
  let U := (p : H →L[ℂ] H).range.topologicalClosure
  let V := (q : H →L[ℂ] H).range.topologicalClosure
  let _ := hasOrthogonalProjection_inf U V
  let _ := hasOrthogonalProjection_inf V U
  have hrng {x : M} (hx : IsStarProjection x) :
      (x : H →L[ℂ] H).range.topologicalClosure.starProjection = (x : H →L[ℂ] H) := by
    obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.mp (isStarProjection_coe hx)
    rw [starProj_congr (ContinuousLinearMap.IsIdempotentElem.isClosed_range
      (isStarProjection_coe hx).isIdempotentElem).submodule_topologicalClosure_eq, ← h]
  have hle_m {A : Submodule ℂ H} [A.HasOrthogonalProjection] {y : M}
      (hy : A.starProjection = (y : H →L[ℂ] H)) (hs : U ⊓ V ≤ A) : ProjLe (projMeet p q) y := by
    rw [projLe_iff]
    apply Subtype.ext
    have h := Submodule.projLe_starProjection_iff.mpr hs
    rwa [projLe_iff, hy] at h
  let F : Bool → M := fun b ↦ if b then p else q
  have hF (b : Bool) : IsStarProjection (F b) := Bool.rec hq hp b
  have hj_sup : projJoin p q = projSupFamily F := Subtype.ext <| by
    rw [projJoin_def, projSupFamily_def]
    exact starProj_congr (congrArg _
      (by rw [iSup_bool_eq]; rfl : U ⊔ V = ⨆ b, (F b : H →L[ℂ] H).range.topologicalClosure))
  exact ⟨hle_m (hrng hp) inf_le_left, hle_m (hrng hq) inf_le_right,
    hj_sup.symm ▸ projLe_projSupFamily F hF true,
    hj_sup.symm ▸ projLe_projSupFamily F hF false,
    hj_sup.symm ▸ projSupFamily_projLe hF he (Bool.rec hqe hpe),
    Subtype.ext <| starProj_congr (congrArg Submodule.topologicalClosure (sup_comm V U)),
    Subtype.ext <| starProj_congr (inf_comm V U)⟩

/-- Orthogonal sums of two Murray--von Neumann finite projections are finite in any concrete
von Neumann algebra (Kadison--Ringrose, Theorem 6.3.8). -/
theorem isFiniteProjection_add_general
    {M : VonNeumannAlgebra H} {p q : M}
    (hp : StarProjection.IsFiniteProjection p) (hq : StarProjection.IsFiniteProjection q)
    (hpq : p * q = 0) :
    StarProjection.IsFiniteProjection (p + q) := by
  set e := p + q
  have he := hp.1.add hq.1 hpq
  have hpe := projLe_add_left hp.1 hpq
  refine ⟨he, fun r hr hre her ↦ ?_⟩
  let v := her.normalizedWitness
  have hv_i : star v * v = e := her.star_normalizedWitness_mul_self he hr
  have hv_f : v * star v = r := her.normalizedWitness_mul_star_self he hr
  have hv_r : v * e = v := her.normalizedWitness_mul_right he
  have hp_sv : ProjLe p (star v * v) := hv_i ▸ hpe
  have hq_sv : ProjLe q (star v * v) := hv_i ▸ projLe_add_right hp.1 hq.1 hpq
  let p₁ := v * p * star v
  let q₁ := v * q * star v
  have hp₁ := isStarProjection_conj_of_projLe hp.1 hp_sv
  have hq₁ := isStarProjection_conj_of_projLe hq.1 hq_sv
  have hp₁q₁ : p₁ * q₁ = 0 := by
    rw [conj_mul_conj_of_projLe hp_sv, hpq, mul_zero, zero_mul]
  have hp₁_add_q₁ : p₁ + q₁ = r := by
    simp only [p₁, q₁, ← add_mul, ← mul_add]
    rw [hv_r, hv_f]
  have hp₁e : ProjLe p₁ e := (hp₁_add_q₁ ▸ projLe_add_left hp₁ hp₁q₁).trans hre
  have hq₁e : ProjLe q₁ e := (hp₁_add_q₁ ▸ projLe_add_right hp₁ hq₁ hp₁q₁).trans hre
  set w := projJoin p₁ p
  set m := projMeet p₁ p
  have hw := isStarProjection_projJoin p₁ p
  have hm := isStarProjection_projMeet p₁ p
  obtain ⟨hmp₁, hmp, hp₁w, hpw, hwe, hj_c, hm_c⟩ := projLattice_props hp₁ hp.1 he hp₁e hpe
  have hsub_m := murrayVonNeumannEquiv_sub_of_isFiniteProjection_general hp hp₁ hm hm hmp hmp₁
    (murrayVonNeumannEquiv_conj_of_projLe hp.1 hp_sv) (murrayVonNeumannEquiv_refl hm)
  have hwp₁_pm : MurrayVonNeumannEquiv (w - p₁) (p - m) := by
    have hpar := murrayVonNeumannEquiv_projJoin_sub_projMeet hp.1 hp₁
    rwa [hj_c, hm_c] at hpar
  have hwp₁ := hp₁w.isStarProjection_sub hp₁ hw
  have hwp := hpw.isStarProjection_sub hp.1 hw
  have hw_eq :=
    (hwp₁_pm.trans hwp₁ (hmp.isStarProjection_sub hm hp.1) (hmp₁.isStarProjection_sub hm hp₁)
      hsub_m).trans hwp₁ (hmp₁.isStarProjection_sub hm hp₁) hwp
      (murrayVonNeumannEquiv_projJoin_sub_projMeet hp₁ hp.1).symm
  have hew := hwe.isStarProjection_sub hw he
  have hep₁ := hp₁e.isStarProjection_sub hp₁ he
  have hep₁_q : MurrayVonNeumannEquiv (e - p₁) q := by
    have hadd := (murrayVonNeumannEquiv_refl hew).add hew hwp₁ hew hwp
      (mul_eq_zero_of_projLe hwp₁ hw (projLe_refl hew) (projLe_sub_self hw hp₁w)
        (hwe.sub_mul hw he))
      (mul_eq_zero_of_projLe hwp hw (projLe_refl hew) (projLe_sub_self hw hpw)
        (hwe.sub_mul hw he))
      hw_eq
    rwa [sub_add_sub_cancel, sub_add_sub_cancel, add_sub_cancel_left p q] at hadd
  have hq₁_le : ProjLe q₁ (e - p₁) := by
    rw [projLe_iff, mul_sub, hq₁e.mul_eq,
      mul_eq_zero_symm_of_isStarProjection hp₁ hq₁ hp₁q₁, sub_zero]
  have hq₁_eq : q₁ = e - p₁ :=
    (isFinite_of_equiv hq hep₁ hep₁_q.symm).eq_of_projLe_of_equiv hq₁ hq₁_le
      (hep₁_q.trans hep₁ hq.1 hq₁ (murrayVonNeumannEquiv_conj_of_projLe hq.1 hq_sv))
  rw [← hp₁_add_q₁, hq₁_eq, add_sub_cancel]

end FiniteAdditivity

/-! ### Section 2: Uniqueness of Type $\mathrm{I}_n$ -/

section TypeInUnique

private lemma centralSupport_eq_one_of_equiv_sum_one {M : VonNeumannAlgebra H} {n : ℕ}
    (hn : 1 ≤ n) {e : Fin n → M} (he_proj : ∀ i, IsStarProjection (e i))
    (he_eq : ∀ i j, MurrayVonNeumannEquiv (e i) (e j)) (he_sum : ∑ i : Fin n, e i = 1) :
    centralSupport M (e ⟨0, hn⟩) = 1 := by
  let i₀ : Fin n := ⟨0, hn⟩
  calc centralSupport M (e i₀)
      = centralSupport M (e i₀) * 1 := (mul_one _).symm
    _ = centralSupport M (e i₀) * ∑ i : Fin n, e i := by rw [he_sum]
    _ = ∑ i : Fin n, centralSupport M (e i₀) * e i := Finset.mul_sum _ _ _
    _ = ∑ i : Fin n, centralSupport M (e i) * e i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [centralSupport_eq_of_murrayVonNeumannEquiv M (he_proj i₀) (he_proj i) (he_eq i₀ i)]
    _ = ∑ i : Fin n, e i := Finset.sum_congr rfl fun i _ ↦ mul_centralSupport_eq_self M (e i)
    _ = 1 := he_sum

/-- The Type $\mathrm{I}_n$ index $n$ of a concrete von Neumann algebra is uniquely determined. -/
theorem isTypeIn_unique
    {M : VonNeumannAlgebra H} {m n : ℕ} (hm : IsTypeIn M m) (hn : IsTypeIn M n) :
    m = n := by
  obtain ⟨hm1, hnt, e, he_ab, _, he_eq, he_sum⟩ := isTypeIn_iff.mp hm
  obtain ⟨hn1, _, f, hf_ab, _, hf_eq, hf_sum⟩ := isTypeIn_iff.mp hn
  obtain ⟨τ, hτ⟩ := hm.exists_isCenterValuedTrace
  let i₀ : Fin m := ⟨0, hm1⟩
  let j₀ : Fin n := ⟨0, hn1⟩
  have hce : centralSupport M (e i₀) = 1 :=
    centralSupport_eq_one_of_equiv_sum_one hm1 (fun i ↦ (he_ab i).1) he_eq he_sum
  have hcf : centralSupport M (f j₀) = 1 :=
    centralSupport_eq_one_of_equiv_sum_one hn1 (fun j ↦ (hf_ab j).1) hf_eq hf_sum
  have hef : MurrayVonNeumannEquiv (f j₀) (e i₀) := by
    have h := murrayVonNeumannEquiv_of_abelian_centralSupport M (he_ab i₀) (hf_ab j₀)
      (by rw [hce, hcf]; exact projLe_refl (.one M))
    rwa [hcf, one_mul] at h
  have hτ_eq : τ (f j₀) = τ (e i₀) := hτ.map_eq_of_murrayVonNeumannEquiv hef
  have hτ_m : (m : ℂ) • τ (e i₀) = 1 := by
    calc (m : ℂ) • τ (e i₀)
        = ∑ _i : Fin m, τ (e i₀) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
      _ = ∑ i : Fin m, τ (e i) := Finset.sum_congr rfl fun i _ ↦
          hτ.map_eq_of_murrayVonNeumannEquiv (he_eq i₀ i)
      _ = τ (∑ i : Fin m, e i) := (map_sum τ e Finset.univ).symm
      _ = τ 1 := by rw [he_sum]
      _ = 1 := hτ.map_one
  have hτ_n : (n : ℂ) • τ (e i₀) = 1 := by
    calc (n : ℂ) • τ (e i₀)
        = ∑ _j : Fin n, τ (f j₀) := by
            rw [hτ_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul ℂ]
      _ = ∑ j : Fin n, τ (f j) := Finset.sum_congr rfl fun j _ ↦
          hτ.map_eq_of_murrayVonNeumannEquiv (hf_eq j₀ j)
      _ = τ (∑ j : Fin n, f j) := (map_sum τ f Finset.univ).symm
      _ = τ 1 := by rw [hf_sum]
      _ = 1 := hτ.map_one
  have hmn_one : ((m : ℂ) - (n : ℂ)) • (1 : M.center) = 0 := by
    rw [sub_smul]
    have h1 : (m : ℂ) • (1 : M.center) = (n : ℂ) • (1 : M.center) := by
      calc (m : ℂ) • (1 : M.center)
          = (m : ℂ) • ((n : ℂ) • τ (e i₀)) := by rw [hτ_n]
        _ = (n : ℂ) • ((m : ℂ) • τ (e i₀)) := smul_comm _ _ _
        _ = (n : ℂ) • (1 : M.center) := by rw [hτ_m]
    rw [h1, sub_self]
  have h1ne : (1 : M.center) ≠ 0 := by
    intro h0
    have hM0 : (1 : M) = 0 := Subtype.ext (congrArg (fun x : M.center ↦ (x : H →L[ℂ] H)) h0)
    have : Nontrivial M := hnt
    exact one_ne_zero hM0
  have hcast : (m : ℂ) = (n : ℂ) := sub_eq_zero.mp ((smul_eq_zero.mp hmn_one).resolve_right h1ne)
  exact Nat.cast_injective hcast

end TypeInUnique

/-! ### Section 3: Central Projection Suprema and Corner Lifting -/

section CentralCorners

variable {M : VonNeumannAlgebra H}

private lemma isCentral_projSupFamily {ι : Type*} (c : ι → M)
    (hc : ∀ i, IsCentralStarProjection (c i)) :
    IsCentralStarProjection (projSupFamily c) := by
  have hC := isStarProjection_projSupFamily c
  refine ⟨hC, fun x ↦ ?_⟩
  let U : Submodule ℂ H :=
    (⨆ i, ((c i : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure
  have hU_closed : IsClosed (U : Set H) := Submodule.isClosed_topologicalClosure _
  have hC_eq : ((projSupFamily c : M) : H →L[ℂ] H) = U.starProjection := projSupFamily_def c
  have hinv : ∀ y : M, ∀ ξ ∈ U, y.1 ξ ∈ U := by
    intro y
    have hle : U ≤ U.comap y.1.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
        (hU_closed.preimage y.1.continuous)
      refine Submodule.topologicalClosure_minimal _ ?_ (hU_closed.preimage y.1.continuous)
      rintro _ ⟨w, rfl⟩
      change y.1 ((c i).1 w) ∈ U
      have hcomm : y.1 ((c i).1 w) = (c i).1 (y.1 w) :=
        DFunLike.congr_fun (congrArg Subtype.val ((hc i).2 y)) w
      rw [hcomm]
      exact Submodule.le_topologicalClosure _
        (le_iSup (fun j ↦ ((c j : M) : H →L[ℂ] H).range.topologicalClosure) i
          (Submodule.le_topologicalClosure _ ⟨y.1 w, rfl⟩))
    intro ξ hξ
    exact hle hξ
  have hCxC : ∀ y : M, projSupFamily c * y * projSupFamily c = y * projSupFamily c := by
    intro y
    apply Subtype.ext
    ext ξ
    change ((projSupFamily c : M) : H →L[ℂ] H)
      (y.1 (((projSupFamily c : M) : H →L[ℂ] H) ξ)) =
      y.1 (((projSupFamily c : M) : H →L[ℂ] H) ξ)
    rw [hC_eq]
    exact Submodule.starProjection_eq_self_iff.mpr
      (hinv y _ (Submodule.starProjection_apply_mem U ξ))
  have hleft : projSupFamily c * x = projSupFamily c * x * projSupFamily c := by
    have hst := congrArg star (hCxC (star x))
    simpa [star_mul, mul_assoc, hC.isSelfAdjoint.star_eq] using hst.symm
  exact (hCxC x).symm.trans hleft.symm

private lemma eq_of_mul_orth_central {ι : Type*} {c : ι → M}
    (hc : ∀ i, IsCentralStarProjection (c i))
    (horth : ∀ i j, i ≠ j → c i * c j = 0)
    {A B : M} (hA : projSupFamily c * A = A) (hB : projSupFamily c * B = B)
    (h : ∀ i, c i * A = c i * B) : A = B := by
  apply Subtype.ext
  ext ξ
  have h1 := projSupFamily_hasSum_of_pairwise_mul_eq_zero c (fun i ↦ (hc i).1) horth (A.1 ξ)
  have h2 := projSupFamily_hasSum_of_pairwise_mul_eq_zero c (fun i ↦ (hc i).1) horth (B.1 ξ)
  have hfun : (fun i ↦ (c i).1 (A.1 ξ)) = (fun i ↦ (c i).1 (B.1 ξ)) := funext fun i ↦ by
    change (c i * A).1 ξ = (c i * B).1 ξ
    rw [h i]
  rw [hfun] at h1
  have hu := h1.unique h2
  change (projSupFamily c * A).1 ξ = (projSupFamily c * B).1 ξ at hu
  rwa [hA, hB] at hu

private noncomputable def centralCornerComp {z : M} (hz : IsCentralStarProjection z) (x : M) :
    cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1) :=
  ⟨compressOp z.1 x.1, compressOp_mem_cornerVonNeumannAlgebra z.2 (isStarProjection_coe hz.1) x.2⟩

private lemma cornerEmbed_one_eq {z : M} (hz : IsCentralStarProjection z) :
    cornerEmbed M z.2 (isStarProjection_coe hz.1) 1 = z :=
  Subtype.ext (liftCornerOp_one (isStarProjection_coe hz.1))

private lemma cornerEmbed_centralCornerComp {z : M} (hz : IsCentralStarProjection z) (x : M) :
    cornerEmbed M z.2 (isStarProjection_coe hz.1) (centralCornerComp hz x) = z * x := by
  apply Subtype.ext
  change liftCornerOp z.1 (compressOp z.1 x.1) = (z * x).1
  rw [liftCornerOp_compressOp (isStarProjection_coe hz.1) x.1]
  have hcomm : x.1 * z.1 = z.1 * x.1 := congrArg Subtype.val (hz.2 x)
  have hid : z.1 * z.1 = z.1 := congrArg Subtype.val hz.1.isIdempotentElem.eq
  change z.1 * x.1 * z.1 = z.1 * x.1
  rw [mul_assoc, hcomm, ← mul_assoc, hid]

private lemma mul_cornerEmbed_eq {z : M} (hz : IsCentralStarProjection z)
    (y : cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)) :
    z * cornerEmbed M z.2 (isStarProjection_coe hz.1) y =
      cornerEmbed M z.2 (isStarProjection_coe hz.1) y :=
  Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe hz.1) y.1).1

private lemma cornerEmbed_mul_eq {z : M} (hz : IsCentralStarProjection z)
    (y : cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)) :
    cornerEmbed M z.2 (isStarProjection_coe hz.1) y * z =
      cornerEmbed M z.2 (isStarProjection_coe hz.1) y :=
  Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe hz.1) y.1).2

private lemma cornerEmbed_mul_apply {z : M} (hz : IsCentralStarProjection z)
    (a b : cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)) :
    cornerEmbed M z.2 (isStarProjection_coe hz.1) (a * b) =
      cornerEmbed M z.2 (isStarProjection_coe hz.1) a *
        cornerEmbed M z.2 (isStarProjection_coe hz.1) b :=
  Subtype.ext (liftCornerOp_mul z.1 a.1 b.1)

private lemma cornerEmbed_star_apply {z : M} (hz : IsCentralStarProjection z)
    (a : cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)) :
    cornerEmbed M z.2 (isStarProjection_coe hz.1) (star a) =
      star (cornerEmbed M z.2 (isStarProjection_coe hz.1) a) :=
  Subtype.ext (liftCornerOp_star z.1 a.1)

private lemma nontrivial_corner_iff {z : M} (hz : IsCentralStarProjection z) :
    Nontrivial (cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)) ↔ z ≠ 0 := by
  let emb := cornerEmbed M z.2 (isStarProjection_coe hz.1)
  have hinj := cornerEmbed_injective M z.2 (isStarProjection_coe hz.1)
  constructor
  · intro hnt hz0
    have h10 : emb 1 = emb 0 := by rw [cornerEmbed_one_eq hz, map_zero, hz0]
    have : Nontrivial (cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)) := hnt
    exact one_ne_zero (hinj h10)
  · intro hz0
    refine ⟨⟨1, 0, fun h10 ↦ hz0 ?_⟩⟩
    have := congrArg emb h10
    rwa [cornerEmbed_one_eq hz, map_zero] at this

private lemma isStarProjection_cornerEmbed_iff {z : M} (hz : IsCentralStarProjection z)
    {y : cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)} :
    IsStarProjection (cornerEmbed M z.2 (isStarProjection_coe hz.1) y) ↔ IsStarProjection y := by
  have hinj := cornerEmbed_injective M z.2 (isStarProjection_coe hz.1)
  constructor
  · intro ⟨hid, hsa⟩
    exact ⟨hinj (by rw [cornerEmbed_mul_apply hz]; exact hid),
      hinj (by rw [cornerEmbed_star_apply hz]; exact hsa)⟩
  · intro ⟨hid, hsa⟩
    exact ⟨by rw [IsIdempotentElem, ← cornerEmbed_mul_apply hz, hid.eq],
      by rw [IsSelfAdjoint, ← cornerEmbed_star_apply hz, hsa.star_eq]⟩

private lemma projLe_cornerEmbed_iff {z : M} (hz : IsCentralStarProjection z)
    {y₁ y₂ : cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)} :
    ProjLe (cornerEmbed M z.2 (isStarProjection_coe hz.1) y₁)
      (cornerEmbed M z.2 (isStarProjection_coe hz.1) y₂) ↔ ProjLe y₁ y₂ := by
  have hinj := cornerEmbed_injective M z.2 (isStarProjection_coe hz.1)
  rw [projLe_iff, projLe_iff, ← cornerEmbed_mul_apply hz]
  exact ⟨fun h ↦ hinj h, fun h ↦ congrArg _ h⟩

private lemma cornerEmbed_comp_mul {z : M} (hz : IsCentralStarProjection z) (x : M)
    (y : cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)) :
    cornerEmbed M z.2 (isStarProjection_coe hz.1) (centralCornerComp hz x * y) =
      x * cornerEmbed M z.2 (isStarProjection_coe hz.1) y := by
  rw [cornerEmbed_mul_apply hz, cornerEmbed_centralCornerComp hz x, ← hz.2 x, mul_assoc,
    mul_cornerEmbed_eq hz y]

private lemma cornerEmbed_mul_comp {z : M} (hz : IsCentralStarProjection z) (x : M)
    (y : cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)) :
    cornerEmbed M z.2 (isStarProjection_coe hz.1) (y * centralCornerComp hz x) =
      cornerEmbed M z.2 (isStarProjection_coe hz.1) y * x := by
  rw [cornerEmbed_mul_apply hz, cornerEmbed_centralCornerComp hz x, ← mul_assoc,
    cornerEmbed_mul_eq hz y]

private lemma isCentral_cornerEmbed_iff {z : M} (hz : IsCentralStarProjection z)
    {y : cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)} :
    IsCentralStarProjection (cornerEmbed M z.2 (isStarProjection_coe hz.1) y) ↔
      IsCentralStarProjection y := by
  have hinj := cornerEmbed_injective M z.2 (isStarProjection_coe hz.1)
  constructor
  · intro ⟨hy, hcomm⟩
    refine ⟨(isStarProjection_cornerEmbed_iff hz).mp hy, fun x ↦ hinj ?_⟩
    rw [cornerEmbed_mul_apply hz, cornerEmbed_mul_apply hz, hcomm]
  · intro ⟨hy, hcomm⟩
    refine ⟨(isStarProjection_cornerEmbed_iff hz).mpr hy, fun x ↦ ?_⟩
    rw [← cornerEmbed_comp_mul hz x y, hcomm (centralCornerComp hz x),
      cornerEmbed_mul_comp hz x y]

private lemma cornerEmbed_star_comp_mul_comp {z : M} (hz : IsCentralStarProjection z) (v : M) :
    cornerEmbed M z.2 (isStarProjection_coe hz.1)
      (star (centralCornerComp hz v) * centralCornerComp hz v) = z * (star v * v) := by
  rw [cornerEmbed_mul_apply hz, cornerEmbed_star_apply hz, cornerEmbed_centralCornerComp hz v,
    star_mul, hz.1.isSelfAdjoint.star_eq, hz.2 (star v), mul_central_mul_central hz]

private lemma cornerEmbed_comp_mul_star_comp {z : M} (hz : IsCentralStarProjection z) (v : M) :
    cornerEmbed M z.2 (isStarProjection_coe hz.1)
      (centralCornerComp hz v * star (centralCornerComp hz v)) = z * (v * star v) := by
  rw [cornerEmbed_mul_apply hz, cornerEmbed_star_apply hz, cornerEmbed_centralCornerComp hz v,
    star_mul, hz.1.isSelfAdjoint.star_eq, hz.2 (star v), mul_central_mul_central hz]

private lemma murrayVonNeumannEquiv_cornerEmbed_iff {z : M} (hz : IsCentralStarProjection z)
    {y₁ y₂ : cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)} :
    MurrayVonNeumannEquiv (cornerEmbed M z.2 (isStarProjection_coe hz.1) y₁)
      (cornerEmbed M z.2 (isStarProjection_coe hz.1) y₂) ↔ MurrayVonNeumannEquiv y₁ y₂ := by
  have hinj := cornerEmbed_injective M z.2 (isStarProjection_coe hz.1)
  constructor
  · rintro ⟨v, hv1, hv2⟩
    refine ⟨centralCornerComp hz v, hinj ?_, hinj ?_⟩
    · rw [cornerEmbed_star_comp_mul_comp hz v, hv1]
      exact mul_cornerEmbed_eq hz y₁
    · rw [cornerEmbed_comp_mul_star_comp hz v, hv2]
      exact mul_cornerEmbed_eq hz y₂
  · intro h
    exact h.map (cornerEmbed M z.2 (isStarProjection_coe hz.1))

private lemma cornerEmbed_sandwich_comp {z : M} (hz : IsCentralStarProjection z) (x : M)
    (y : cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)) :
    cornerEmbed M z.2 (isStarProjection_coe hz.1) (y * centralCornerComp hz x * y) =
      cornerEmbed M z.2 (isStarProjection_coe hz.1) y * x *
        cornerEmbed M z.2 (isStarProjection_coe hz.1) y := by
  rw [cornerEmbed_mul_apply hz, cornerEmbed_mul_comp hz x y]

private lemma cornerEmbed_sandwich_mul_sandwich {z : M} (hz : IsCentralStarProjection z) (x₁ x₂ : M)
    (y : cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)) :
    cornerEmbed M z.2 (isStarProjection_coe hz.1)
      ((y * centralCornerComp hz x₁ * y) * (y * centralCornerComp hz x₂ * y)) =
      (cornerEmbed M z.2 (isStarProjection_coe hz.1) y * x₁ *
          cornerEmbed M z.2 (isStarProjection_coe hz.1) y) *
        (cornerEmbed M z.2 (isStarProjection_coe hz.1) y * x₂ *
          cornerEmbed M z.2 (isStarProjection_coe hz.1) y) := by
  rw [cornerEmbed_mul_apply hz, cornerEmbed_sandwich_comp hz x₁ y,
    cornerEmbed_sandwich_comp hz x₂ y]

private lemma isAbelian_cornerEmbed_iff {z : M} (hz : IsCentralStarProjection z)
    {y : cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)} :
    IsAbelianProjection (cornerEmbed M z.2 (isStarProjection_coe hz.1) y) ↔
      IsAbelianProjection y := by
  have hinj := cornerEmbed_injective M z.2 (isStarProjection_coe hz.1)
  constructor
  · intro ⟨hy, hcomm⟩
    refine ⟨(isStarProjection_cornerEmbed_iff hz).mp hy, fun x₁ x₂ ↦ hinj ?_⟩
    simp only [cornerEmbed_mul_apply hz]
    exact hcomm (cornerEmbed M z.2 (isStarProjection_coe hz.1) x₁)
      (cornerEmbed M z.2 (isStarProjection_coe hz.1) x₂)
  · intro ⟨hy, hcomm⟩
    refine ⟨(isStarProjection_cornerEmbed_iff hz).mpr hy, fun x₁ x₂ ↦ ?_⟩
    exact (cornerEmbed_sandwich_mul_sandwich hz x₁ x₂ y).symm.trans
      ((congrArg (cornerEmbed M z.2 (isStarProjection_coe hz.1))
        (hcomm (centralCornerComp hz x₁) (centralCornerComp hz x₂))).trans
        (cornerEmbed_sandwich_mul_sandwich hz x₂ x₁ y))

private lemma isFinite_cornerEmbed_iff {z : M} (hz : IsCentralStarProjection z)
    {y : cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)} :
    IsFiniteProjection (cornerEmbed M z.2 (isStarProjection_coe hz.1) y) ↔
      IsFiniteProjection y := by
  have hinj := cornerEmbed_injective M z.2 (isStarProjection_coe hz.1)
  constructor
  · intro ⟨hy, hfin⟩
    refine ⟨(isStarProjection_cornerEmbed_iff hz).mp hy, fun q hq hqy heq ↦ hinj ?_⟩
    exact hfin (cornerEmbed M z.2 (isStarProjection_coe hz.1) q)
      ((isStarProjection_cornerEmbed_iff hz).mpr hq)
      ((projLe_cornerEmbed_iff hz).mpr hqy) ((murrayVonNeumannEquiv_cornerEmbed_iff hz).mpr heq)
  · intro ⟨hy, hfin⟩
    refine ⟨(isStarProjection_cornerEmbed_iff hz).mpr hy, fun q hq hqy heq ↦ ?_⟩
    have hqz : z * q = q := by
      have h1 : q * z = q := (hqy.trans (projLe_iff.mpr (cornerEmbed_mul_eq hz y))).mul_eq
      rwa [hz.2 q] at h1
    have hq_emb : cornerEmbed M z.2 (isStarProjection_coe hz.1) (centralCornerComp hz q) = q := by
      rw [cornerEmbed_centralCornerComp hz q, hqz]
    rw [← hq_emb] at hq hqy heq ⊢
    exact congrArg (cornerEmbed M z.2 (isStarProjection_coe hz.1))
      (hfin (centralCornerComp hz q)
        ((isStarProjection_cornerEmbed_iff hz).mp hq)
        ((projLe_cornerEmbed_iff hz).mp hqy)
        ((murrayVonNeumannEquiv_cornerEmbed_iff hz).mp heq))

private lemma isFinite_corner_iff {z : M} (hz : IsCentralStarProjection z) :
    (cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)).IsFinite ↔
      IsFiniteProjection z := by
  rw [isFinite_iff, ← isFinite_cornerEmbed_iff hz, cornerEmbed_one_eq hz]

private lemma isTypeIn_corner_iff {z : M} (hz : IsCentralStarProjection z) {n : ℕ} :
    IsTypeIn (cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)) n ↔
      1 ≤ n ∧ z ≠ 0 ∧ ∃ e : Fin n → M,
        (∀ i, IsAbelianProjection (e i)) ∧
        (∀ i j, i ≠ j → e i * e j = 0) ∧
        (∀ i j, MurrayVonNeumannEquiv (e i) (e j)) ∧
        (∑ i : Fin n, e i = z) := by
  have hinj := cornerEmbed_injective M z.2 (isStarProjection_coe hz.1)
  rw [isTypeIn_iff, nontrivial_corner_iff hz]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨f, hf_ab, hf_orth, hf_eq, hf_sum⟩
    refine ⟨fun i ↦ cornerEmbed M z.2 (isStarProjection_coe hz.1) (f i),
      fun i ↦ (isAbelian_cornerEmbed_iff hz).mpr (hf_ab i),
      fun i j hij ↦ by rw [← cornerEmbed_mul_apply hz, hf_orth i j hij, map_zero],
      fun i j ↦ (murrayVonNeumannEquiv_cornerEmbed_iff hz).mpr (hf_eq i j),
      by rw [← map_sum, hf_sum, cornerEmbed_one_eq hz]⟩
  · rintro ⟨e, he_ab, he_orth, he_eq, he_sum⟩
    have hze : ∀ i, z * e i = e i := fun i ↦ by
      rw [← hz.2 (e i), ← he_sum, Finset.mul_sum, Finset.sum_eq_single i]
      · exact (he_ab i).1.isIdempotentElem.eq
      · intro j _ hji; exact he_orth i j hji.symm
      · intro h; exact absurd (Finset.mem_univ i) h
    have hemb : ∀ i,
        cornerEmbed M z.2 (isStarProjection_coe hz.1) (centralCornerComp hz (e i)) = e i :=
      fun i ↦ by rw [cornerEmbed_centralCornerComp hz (e i), hze i]
    refine ⟨fun i ↦ centralCornerComp hz (e i),
      fun i ↦ (isAbelian_cornerEmbed_iff hz).mp (by rw [hemb i]; exact he_ab i),
      fun i j hij ↦ hinj (by
        rw [cornerEmbed_mul_apply hz, hemb i, hemb j, map_zero]; exact he_orth i j hij),
      fun i j ↦ (murrayVonNeumannEquiv_cornerEmbed_iff hz).mp
        (by rw [hemb i, hemb j]; exact he_eq i j),
      hinj (by
        rw [map_sum, cornerEmbed_one_eq hz]
        exact (Finset.sum_congr rfl fun i _ ↦ hemb i).trans he_sum)⟩

private lemma isTypeIn_corner_of_projLe {z w : M} (hz : IsCentralStarProjection z)
    (hw : IsCentralStarProjection w) (hwz : ProjLe w z) (hw0 : w ≠ 0) {n : ℕ}
    (ht : IsTypeIn (cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)) n) :
    IsTypeIn (cornerVonNeumannAlgebra M w.2 (isStarProjection_coe hw.1)) n := by
  obtain ⟨hn1, _, e, he_ab, he_orth, he_eq, he_sum⟩ := (isTypeIn_corner_iff hz).mp ht
  refine (isTypeIn_corner_iff hw).mpr ⟨hn1, hw0, fun i ↦ w * e i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact isAbelianProjection_of_projLe (he_ab i) (hw.isStarProjection_mul (he_ab i).1)
      (projLe_mul_central hw (he_ab i).1)
  · intro i j hij
    rw [mul_central_mul_central hw, he_orth i j hij, mul_zero]
  · intro i j
    exact hw.murrayVonNeumannEquiv_mul (he_eq i j)
  · rw [← Finset.mul_sum, he_sum, hwz.mul_eq]

private lemma isTypeIn_projSupFamily_central {ι : Type*} {n : ℕ} (hn : 1 ≤ n)
    {c : ι → M} (hc : ∀ i, IsCentralStarProjection (c i))
    (horth : ∀ i j, i ≠ j → c i * c j = 0)
    (htype : ∀ i, c i ≠ 0 →
      IsTypeIn (cornerVonNeumannAlgebra M (c i).2 (isStarProjection_coe (hc i).1)) n)
    (hne : projSupFamily c ≠ 0) :
    IsTypeIn (cornerVonNeumannAlgebra M (projSupFamily c).2
      (isStarProjection_coe (isStarProjection_projSupFamily c))) n := by
  classical
  have hC_cent := isCentral_projSupFamily c hc
  set C := projSupFamily c
  have hex : ∀ i : ι, ∃ e : Fin n → M,
      (∀ k, IsAbelianProjection (e k)) ∧
      (∀ k l, k ≠ l → e k * e l = 0) ∧
      (∀ k l, MurrayVonNeumannEquiv (e k) (e l)) ∧
      (∑ k : Fin n, e k = c i) := fun i ↦ by
    by_cases hi : c i = 0
    · exact ⟨fun _ ↦ 0, fun _ ↦ isAbelianProjection_zero, fun _ _ _ ↦ mul_zero 0,
        fun _ _ ↦ murrayVonNeumannEquiv_refl (.zero M), by simp [hi]⟩
    · exact ((isTypeIn_corner_iff (hc i)).mp (htype i hi)).2.2
  choose e he_ab he_orth he_eq he_sum using hex
  have he_le : ∀ i k, ProjLe (e i k) (c i) := fun i k ↦ by
    rw [projLe_iff, ← he_sum i, Finset.mul_sum, Finset.sum_eq_single k]
    · exact (he_ab i k).1.isIdempotentElem.eq
    · intro l _ hlk; exact he_orth i k l hlk.symm
    · intro h; exact absurd (Finset.mem_univ k) h
  have he_cross : ∀ i j k l, i ≠ j → e i k * e j l = 0 := fun i j k l hij ↦
    mul_eq_zero_of_projLe (he_ab j l).1 (hc j).1 (he_le i k) (he_le j l) (horth i j hij)
  let E : Fin n → M := fun k ↦ projSupFamily (fun i ↦ e i k)
  have hE_proj : ∀ k, IsStarProjection (E k) := fun k ↦ isStarProjection_projSupFamily _
  have hE_le_C : ∀ k, ProjLe (E k) C := fun k ↦
    projSupFamily_projLe (fun i ↦ (he_ab i k).1) hC_cent.1 fun i ↦
      (he_le i k).trans (projLe_projSupFamily c (fun j ↦ (hc j).1) i)
  have hcE : ∀ i k, c i * E k = e i k := fun i k ↦ by
    apply Subtype.ext
    ext ξ
    have hsum := projSupFamily_hasSum_of_pairwise_mul_eq_zero (fun j ↦ e j k)
      (fun j ↦ (he_ab j k).1) (fun j₁ j₂ hj ↦ he_cross j₁ j₂ k k hj) ξ
    have hsum1 := hsum.map (c i).1.toAddMonoidHom (c i).1.continuous
    have hsum2 : HasSum (fun j ↦ (c i).1 ((e j k).1 ξ)) ((e i k).1 ξ) := by
      have hsingle := hasSum_single (f := fun j ↦ (c i).1 ((e j k).1 ξ)) i fun j hji ↦ by
        change (c i * e j k).1 ξ = 0
        have h0 : c i * e j k = 0 :=
          mul_eq_zero_of_projLe (he_ab j k).1 (hc j).1 (projLe_refl (hc i).1)
            (he_le j k) (horth i j hji.symm)
        rw [h0]
        rfl
      have hself : (c i).1 ((e i k).1 ξ) = (e i k).1 ξ := by
        change (c i * e i k).1 ξ = (e i k).1 ξ
        rw [(he_le i k).mul_eq_right (he_ab i k).1 (hc i).1]
      rwa [hself] at hsingle
    exact hsum1.unique hsum2
  refine (isTypeIn_corner_iff hC_cent).mpr ⟨hn, hne, E, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨hE_proj k, fun x y ↦ ?_⟩
    have hCE : projSupFamily c * E k = E k := (hE_le_C k).mul_eq_right (hE_proj k) hC_cent.1
    refine eq_of_mul_orth_central hc horth
      (by simp only [← mul_assoc, hCE]) (by simp only [← mul_assoc, hCE]) fun i ↦ ?_
    have hci (a b : M) :
        c i * ((E k * a * E k) * (E k * b * E k)) =
          (e i k * a * e i k) * (e i k * b * e i k) := by
      have h1 (t : M) : c i * (E k * t * E k) = e i k * t * e i k := by
        rw [← hcE i k, mul_assoc (c i) (E k) t, mul_central_mul_central (hc i) (E k * t) (E k)]
      rw [← mul_central_mul_central (hc i), h1 a, h1 b]
    rw [hci x y, hci y x, (he_ab i k).2 x y]
  · intro k l hkl
    have h1 : ∀ j, E k * e j l = 0 := fun j ↦
      projSupFamily_mul_eq_zero (fun i ↦ (he_ab i k).1) (he_ab j l).1 fun i ↦ by
        by_cases hij : i = j
        · subst hij; exact he_orth i k l hkl
        · exact he_cross i j k l hij
    have h2 : E l * E k = 0 :=
      projSupFamily_mul_eq_zero (fun j ↦ (he_ab j l).1) (hE_proj k) fun j ↦
        mul_eq_zero_symm_of_isStarProjection (hE_proj k) (he_ab j l).1 (h1 j)
    exact mul_eq_zero_symm_of_isStarProjection (hE_proj l) (hE_proj k) h2
  · intro k l
    let v : ι → M := fun i ↦ (he_eq i k l).normalizedWitness
    have hv_pi : ∀ i, IsPartialIsometry (v i) := fun i ↦
      (he_eq i k l).isPartialIsometry_normalizedWitness (he_ab i k).1 (he_ab i l).1
    have hv_src : ∀ i, star (v i) * v i = e i k := fun i ↦
      (he_eq i k l).star_normalizedWitness_mul_self (he_ab i k).1 (he_ab i l).1
    have hv_rng : ∀ i, v i * star (v i) = e i l := fun i ↦
      (he_eq i k l).normalizedWitness_mul_star_self (he_ab i k).1 (he_ab i l).1
    obtain ⟨W, _, _, hW_src, hW_rng⟩ := exists_sotSum_indexed_partialIsometry v hv_pi
      fun i j hij ↦ by
        rw [hv_src i, hv_src j, hv_rng i, hv_rng j]
        exact ⟨he_cross i j k k hij, he_cross i j l l hij⟩
    refine ⟨W, ?_, ?_⟩
    · simpa only [hv_src] using hW_src
    · simpa only [hv_rng] using hW_rng
  · refine eq_of_mul_orth_central hc horth
      (by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ (hE_le_C k).mul_eq_right (hE_proj k) hC_cent.1)
      hC_cent.1.isIdempotentElem.eq fun i ↦ ?_
    rw [Finset.mul_sum]
    have hciC : c i * C = c i := (projLe_projSupFamily c (fun j ↦ (hc j).1) i).mul_eq
    rw [hciC]
    simp_rw [hcE i]
    exact he_sum i

end CentralCorners

/-! ### Section 4: Central Type Decomposition (Steps A, B, C) -/

section CentralDecomposition

variable {M : VonNeumannAlgebra H}

private lemma exists_central_finite_properlyInfinite_decomp (M : VonNeumannAlgebra H) :
    ∃ (zFin zInf : {z : M // IsCentralStarProjection z}),
      IsFiniteProjection zFin.1 ∧ zFin.1 + zInf.1 = 1 ∧
      (zInf.1 ≠ 0 →
        IsProperlyInfinite (cornerVonNeumannAlgebra M zInf.1.2
          (isStarProjection_coe zInf.2.1))) := by
  classical
  let P : Set (Set M) :=
    {Z | (∀ z ∈ Z, IsCentralStarProjection z ∧ IsFiniteProjection z ∧ z ≠ 0) ∧
      Z.Pairwise fun z w ↦ z * w = 0}
  obtain ⟨Z, hZmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun z ⟨T, hTc, hzT⟩ ↦ (hc hTc).1 z hzT,
      fun z ⟨T₁, hT₁, hz⟩ w ⟨T₂, hT₂, hw⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hz) hw hne) (fun h ↦ (hc hT₁).2 hz (h hw) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hZP : Z ∈ P := hZmax.prop
  let zFin : M := projSupFamily (fun z : Z ↦ (z : M))
  have hzFin_cent : IsCentralStarProjection zFin :=
    isCentral_projSupFamily (fun z : Z ↦ (z : M)) (fun z ↦ (hZP.1 z.1 z.2).1)
  have hzFin_fin : IsFiniteProjection zFin := by
    refine ⟨hzFin_cent.1, fun q hq hqz heq ↦ ?_⟩
    have hle : ProjLe zFin q := projSupFamily_projLe (fun z : Z ↦ (hZP.1 z.1 z.2).1.1) hq fun z ↦ by
      have hz_cent := (hZP.1 z.1 z.2).1
      have hz_fin := (hZP.1 z.1 z.2).2.1
      have hzz : z.1 * zFin = z.1 :=
        (projLe_projSupFamily (fun w : Z ↦ (w : M)) (fun w ↦ (hZP.1 w.1 w.2).1.1) z).mul_eq
      have hzq_eq : z.1 * q = z.1 :=
        hz_fin.eq_of_projLe_of_equiv (hz_cent.isStarProjection_mul hq)
          (projLe_mul_central_left hz_cent)
          (by simpa only [hzz] using hz_cent.murrayVonNeumannEquiv_mul heq)
      exact (projLe_iff_mul_eq_right hz_cent.1 hq).mpr (by rw [hz_cent.2 q, hzq_eq])
    exact hqz.antisymm hq hzFin_cent.1 hle
  let zInf : M := 1 - zFin
  have hzInf_cent : IsCentralStarProjection zInf := isCentral_one_sub hzFin_cent
  refine ⟨⟨zFin, hzFin_cent⟩, ⟨zInf, hzInf_cent⟩, hzFin_fin, add_sub_cancel zFin 1, fun hne ↦ ?_⟩
  rw [isProperlyInfinite_iff]
  refine ⟨(nontrivial_corner_iff hzInf_cent).mpr hne, fun w hw hw0 ↦ ?_⟩
  let emb := cornerEmbed M zInf.2 (isStarProjection_coe hzInf_cent.1)
  let w' : M := emb w
  have hw'_cent : IsCentralStarProjection w' := (isCentral_cornerEmbed_iff hzInf_cent).mpr hw
  have hw'_ne : w' ≠ 0 := fun h0 ↦ hw0 (cornerEmbed_injective M _ _ (by rw [map_zero]; exact h0))
  have hw'_le : ProjLe w' zInf := projLe_iff.mpr (cornerEmbed_mul_eq hzInf_cent w)
  have hzInf_fin : zInf * zFin = 0 := by
    rw [sub_mul, one_mul, hzFin_cent.1.isIdempotentElem.eq, sub_self]
  have hw'_orth_fin : w' * zFin = 0 :=
    mul_eq_zero_of_projLe hzFin_cent.1 hzFin_cent.1 hw'_le (projLe_refl hzFin_cent.1) hzInf_fin
  rw [isInfiniteProjection_iff]
  refine ⟨hw.1, fun hw_fin ↦ ?_⟩
  have hw'_fin : IsFiniteProjection w' := (isFinite_cornerEmbed_iff hzInf_cent).mpr hw_fin
  have hw'_not_mem : w' ∉ Z := fun hmem ↦ by
    have hle := projLe_projSupFamily (fun z : Z ↦ (z : M))
      (fun z ↦ (hZP.1 z.1 z.2).1.1) ⟨w', hmem⟩
    exact hw'_ne (hle.mul_eq.symm.trans hw'_orth_fin)
  have hins : insert w' Z ∈ P := by
    refine ⟨?_, ?_⟩
    · rintro z (rfl | hz)
      · exact ⟨hw'_cent, hw'_fin, hw'_ne⟩
      · exact hZP.1 z hz
    · refine hZP.2.insert fun z hz _ ↦ ?_
      have hz_le : ProjLe z zFin :=
        projLe_projSupFamily (fun u : Z ↦ (u : M)) (fun u ↦ (hZP.1 u.1 u.2).1.1) ⟨z, hz⟩
      have h1 : w' * z = 0 :=
        mul_eq_zero_of_projLe (hZP.1 z hz).1.1 hzFin_cent.1 (projLe_refl hw'_cent.1) hz_le
          hw'_orth_fin
      exact ⟨h1, mul_eq_zero_symm_of_isStarProjection hw'_cent.1 (hZP.1 z hz).1.1 h1⟩
  have heqZ : Z = insert w' Z := hZmax.eq_of_subset hins (Set.subset_insert w' Z)
  exact hw'_not_mem (heqZ ▸ Set.mem_insert w' Z)

private lemma exists_central_typeI_typeII1_decomp {zFin : M}
    (hzFin_cent : IsCentralStarProjection zFin) (hzFin_fin : IsFiniteProjection zFin) :
    ∃ (zItot zII1 : {z : M // IsCentralStarProjection z}),
      ProjLe zItot.1 zFin ∧ zItot.1 + zII1.1 = zFin ∧
      (∀ r : M, IsCentralStarProjection r → ProjLe r zItot.1 → r ≠ 0 →
        ∃ q : M, IsAbelianProjection q ∧ ProjLe q r ∧ q ≠ 0) ∧
      (zII1.1 ≠ 0 →
        IsTypeII1 (cornerVonNeumannAlgebra M zII1.1.2 (isStarProjection_coe zII1.2.1))) := by
  let Afin : Set M := {p : M | IsAbelianProjection p ∧ ProjLe p zFin}
  let zItot : M := projSupFamily (fun p : Afin ↦ centralSupport M p.1)
  have hzItot_cent : IsCentralStarProjection zItot :=
    isCentral_projSupFamily (fun p : Afin ↦ centralSupport M p.1)
      (fun p ↦ isCentralStarProjection_centralSupport M p.1)
  have hzItot_le : ProjLe zItot zFin :=
    projSupFamily_projLe (fun p : Afin ↦ (isCentralStarProjection_centralSupport M p.1).1)
      hzFin_cent.1 fun p ↦ projLe_central_of_mul_eq_self M hzFin_cent
        (p.2.2.mul_eq_right p.2.1.1 hzFin_cent.1)
  let zII1 : M := zFin - zItot
  have hzII1_cent : IsCentralStarProjection zII1 :=
    isCentral_sub hzFin_cent hzItot_cent hzItot_le
  have hzII1_le : ProjLe zII1 zFin := projLe_sub_self hzFin_cent.1 hzItot_le
  refine ⟨⟨zItot, hzItot_cent⟩, ⟨zII1, hzII1_cent⟩, hzItot_le, add_sub_cancel zItot zFin, ?_, ?_⟩
  · intro r hr hrz hr0
    have hex : ∃ p : Afin, r * centralSupport M p.1 ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : zItot * r = 0 := projSupFamily_mul_eq_zero
        (fun p : Afin ↦ (isCentralStarProjection_centralSupport M p.1).1) hr.1 fun p ↦ by
          rw [hr.2 (centralSupport M p.1)]
          exact hall p
      exact hr0 ((hrz.mul_eq_right hr.1 hzItot_cent.1).symm.trans h0)
    obtain ⟨p, hp⟩ := hex
    refine ⟨r * p.1,
      isAbelianProjection_of_projLe p.2.1 (hr.isStarProjection_mul p.2.1.1)
        (projLe_mul_central hr p.2.1.1),
      projLe_mul_central_left hr, fun h0 ↦ hp ?_⟩
    have hcs := centralSupport_mul_central M (e := p.1) hr
    rw [h0, (centralSupport_eq_zero_iff M 0).mpr rfl] at hcs
    exact hcs.symm
  · intro hzII1_ne
    rw [isTypeII1_iff]
    refine ⟨(nontrivial_corner_iff hzII1_cent).mpr hzII1_ne,
      (isFinite_corner_iff hzII1_cent).mpr (isFinite_of_projLe hzFin_fin hzII1_cent.1 hzII1_le),
      fun q hq ↦ ?_⟩
    let emb := cornerEmbed M zII1.2 (isStarProjection_coe hzII1_cent.1)
    let q' : M := emb q
    have hq'_ab : IsAbelianProjection q' := (isAbelian_cornerEmbed_iff hzII1_cent).mpr hq
    have hq'_le_II1 : ProjLe q' zII1 := projLe_iff.mpr (cornerEmbed_mul_eq hzII1_cent q)
    have hq'_mem : q' ∈ Afin := ⟨hq'_ab, hq'_le_II1.trans hzII1_le⟩
    have hq'_le_I : ProjLe q' zItot := (projLe_centralSupport M hq'_ab.1).trans
      (projLe_projSupFamily (fun p : Afin ↦ centralSupport M p.1)
        (fun p ↦ (isCentralStarProjection_centralSupport M p.1).1) ⟨q', hq'_mem⟩)
    have hq'_zero : q' = 0 := by
      calc q' = q' * zItot := hq'_le_I.mul_eq.symm
        _ = (q' * zII1) * zItot := by rw [hq'_le_II1.mul_eq]
        _ = q' * (zII1 * zItot) := mul_assoc _ _ _
        _ = q' * 0 := by rw [hzItot_le.sub_mul hzItot_cent.1 hzFin_cent.1]
        _ = 0 := mul_zero _
    exact cornerEmbed_injective M _ _ (by rw [map_zero]; exact hq'_zero)

private lemma exists_typeIn_sub_of_abelian_finite {rem q₀ : M}
    (hrem : IsCentralStarProjection rem) (hrem_fin : IsFiniteProjection rem)
    (hq₀ : IsAbelianProjection q₀) (hq₀_le : ProjLe q₀ rem) (hq₀_ne : q₀ ≠ 0) :
    ∃ (c : M) (hc : IsCentralStarProjection c) (k : ℕ),
      ProjLe c rem ∧ c ≠ 0 ∧
      IsTypeIn (cornerVonNeumannAlgebra M c.2 (isStarProjection_coe hc.1)) (k + 1) := by
  classical
  let c₀ : M := centralSupport M q₀
  have hc₀_cent : IsCentralStarProjection c₀ := isCentralStarProjection_centralSupport M q₀
  have hc₀_le_rem : ProjLe c₀ rem :=
    projLe_central_of_mul_eq_self M hrem (hq₀_le.mul_eq_right hq₀.1 hrem.1)
  have hc₀_fin : IsFiniteProjection c₀ := isFinite_of_projLe hrem_fin hc₀_cent.1 hc₀_le_rem
  have hq₀_le_c₀ : ProjLe q₀ c₀ := projLe_centralSupport M hq₀.1
  let P : Set (Set M) :=
    {S | q₀ ∈ S ∧ (∀ a ∈ S, IsStarProjection a ∧ ProjLe a c₀ ∧ MurrayVonNeumannEquiv q₀ a) ∧
      S.Pairwise fun a b ↦ a * b = 0}
  have hsing : {q₀} ∈ P :=
    ⟨Set.mem_singleton q₀, by
        rintro a rfl
        exact ⟨hq₀.1, hq₀_le_c₀, murrayVonNeumannEquiv_refl hq₀.1⟩,
      Set.pairwise_singleton _ _⟩
  obtain ⟨S, hSmax⟩ := zorn_subset P fun c hc hch ↦ by
    rcases c.eq_empty_or_nonempty with rfl | ⟨T₀, hT₀⟩
    · exact ⟨{q₀}, hsing, fun _ h ↦ False.elim h⟩
    · refine ⟨⋃₀ c, ⟨Set.mem_sUnion.mpr ⟨T₀, hT₀, (hc hT₀).1⟩,
        fun a ⟨T, hTc, haT⟩ ↦ (hc hTc).2.1 a haT,
        fun a ⟨T₁, hT₁, ha⟩ b ⟨T₂, hT₂, hb⟩ hne ↦ (hch.total hT₁ hT₂).elim
          (fun h ↦ (hc hT₂).2.2 (h ha) hb hne) (fun h ↦ (hc hT₁).2.2 ha (h hb) hne)⟩,
        fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hSP : S ∈ P := hSmax.prop
  have hSfin : S.Finite := by
    by_contra hSinf
    have : Infinite S := Set.infinite_coe_iff.mpr hSinf
    let g : ℕ ↪ S := Infinite.natEmbedding S
    let a : ℕ → M := fun n ↦ (g n).1
    have ha_proj : ∀ n, IsStarProjection (a n) := fun n ↦ (hSP.2.1 _ (g n).2).1
    have ha_orth : ∀ i j, i ≠ j → a i * a j = 0 := fun i j hij ↦
      hSP.2.2 (g i).2 (g j).2 (fun heq ↦ hij (g.injective (Subtype.ext heq)))
    have ha_eq : ∀ n, MurrayVonNeumannEquiv (a n) (a (n + 1)) := fun n ↦
      (hSP.2.1 _ (g n).2).2.2.symm.trans (ha_proj n) hq₀.1 (ha_proj (n + 1))
        (hSP.2.1 _ (g (n + 1)).2).2.2
    set P_sup := projSupFamily a
    set P_tail := projSupFamily (fun n ↦ a (n + 1))
    have hP_proj : IsStarProjection P_sup := isStarProjection_projSupFamily a
    have hPt_proj : IsStarProjection P_tail := isStarProjection_projSupFamily (fun n ↦ a (n + 1))
    obtain ⟨h0_orth, hP_split⟩ := projSupFamily_head_add_tail ha_proj ha_orth
    have hPt_le : ProjLe P_tail P_sup := by
      rw [show P_sup = a 0 + P_tail from hP_split]
      exact projLe_add_right (ha_proj 0) hPt_proj h0_orth
    have hP_le : ProjLe P_sup c₀ :=
      projSupFamily_projLe ha_proj hc₀_cent.1 fun n ↦ (hSP.2.1 _ (g n).2).2.1
    have hP_eq : MurrayVonNeumannEquiv P_sup P_tail :=
      murrayVonNeumannEquiv_projSupFamily ha_proj (fun n ↦ ha_proj (n + 1)) ha_orth
        (fun i j hij ↦ ha_orth (i + 1) (j + 1) (by omega)) ha_eq
    have hPt_eq : P_tail = P_sup :=
      (isFinite_of_projLe hc₀_fin hP_proj hP_le).eq_of_projLe_of_equiv hPt_proj hPt_le hP_eq
    have ha0_zero : a 0 = 0 := by
      have h1 : P_sup = a 0 + P_sup := hP_split.trans (congrArg (a 0 + ·) hPt_eq)
      have h2 := congrArg (· - P_sup) h1
      simpa only [sub_self, add_sub_cancel_right] using h2.symm
    exact hq₀_ne ((murrayVonNeumannEquiv_zero_right_iff hq₀.1).mp
      (ha0_zero ▸ (hSP.2.1 _ (g 0).2).2.2))
  let F : Finset M := hSfin.toFinset
  have hF_mem : ∀ a, a ∈ F ↔ a ∈ S := fun a ↦ Set.Finite.mem_toFinset hSfin
  have hF_ne : F.Nonempty := ⟨q₀, (hF_mem q₀).mpr hSP.1⟩
  have hF_card_pos : 1 ≤ F.card := Finset.one_le_card.mpr hF_ne
  let r : M := ∑ a ∈ F, a
  have hr : IsStarProjection r :=
    isStarProjection_finset_sum F id (fun a ha ↦ (hSP.2.1 a ((hF_mem a).mp ha)).1)
      (fun a ha b hb hab ↦ hSP.2.2 ((hF_mem a).mp ha) ((hF_mem b).mp hb) hab)
  have hr_le : ProjLe r c₀ := by
    rw [projLe_iff, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha ↦ (hSP.2.1 a ((hF_mem a).mp ha)).2.1.mul_eq
  let s : M := c₀ - r
  have hs : IsStarProjection s := hr_le.isStarProjection_sub hr hc₀_cent.1
  have hs_le : ProjLe s c₀ := projLe_sub_self hc₀_cent.1 hr_le
  have hrs : r * s = 0 := hr_le.mul_sub hr
  have has_orth : ∀ a ∈ S, a * s = 0 := fun a ha ↦
    mul_eq_zero_of_projLe hs hs
      (projLe_finset_sum (s := F) (p := id) (fun b hb ↦ (hSP.2.1 b ((hF_mem b).mp hb)).1)
        (fun b hb d hd hbd ↦ hSP.2.2 ((hF_mem b).mp hb) ((hF_mem d).mp hd) hbd)
        ((hF_mem a).mpr ha))
      (projLe_refl hs) hrs
  obtain ⟨d, hd_cent, hd1, hd2⟩ := generalized_projection_comparison M hs hq₀.1
  have hdq₀_ne : d * q₀ ≠ 0 := by
    intro hdq₀_zero
    have h1dq₀ : (1 - d) * q₀ = q₀ := by rw [sub_mul, one_mul, hdq₀_zero, sub_zero]
    rw [h1dq₀] at hd2
    rcases hd2 with ⟨b, hb, hb_le, hq₀b⟩
    have hb_le_s : ProjLe b s := hb_le.trans (projLe_mul_central (isCentral_one_sub hd_cent) hs)
    have hb_le_c₀ : ProjLe b c₀ := hb_le_s.trans hs_le
    have hb_ne : b ≠ 0 := fun hb0 ↦
      hq₀_ne ((murrayVonNeumannEquiv_zero_right_iff hq₀.1).mp (hb0 ▸ hq₀b))
    have hb_not_mem : b ∉ S := fun hmem ↦
      hb_ne ((hb_le_s.mul_eq_right hb hs).symm.trans
        (mul_eq_zero_symm_of_isStarProjection hb hs (has_orth b hmem)))
    have hins : insert b S ∈ P := by
      refine ⟨Set.mem_insert_of_mem b hSP.1, ?_, ?_⟩
      · rintro a (rfl | ha)
        · exact ⟨hb, hb_le_c₀, hq₀b⟩
        · exact hSP.2.1 a ha
      · refine hSP.2.2.insert fun a ha _ ↦ ?_
        have hab : a * b = 0 :=
          mul_eq_zero_of_projLe hb hs (projLe_refl (hSP.2.1 a ha).1) hb_le_s (has_orth a ha)
        exact ⟨mul_eq_zero_symm_of_isStarProjection (hSP.2.1 a ha).1 hb hab, hab⟩
    exact hb_not_mem (hSmax.eq_of_subset hins (Set.subset_insert b S) ▸ Set.mem_insert b S)
  let c₁ : M := d * c₀
  have hc₁_cent : IsCentralStarProjection c₁ := isCentral_mul hd_cent hc₀_cent
  have hc₁_le_c₀ : ProjLe c₁ c₀ := projLe_mul_central hd_cent hc₀_cent.1
  have hc₁_le_rem : ProjLe c₁ rem := hc₁_le_c₀.trans hc₀_le_rem
  have hc₁_ne : c₁ ≠ 0 := fun hc₁0 ↦ hdq₀_ne (by
    calc d * q₀ = d * (c₀ * q₀) := by rw [hq₀_le_c₀.mul_eq_right hq₀.1 hc₀_cent.1]
      _ = c₁ * q₀ := (mul_assoc d c₀ q₀).symm
      _ = 0 := by rw [hc₁0, zero_mul])
  have hc₁s_eq : d * s = c₁ * s := by
    rw [mul_assoc, hs_le.mul_eq_right hs hc₀_cent.1]
  have hc₁q₀_eq : d * q₀ = c₁ * q₀ := by
    rw [mul_assoc, hq₀_le_c₀.mul_eq_right hq₀.1 hc₀_cent.1]
  rw [hc₁s_eq, hc₁q₀_eq] at hd1
  rcases hd1 with ⟨q', hq', hq'_le, hs_eq_q'⟩
  have hc₁q₀_ab : IsAbelianProjection (c₁ * q₀) :=
    isAbelianProjection_of_projLe hq₀ (hc₁_cent.isStarProjection_mul hq₀.1)
      (projLe_mul_central hc₁_cent hq₀.1)
  let d₁ : M := centralSupport M q'
  have hd₁_cent : IsCentralStarProjection d₁ := isCentralStarProjection_centralSupport M q'
  have hq'_eq : d₁ * (c₁ * q₀) = q' := centralSupport_mul_abelian_eq M hc₁q₀_ab hq' hq'_le
  have hd₁_le_c₁ : ProjLe d₁ c₁ :=
    projLe_central_of_mul_eq_self M hc₁_cent
      ((hq'_le.trans (projLe_mul_central_left hc₁_cent)).mul_eq_right hq' hc₁_cent.1)
  let eqF : Fin F.card ≃ F := F.equivFin.symm
  have ha_ab : ∀ a ∈ S, IsAbelianProjection a := fun a ha ↦
    isAbelianProjection_of_murrayVonNeumannEquiv hq₀ (hSP.2.1 a ha).1 (hSP.2.1 a ha).2.2.symm
  have hsum_eqF : ∑ i : Fin F.card, (eqF i : M) = r := by
    change ∑ i : Fin F.card, (eqF i : M) = ∑ a ∈ F, a
    rw [← Finset.sum_attach (s := F) (f := fun a ↦ a)]
    exact Fintype.sum_equiv eqF (fun i ↦ (eqF i : M)) (fun x ↦ (x : M)) (fun _ ↦ rfl)
  by_cases hdiff : c₁ - d₁ ≠ 0
  · let c' : M := c₁ - d₁
    have hc'_cent : IsCentralStarProjection c' := isCentral_sub hc₁_cent hd₁_cent hd₁_le_c₁
    have hc'_le_c₁ : ProjLe c' c₁ := projLe_sub_self hc₁_cent.1 hd₁_le_c₁
    have hc'_le_c₀ : ProjLe c' c₀ := hc'_le_c₁.trans hc₁_le_c₀
    have hc'q' : c' * q' = 0 := by
      rw [← hq'_eq, ← mul_assoc, hd₁_le_c₁.sub_mul hd₁_cent.1 hc₁_cent.1, zero_mul]
    have hc's : c' * s = 0 := by
      have h0 : c' * (c₁ * s) = 0 :=
        (hc'_cent.mul_eq_zero_iff_of_murrayVonNeumannEquiv hs_eq_q').mpr hc'q'
      rwa [← mul_assoc, hc'_le_c₁.mul_eq] at h0
    have hc'r : c' * r = c' := by
      have hrc₀ : r + s = c₀ := add_sub_cancel r c₀
      calc c' * r = c' * r + c' * s := by rw [hc's, add_zero]
        _ = c' * (r + s) := (mul_add _ _ _).symm
        _ = c' * c₀ := by rw [hrc₀]
        _ = c' := hc'_le_c₀.mul_eq
    refine ⟨c', hc'_cent, F.card - 1, hc'_le_c₁.trans hc₁_le_rem, hdiff, ?_⟩
    have hcard : F.card - 1 + 1 = F.card := Nat.sub_add_cancel hF_card_pos
    rw [hcard]
    refine (isTypeIn_corner_iff hc'_cent).mpr
      ⟨hF_card_pos, hdiff, fun i ↦ c' * (eqF i : M), ?_, ?_, ?_, ?_⟩
    · intro i
      have hiS : (eqF i : M) ∈ S := (hF_mem _).mp (eqF i).2
      exact isAbelianProjection_of_projLe (ha_ab _ hiS)
        (hc'_cent.isStarProjection_mul (hSP.2.1 _ hiS).1)
        (projLe_mul_central hc'_cent (hSP.2.1 _ hiS).1)
    · intro i j hij
      have hiS : (eqF i : M) ∈ S := (hF_mem _).mp (eqF i).2
      have hjS : (eqF j : M) ∈ S := (hF_mem _).mp (eqF j).2
      have hne : (eqF i : M) ≠ (eqF j : M) := fun h ↦ hij (eqF.injective (Subtype.ext h))
      rw [mul_central_mul_central hc'_cent, hSP.2.2 hiS hjS hne, mul_zero]
    · intro i j
      have hiS : (eqF i : M) ∈ S := (hF_mem _).mp (eqF i).2
      have hjS : (eqF j : M) ∈ S := (hF_mem _).mp (eqF j).2
      exact hc'_cent.murrayVonNeumannEquiv_mul
        ((hSP.2.1 _ hiS).2.2.symm.trans (hSP.2.1 _ hiS).1 hq₀.1 (hSP.2.1 _ hjS).1
          (hSP.2.1 _ hjS).2.2)
    · rw [← Finset.mul_sum, hsum_eqF, hc'r]
  · push Not at hdiff
    have hd₁_eq : d₁ = c₁ := (sub_eq_zero.mp hdiff).symm
    have hq'_eq' : q' = c₁ * q₀ := by
      rw [← hq'_eq, hd₁_eq, ← mul_assoc, hc₁_cent.1.isIdempotentElem.eq]
    rw [hq'_eq'] at hs_eq_q'
    have hc₁s_ab : IsAbelianProjection (c₁ * s) :=
      isAbelianProjection_of_murrayVonNeumannEquiv hc₁q₀_ab
        (hc₁_cent.isStarProjection_mul hs) hs_eq_q'
    let e : Fin (F.card + 1) → M :=
      Fin.lastCases (c₁ * s) (fun i ↦ c₁ * (eqF i : M))
    have he_eq_q₀ : ∀ i : Fin (F.card + 1), MurrayVonNeumannEquiv (e i) (c₁ * q₀) := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [e] using hs_eq_q'
      · have hjS : (eqF j : M) ∈ S := (hF_mem _).mp (eqF j).2
        simpa [e] using hc₁_cent.murrayVonNeumannEquiv_mul (hSP.2.1 _ hjS).2.2.symm
    refine ⟨c₁, hc₁_cent, F.card, hc₁_le_rem, hc₁_ne, ?_⟩
    refine (isTypeIn_corner_iff hc₁_cent).mpr
      ⟨Nat.succ_pos _, hc₁_ne, e, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [e] using hc₁s_ab
      · have hjS : (eqF j : M) ∈ S := (hF_mem _).mp (eqF j).2
        simpa [e] using isAbelianProjection_of_projLe (ha_ab _ hjS)
          (hc₁_cent.isStarProjection_mul (hSP.2.1 _ hjS).1)
          (projLe_mul_central hc₁_cent (hSP.2.1 _ hjS).1)
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · intro j
        refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
        have hjS : (eqF j' : M) ∈ S := (hF_mem _).mp (eqF j').2
        have hsa : s * (eqF j' : M) = 0 :=
          mul_eq_zero_symm_of_isStarProjection (hSP.2.1 _ hjS).1 hs (has_orth _ hjS)
        simp only [e, Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [mul_central_mul_central hc₁_cent, hsa, mul_zero]
      · intro j
        refine Fin.lastCases (fun _ ↦ ?_) (fun j' hne' ↦ ?_) j
        · have hiS : (eqF i' : M) ∈ S := (hF_mem _).mp (eqF i').2
          simp only [e, Fin.lastCases_last, Fin.lastCases_castSucc]
          rw [mul_central_mul_central hc₁_cent, has_orth _ hiS, mul_zero]
        · have hiS : (eqF i' : M) ∈ S := (hF_mem _).mp (eqF i').2
          have hjS : (eqF j' : M) ∈ S := (hF_mem _).mp (eqF j').2
          have hne : (eqF i' : M) ≠ (eqF j' : M) := fun h ↦
            hne' (congrArg Fin.castSucc (eqF.injective (Subtype.ext h)))
          simp only [e, Fin.lastCases_castSucc]
          rw [mul_central_mul_central hc₁_cent, hSP.2.2 hiS hjS hne, mul_zero]
    · intro i j
      have hi_proj : IsStarProjection (e i) := by
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa [e] using hc₁s_ab.1
        · simpa [e] using hc₁_cent.isStarProjection_mul (hSP.2.1 _ ((hF_mem _).mp (eqF i').2)).1
      have hj_proj : IsStarProjection (e j) := by
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simpa [e] using hc₁s_ab.1
        · simpa [e] using hc₁_cent.isStarProjection_mul (hSP.2.1 _ ((hF_mem _).mp (eqF j').2)).1
      exact (he_eq_q₀ i).trans hi_proj hc₁q₀_ab.1 hj_proj (he_eq_q₀ j).symm
    · rw [Fin.sum_univ_castSucc]
      simp only [e, Fin.lastCases_last, Fin.lastCases_castSucc, ← Finset.mul_sum, hsum_eqF,
        ← mul_add, s, add_sub_cancel r c₀]
      exact hc₁_le_c₀.mul_eq

private lemma exists_central_typeIn_decomp {zItot : M}
    (hzItot_cent : IsCentralStarProjection zItot) (hzItot_fin : IsFiniteProjection zItot)
    (hAb : ∀ r : M, IsCentralStarProjection r → ProjLe r zItot → r ≠ 0 →
      ∃ q : M, IsAbelianProjection q ∧ ProjLe q r ∧ q ≠ 0) :
    ∃ zI : ℕ → {z : M // IsCentralStarProjection z},
      (∀ m n, m ≠ n → (zI m : M) * (zI n : M) = 0) ∧
      projSupFamily (fun n ↦ (zI n : M)) = zItot ∧
      (∀ n, (zI n : M) ≠ 0 →
        IsTypeIn (cornerVonNeumannAlgebra M (zI n).1.2 (isStarProjection_coe (zI n).2.1))
          (n + 1)) := by
  classical
  have hstep : ∀ n : ℕ, ∃ z : {c : M // IsCentralStarProjection c},
      ProjLe z.1 zItot ∧
      (z.1 ≠ 0 →
        IsTypeIn (cornerVonNeumannAlgebra M z.1.2 (isStarProjection_coe z.2.1)) (n + 1)) ∧
      (∀ c : M, ∀ hc : IsCentralStarProjection c, ProjLe c zItot → c * z.1 = 0 → c ≠ 0 →
        ¬ IsTypeIn (cornerVonNeumannAlgebra M c.2 (isStarProjection_coe hc.1)) (n + 1)) := by
    intro n
    let P : Set (Set M) :=
      {Z | (∀ c ∈ Z, ∃ hc : IsCentralStarProjection c, ProjLe c zItot ∧ c ≠ 0 ∧
          IsTypeIn (cornerVonNeumannAlgebra M c.2 (isStarProjection_coe hc.1)) (n + 1)) ∧
        Z.Pairwise fun c₁ c₂ ↦ c₁ * c₂ = 0}
    obtain ⟨Z, hZmax⟩ := zorn_subset P fun C hC hch ↦
      ⟨⋃₀ C, ⟨fun c ⟨T, hTC, hcT⟩ ↦ (hC hTC).1 c hcT,
        fun c₁ ⟨T₁, hT₁, hc₁⟩ c₂ ⟨T₂, hT₂, hc₂⟩ hne ↦ (hch.total hT₁ hT₂).elim
          (fun h ↦ (hC hT₂).2 (h hc₁) hc₂ hne) (fun h ↦ (hC hT₁).2 hc₁ (h hc₂) hne)⟩,
        fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
    have hZP : Z ∈ P := hZmax.prop
    let zn : M := projSupFamily (fun c : Z ↦ (c : M))
    have hzn_cent : IsCentralStarProjection zn :=
      isCentral_projSupFamily (fun c : Z ↦ (c : M)) (fun c ↦ (hZP.1 c.1 c.2).choose)
    refine ⟨⟨zn, hzn_cent⟩,
      projSupFamily_projLe (fun c : Z ↦ (hZP.1 c.1 c.2).choose.1) hzItot_cent.1
        (fun c ↦ (hZP.1 c.1 c.2).choose_spec.1),
      fun hne ↦ isTypeIn_projSupFamily_central (Nat.succ_pos n)
        (fun c : Z ↦ (hZP.1 c.1 c.2).choose)
        (fun c₁ c₂ h ↦ hZP.2 c₁.2 c₂.2 (fun heq ↦ h (Subtype.ext heq)))
        (fun c _ ↦ (hZP.1 c.1 c.2).choose_spec.2.2) hne,
      fun c hc hc_le hc_orth hc_ne hc_type ↦ ?_⟩
    have hc_not_mem : c ∉ Z := fun hmem ↦ by
      have hle := projLe_projSupFamily (fun u : Z ↦ (u : M))
        (fun u ↦ (hZP.1 u.1 u.2).choose.1) ⟨c, hmem⟩
      exact hc_ne (hle.mul_eq.symm.trans hc_orth)
    have hins : insert c Z ∈ P := by
      refine ⟨?_, ?_⟩
      · rintro u (rfl | hu)
        · exact ⟨hc, hc_le, hc_ne, hc_type⟩
        · exact hZP.1 u hu
      · refine hZP.2.insert fun u hu _ ↦ ?_
        have hu_le : ProjLe u zn :=
          projLe_projSupFamily (fun v : Z ↦ (v : M)) (fun v ↦ (hZP.1 v.1 v.2).choose.1) ⟨u, hu⟩
        have h1 : c * u = 0 :=
          mul_eq_zero_of_projLe (hZP.1 u hu).choose.1 hzn_cent.1 (projLe_refl hc.1) hu_le hc_orth
        exact ⟨h1, mul_eq_zero_symm_of_isStarProjection hc.1 (hZP.1 u hu).choose.1 h1⟩
    exact hc_not_mem (hZmax.eq_of_subset hins (Set.subset_insert c Z) ▸ Set.mem_insert c Z)
  choose zI hzI_le hzI_type hzI_max using hstep
  have horth : ∀ m n, m ≠ n → (zI m : M) * (zI n : M) = 0 := by
    intro m n hmn
    by_contra hw0
    let w : M := (zI m : M) * (zI n : M)
    have hw_cent : IsCentralStarProjection w := isCentral_mul (zI m).2 (zI n).2
    have hm0 : (zI m : M) ≠ 0 := fun h0 ↦ hw0 (by simp [h0])
    have hn0 : (zI n : M) ≠ 0 := fun h0 ↦ hw0 (by simp [h0])
    have htm := isTypeIn_corner_of_projLe (zI m).2 hw_cent
      (projLe_mul_central_left (zI m).2) hw0 (hzI_type m hm0)
    have htn := isTypeIn_corner_of_projLe (zI n).2 hw_cent
      (projLe_mul_central (zI m).2 (zI n).2.1) hw0 (hzI_type n hn0)
    exact hmn (Nat.succ.inj (isTypeIn_unique htm htn))
  let zIsup : M := projSupFamily (fun n ↦ (zI n : M))
  have hzIsup_cent : IsCentralStarProjection zIsup :=
    isCentral_projSupFamily (fun n ↦ (zI n : M)) (fun n ↦ (zI n).2)
  have hzIsup_le : ProjLe zIsup zItot :=
    projSupFamily_projLe (fun n ↦ (zI n).2.1) hzItot_cent.1 hzI_le
  have hsup_eq : zIsup = zItot := by
    let rem : M := zItot - zIsup
    have hrem_cent : IsCentralStarProjection rem :=
      isCentral_sub hzItot_cent hzIsup_cent hzIsup_le
    have hrem_le : ProjLe rem zItot := projLe_sub_self hzItot_cent.1 hzIsup_le
    have hrem_zero : rem = 0 := by
      by_contra hrem_ne
      obtain ⟨q₀, hq₀_ab, hq₀_le, hq₀_ne⟩ := hAb rem hrem_cent hrem_le hrem_ne
      obtain ⟨c, hc, k, hc_le, hc_ne, hc_type⟩ :=
        exists_typeIn_sub_of_abelian_finite hrem_cent
          (isFinite_of_projLe hzItot_fin hrem_cent.1 hrem_le) hq₀_ab hq₀_le hq₀_ne
      have hc_orth : c * (zI k : M) = 0 :=
        mul_eq_zero_of_projLe (zI k).2.1 hzIsup_cent.1 hc_le
          (projLe_projSupFamily (fun n ↦ (zI n : M)) (fun n ↦ (zI n).2.1) k)
          (hzIsup_le.sub_mul hzIsup_cent.1 hzItot_cent.1)
      exact hzI_max k c hc (hc_le.trans hrem_le) hc_orth hc_ne hc_type
    exact (sub_eq_zero.mp hrem_zero).symm
  exact ⟨zI, horth, hsup_eq, hzI_type⟩

/-- **Kadison--Ringrose central type decomposition** (Theorems 6.5.2 and 6.6.5): every concrete
von Neumann algebra `M` decomposes uniquely along pairwise orthogonal central projections into
Type $\mathrm{I}_n$ ($n \ge 1$), Type $\mathrm{II}_1$, and properly infinite direct summands. -/
theorem exists_central_type_decomposition
    (M : VonNeumannAlgebra H) :
    ∃ (zI : ℕ → {z : M // StarProjection.IsCentralStarProjection z})
      (zII1 zInf : {z : M // StarProjection.IsCentralStarProjection z}),
      (∀ m n, m ≠ n → (zI m : M) * (zI n : M) = 0) ∧
      projSupFamily (fun n ↦ (zI n : M)) + (zII1 : M) + (zInf : M) = 1 ∧
      (∀ n, (zI n : M) ≠ 0 →
        IsTypeIn (cornerVonNeumannAlgebra M (zI n).1.2 (isStarProjection_coe (zI n).2.1))
          (n + 1)) ∧
      ((zII1 : M) ≠ 0 →
        IsTypeII1 (cornerVonNeumannAlgebra M zII1.1.2 (isStarProjection_coe zII1.2.1))) ∧
      ((zInf : M) ≠ 0 →
        IsProperlyInfinite (cornerVonNeumannAlgebra M zInf.1.2
          (isStarProjection_coe zInf.2.1))) := by
  obtain ⟨zFin, zInf, hzFin_fin, hFin_Inf, hInf⟩ :=
    exists_central_finite_properlyInfinite_decomp M
  obtain ⟨zItot, zII1, hzItot_le, hI_II1, hAb, hII1⟩ :=
    exists_central_typeI_typeII1_decomp zFin.2 hzFin_fin
  obtain ⟨zI, horth, hsup, hI⟩ :=
    exists_central_typeIn_decomp zItot.2
      (isFinite_of_projLe hzFin_fin zItot.2.1 hzItot_le) hAb
  refine ⟨zI, zII1, zInf, horth, ?_, hI, hII1, hInf⟩
  rw [hsup, hI_II1, hFin_Inf]

end CentralDecomposition

end

end PaperLib.VonNeumannAlgebra

