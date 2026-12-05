module

public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import PaperLib.Analysis.VonNeumannAlgebra.FactorType
public import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity

import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import PaperLib.Analysis.OperatorAlgebraClassification.NormalTrace
import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition.CantorBernstein
import PaperLib.Analysis.VonNeumannAlgebra.SemifiniteFactor

/-! # Intrinsic Murray–von Neumann Dimension Functions and the Free Group Factor
Constructs intrinsic $[0, \infty]$-valued Murray–von Neumann dimension functions on diffuse
projection-central concrete von Neumann algebras and deduces the Type $\mathrm{II}_1$ factor
structure of $L(\mathbb{F}_2)$.
-/

public section
open scoped ENNReal InnerProductSpace ComplexOrder Topology
open TauCeti

namespace VonNeumannAlgebra
open StarProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every concrete factor on a nontrivial Hilbert space is projection-central. -/
theorem IsFactor.isProjectionCentral [Nontrivial H] {M : VonNeumannAlgebra H} (hM : M.IsFactor) :
    IsProjectionCentral M := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H); rw [isProjectionCentral_iff]
  refine ⟨fun h10 ↦ hv (by simpa using DFunLike.congr_fun (congrArg Subtype.val h10) v),
    fun z hz ↦ ?_⟩
  have hz_c : z.1 ∈ M.center := mem_center_iff.mpr ⟨z.2, mem_commutant_iff.mpr fun _ hx ↦
    congrArg Subtype.val (hz.mul_comm ⟨_, hx⟩)⟩
  rw [isFactor_iff.mp hM, mem_bot] at hz_c; obtain ⟨c, hc⟩ := hz_c
  have hz_eq : z = algebraMap ℂ M c := Subtype.ext hc.symm
  have hsq : z.1 * z.1 = z.1 := congrArg Subtype.val hz.isStarProjection.isIdempotentElem
  rw [← hc, ← map_mul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hsq
  have hcc : c * c - c = 0 := (smul_eq_zero.mp (by rw [sub_smul, show (c * c) • v = c • v by
    simpa using DFunLike.congr_fun hsq v, sub_self])).resolve_right hv
  exact (mul_eq_zero.mp (by linear_combination hcc : c * (c - 1) = 0)).imp
    (fun h0 ↦ by rw [hz_eq, h0, map_zero]) fun h1 ↦ by rw [hz_eq, sub_eq_zero.mp h1, map_one]
variable {M : VonNeumannAlgebra H}
private abbrev IP (p : M) := IsStarProjection p

private abbrev IF (p : M) := IsFiniteProjection p

private abbrev ME (p q : M) := MurrayVonNeumannEquiv p q

private abbrev MS (p q : M) := MurrayVonNeumannSubequiv p q

private abbrev IC (N : VonNeumannAlgebra H) := IsProjectionCentral N

private abbrev ID (N : VonNeumannAlgebra H) := IsDiffuse N

private alias oSym := mul_eq_zero_symm_of_isStarProjection

private alias subOr := murrayVonNeumannSubequiv_or_of_isProjectionCentral

private alias eqCj := murrayVonNeumannEquiv_conj_of_projLe

private alias pCj := isStarProjection_conj_of_projLe

private alias pR := projLe_refl

private alias eqR := murrayVonNeumannEquiv_refl

private alias cP := isStarProjection_coe

private alias sLe := projSupFamily_projLe

private alias leS := projLe_projSupFamily

private alias s0r := murrayVonNeumannSubequiv_zero_right_iff

private alias pS := isStarProjection_projSupFamily

private alias nTop := ENNReal.ofNat_ne_top

private lemma toS {p q : M} (h : ME p q) (hq : IP q) : MS p q := h.murrayVonNeumannSubequiv hq

private lemma subP {p q : M} (hpq : ProjLe p q) (hp : IP p) (hq : IP q) : IP (q - p) :=
  hpq.isStarProjection_sub hp hq

private lemma lAl {p q : M} (hp : IP p) (hpq : p * q = 0) : ProjLe p (p + q) :=
  projLe_iff.mpr <| by rw [mul_add, hp.isIdempotentElem.eq, hpq, add_zero]

private lemma lAr {p q : M} (hp : IP p) (hq : IP q) (hpq : p * q = 0) : ProjLe q (p + q) :=
  projLe_iff.mpr <| by rw [mul_add, oSym hp hq hpq, hq.isIdempotentElem.eq, zero_add]

private lemma sLeS {p q : M} (hq : IP q) (hpq : ProjLe p q) : ProjLe (q - p) q :=
  projLe_iff.mpr <| by rw [sub_mul, hq.isIdempotentElem.eq, hpq.mul_eq]

private lemma addL {p q r : M} (hp : ProjLe p r) (hq : ProjLe q r) : ProjLe (p + q) r :=
  projLe_iff.mpr <| by rw [add_mul, hp.mul_eq, hq.mul_eq]

private lemma oLe {p q r s : M} (hq : IP q) (hs : IP s) (hpr : ProjLe p r) (hqs : ProjLe q s)
    (hrs : r * s = 0) : p * q = 0 := by
  rw [← hpr.mul_eq, ← hqs.mul_eq_right hq hs, mul_assoc p r, ← mul_assoc r, hrs]; simp

private lemma eqW {p q : M} (hp : IP p) (hq : IP q) (h : ME p q) :
    ∃ v : M, IsPartialIsometry v ∧ star v * v = p ∧ v * star v = q ∧ v * p = v :=
  ⟨h.normalizedWitness, h.isPartialIsometry_normalizedWitness hp hq,
    h.star_normalizedWitness_mul_self hp hq, h.normalizedWitness_mul_star_self hp hq,
    h.normalizedWitness_mul_right hp⟩

/-- Murray–von Neumann finiteness is invariant under Murray–von Neumann equivalence. -/
theorem isFiniteProjection_of_murrayVonNeumannEquiv {p q : M} (hp : IsFiniteProjection p)
    (hq : IsStarProjection q) (h : MurrayVonNeumannEquiv p q) : IsFiniteProjection q := by
  refine ⟨hq, fun r hr hrq hqr ↦ ?_⟩; obtain ⟨v, _, hv_i, hv_f, hv_r⟩ := eqW hp.1 hq h
  let r₀ := star v * r * star (star v); have hr_sv : ProjLe r (star (star v) * star v) := by
    rwa [star_star, hv_f]
  have hr₀ := pCj hr hr_sv; have hr₀_le : ProjLe r₀ p := by
    dsimp only [r₀]; rw [star_star]
    simpa [hv_i] using projLe_conj_mul_star_self (w := star v) (r := r) (by rwa [star_star, hv_f])
  have hr₀_eq : r₀ = p := hp.eq_of_projLe_of_equiv hr₀ hr₀_le ((h.trans hp.1 hq hr hqr).trans
    hp.1 hr hr₀ (eqCj hr hr_sv))
  rw [← hrq.mul_eq, ← hrq.mul_eq_right hr hq,
    show q * r * q = v * r₀ * star v by simp [r₀, ← hv_f, mul_assoc], hr₀_eq, hv_r, hv_f]

/-- Any $*$-projection dominated by a Murray–von Neumann finite projection is finite. -/
theorem isFiniteProjection_of_projLe {p q : M} (hq : IsFiniteProjection q)
    (hp : IsStarProjection p) (hpq : ProjLe p q) : IsFiniteProjection p := by
  refine ⟨hp, fun r hr hrp hpr ↦ ?_⟩; have hsub := subP hpq hp hq.1
  have hor := oLe hr hp (pR hsub) hrp (hpq.sub_mul hp hq.1)
  have heq := (eqR hsub).add hsub hp hsub hr (hpq.sub_mul hp hq.1) hor hpr
  rw [sub_add_cancel] at heq; exact add_left_cancel ((hq.eq_of_projLe_of_equiv (hsub.add hr hor)
    (addL (sLeS hq.1 hpq) (hrp.trans hpq)) heq).trans (sub_add_cancel q p).symm)

private lemma eq_sub_sub {p p₁ a a₁ : M} (hp₁ : IF p₁) (hp : IP p) (ha : IP a) (ha₁ : IP a₁)
    (hap : ProjLe a p) (ha₁p₁ : ProjLe a₁ p₁) (hpp₁ : ME p p₁) (haa₁ : ME a a₁)
    (hsub : MS (p - a) (p₁ - a₁)) : ME (p - a) (p₁ - a₁) := by
  rcases hsub with ⟨b₁, hb₁, hb₁_le, hpa_b₁⟩
  have ha₁_orth := oLe hb₁ (subP ha₁p₁ ha₁ hp₁.1) (pR ha₁) hb₁_le (ha₁p₁.mul_sub ha₁)
  have hab_eq := hp₁.eq_of_projLe_of_equiv (ha₁.add hb₁ ha₁_orth) (addL ha₁p₁ (hb₁_le.trans
    (sLeS hp₁.1 ha₁p₁))) (hpp₁.symm.trans hp₁.1 hp (ha₁.add hb₁ ha₁_orth) (by
      simpa [add_sub_cancel] using haa₁.add ha (subP hap ha hp) ha₁ hb₁ (hap.mul_sub ha)
        ha₁_orth hpa_b₁))
  exact (add_left_cancel (hab_eq.trans (add_sub_cancel a₁ p₁).symm)) ▸ hpa_b₁

/-- Finite cancellation of $*$-projections in a projection-central von Neumann algebra. -/
theorem murrayVonNeumannEquiv_sub_of_isFiniteProjection (hM : IsProjectionCentral M)
    {p p₁ a a₁ : M} (hp : IsFiniteProjection p) (hp₁ : IsStarProjection p₁) (ha :
    IsStarProjection a) (ha₁ : IsStarProjection a₁) (hap : ProjLe a p) (ha₁p₁ : ProjLe a₁ p₁)
    (hpp₁ : MurrayVonNeumannEquiv p p₁) (haa₁ : MurrayVonNeumannEquiv a a₁) :
    MurrayVonNeumannEquiv (p - a) (p₁ - a₁) :=
  (subOr hM (subP hap ha hp.1) (subP ha₁p₁ ha₁ hp₁)).elim (eq_sub_sub
    (isFiniteProjection_of_murrayVonNeumannEquiv hp hp₁ hpp₁) hp.1 ha ha₁ hap ha₁p₁ hpp₁ haa₁)
    fun hge ↦ (eq_sub_sub hp hp₁ ha₁ ha ha₁p₁ hap hpp₁.symm haa₁.symm hge).symm

omit [CompleteSpace H] in
private lemma starProj_congr {U V : Submodule ℂ H} [hU : U.HasOrthogonalProjection]
    [hV : V.HasOrthogonalProjection] (h : U = V) : U.starProjection = V.starProjection := by
  subst h; exact congrArg (@Submodule.starProjection ℂ H _ _ _ U) (Subsingleton.elim hU hV)

private lemma projLattice_props {p q e : M} (hp : IP p) (hq : IP q) (he : IP e)
    (hpe : ProjLe p e) (hqe : ProjLe q e) : ProjLe (projMeet p q) p ∧ ProjLe (projMeet p q) q ∧
    ProjLe p (projJoin p q) ∧ ProjLe q (projJoin p q) ∧ ProjLe (projJoin p q) e ∧
    projJoin q p = projJoin p q ∧ projMeet q p = projMeet p q := by
  let U := (p : H →L[ℂ] H).range.topologicalClosure; let V := (q : H →L[ℂ]
    H).range.topologicalClosure; let _ := hasOrthogonalProjection_inf U V
  let _ := hasOrthogonalProjection_inf V U
  have hrng {x : M} (hx : IP x) : (x : H →L[ℂ] H).range.topologicalClosure.starProjection =
      (x : H →L[ℂ] H) := by
    obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.mp (cP hx)
    rw [starProj_congr (ContinuousLinearMap.IsIdempotentElem.isClosed_range
      (cP hx).isIdempotentElem).submodule_topologicalClosure_eq, ← h]
  have hle_m {A : Submodule ℂ H} [A.HasOrthogonalProjection] {y : M} (hy : A.starProjection =
      (y : H →L[ℂ] H)) (hs : U ⊓ V ≤ A) : ProjLe (projMeet p q) y := by
    rw [projLe_iff]; apply Subtype.ext; have h := Submodule.projLe_starProjection_iff.mpr hs
    rwa [projLe_iff, hy] at h
  let F : Bool → M := fun b ↦ if b then p else q; have hF b : IP (F b) := Bool.rec hq hp b
  have hj_sup : projJoin p q = projSupFamily F := Subtype.ext <| by
    rw [projJoin_def, projSupFamily_def]; exact starProj_congr (congrArg _
      (by rw [iSup_bool_eq]; rfl : U ⊔ V = ⨆ b, (F b : H →L[ℂ] H).range.topologicalClosure))
  exact ⟨hle_m (hrng hp) inf_le_left, hle_m (hrng hq) inf_le_right, hj_sup.symm ▸ leS F hF true,
    hj_sup.symm ▸ leS F hF false, hj_sup.symm ▸ sLe hF he (Bool.rec hqe hpe), Subtype.ext <|
    starProj_congr (congrArg Submodule.topologicalClosure (sup_comm V U)),
    Subtype.ext <| starProj_congr (inf_comm V U)⟩

/-- Orthogonal sums of two finite projections in a projection-central algebra are finite. -/
theorem isFiniteProjection_add_of_isProjectionCentral (hM : IsProjectionCentral M) {p q : M}
    (hp : IsFiniteProjection p) (hq : IsFiniteProjection q) (hpq : p * q = 0) :
    IsFiniteProjection (p + q) := by
  set e := p + q; have he := hp.1.add hq.1 hpq; have hpe := lAl hp.1 hpq
  refine ⟨he, fun r hr hre her ↦ ?_⟩; obtain ⟨v, _, hv_i, hv_f, hv_r⟩ := eqW he hr her
  have hp_sv : ProjLe p (star v * v) := hv_i ▸ hpe; have hq_sv : ProjLe q (star v * v) := hv_i ▸
    lAr hp.1 hq.1 hpq; let p₁ := v * p * star v; let q₁ := v * q * star v
  have hp₁ := pCj hp.1 hp_sv; have hq₁ := pCj hq.1 hq_sv
  have hp₁q₁ : p₁ * q₁ = 0 := by rw [conj_mul_conj_of_projLe hp_sv, hpq, mul_zero, zero_mul]
  have hp₁_add_q₁ : p₁ + q₁ = r := by simp only [p₁, q₁, ← add_mul, ← mul_add]; rw [hv_r, hv_f]
  have hp₁e : ProjLe p₁ e := (hp₁_add_q₁ ▸ lAl hp₁ hp₁q₁).trans hre
  have hq₁e : ProjLe q₁ e := (hp₁_add_q₁ ▸ lAr hp₁ hq₁ hp₁q₁).trans hre
  set w := projJoin p₁ p; set m := projMeet p₁ p
  have hw := isStarProjection_projJoin p₁ p; have hm := isStarProjection_projMeet p₁ p
  obtain ⟨hmp₁, hmp, hp₁w, hpw, hwe, hj_c, hm_c⟩ := projLattice_props hp₁ hp.1 he hp₁e hpe
  have hsub_m := murrayVonNeumannEquiv_sub_of_isFiniteProjection hM hp hp₁ hm hm hmp hmp₁
    (eqCj hp.1 hp_sv) (eqR hm); have hwp₁_pm : ME (w - p₁) (p - m) := by
    have hpar := murrayVonNeumannEquiv_projJoin_sub_projMeet hp.1 hp₁; rwa [hj_c, hm_c] at hpar
  have hwp₁ := subP hp₁w hp₁ hw; have hwp := subP hpw hp.1 hw
  have hw_eq := (hwp₁_pm.trans hwp₁ (subP hmp hm hp.1) (subP hmp₁ hm hp₁) hsub_m).trans hwp₁
    (subP hmp₁ hm hp₁) hwp (murrayVonNeumannEquiv_projJoin_sub_projMeet hp₁ hp.1).symm
  have hew := subP hwe hw he; have hep₁ := subP hp₁e hp₁ he; have hep₁_q : ME (e - p₁) q := by
    have hadd := (eqR hew).add hew hwp₁ hew hwp (oLe hwp₁ hw (pR hew) (sLeS hw hp₁w)
      (hwe.sub_mul hw he)) (oLe hwp hw (pR hew) (sLeS hw hpw) (hwe.sub_mul hw he)) hw_eq
    rwa [sub_add_sub_cancel, sub_add_sub_cancel, add_sub_cancel_left p q] at hadd
  have hq₁_le : ProjLe q₁ (e - p₁) := by
    rw [projLe_iff, mul_sub, hq₁e.mul_eq, oSym hp₁ hq₁ hp₁q₁, sub_zero]
  rw [← hp₁_add_q₁, show q₁ = e - p₁ from (isFiniteProjection_of_murrayVonNeumannEquiv hq hep₁
    hep₁_q.symm).eq_of_projLe_of_equiv hq₁ hq₁_le (hep₁_q.trans hep₁ hq.1 hq₁ (eqCj hq.1 hq_sv)),
    add_sub_cancel]

/-- Finite orthogonal sums of finite projections in a projection-central algebra are finite. -/
theorem isFiniteProjection_finset_sum_of_isProjectionCentral (hM : IsProjectionCentral M)
    {ι : Type*} (s : Finset ι) (p : ι → M) (hp : ∀ i ∈ s, IsFiniteProjection (p i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0) : IsFiniteProjection (∑ i ∈ s, p i) := by
  classical induction s using Finset.induction with
  | empty => simp [isFiniteProjection_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; refine isFiniteProjection_add_of_isProjectionCentral hM
      (hp _ (Finset.mem_insert_self _ _)) (ih (fun _ hi ↦ hp _ (Finset.mem_insert_of_mem hi))
      (fun _ hi _ hj ↦ horth _ (Finset.mem_insert_of_mem hi) _ (Finset.mem_insert_of_mem hj)))
      ((Finset.mul_sum s p (p a)).trans (Finset.sum_eq_zero fun _ hi ↦ horth _
        (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hi) fun h ↦ ha (h ▸ hi)))

/-- Every $*$-projection in a diffuse projection-central algebra halves as $f = a + b$. -/
theorem exists_orth_equiv_add_eq_of_isDiffuse (hM : IsProjectionCentral M) (hdiff : IsDiffuse M)
    {f : M} (hf : IsStarProjection f) : ∃ a b : M, IsStarProjection a ∧ IsStarProjection b ∧
    a * b = 0 ∧ a + b = f ∧ MurrayVonNeumannEquiv a b := by classical
  let supp (v : M) := star v * v + v * star v; let P : Set (Set M) :=
    {S | (∀ v ∈ S, IsPartialIsometry v ∧ star v * v ≠ 0 ∧ ProjLe (star v * v) f ∧
      ProjLe (v * star v) f ∧ (star v * v) * (v * star v) = 0) ∧
      S.Pairwise fun v w ↦ supp v * supp w = 0}
  obtain ⟨S, hSmax⟩ := zorn_subset P fun c hc hch ↦ ⟨⋃₀ c, ⟨fun v ⟨T, hTc, hvT⟩ ↦ (hc hTc).1 v
    hvT, fun v ⟨T₁, hT₁, hv⟩ w ⟨T₂, hT₂, hw⟩ hne ↦ (hch.total hT₁ hT₂).elim (fun h ↦ (hc hT₂).2 (h
    hv) hw hne) fun h ↦ (hc hT₁).2 hv (h hw) hne⟩, fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hSP := hSmax.prop; have hs_p {v : M} (hv : v ∈ S) :=
    (hSP.1 v hv).1.isStarProjection_star_mul_self; have hr_p {v : M} (hv : v ∈ S) :=
    (hSP.1 v hv).1.isStarProjection_mul_star_self; have hsupp_p v (hv : v ∈ S) : IP (supp v) :=
    (hs_p hv).add (hr_p hv) (hSP.1 v hv).2.2.2.2
  have hpair {v w : M} (hv : v ∈ S) (hw : w ∈ S) (hne : v ≠ w) : (star v * v) * (star w * w) = 0 ∧
      (v * star v) * (w * star w) = 0 ∧ (star v * v) * (w * star w) = 0 :=
    have hv0 := (hSP.1 v hv).2.2.2.2; have hw0 := (hSP.1 w hw).2.2.2.2; ⟨oLe (hs_p hw)
      (hsupp_p w hw) (lAl (hs_p hv) hv0) (lAl (hs_p hw) hw0) (hSP.2 hv hw hne), oLe (hr_p hw)
      (hsupp_p w hw) (lAr (hs_p hv) (hr_p hv) hv0) (lAr (hs_p hw) (hr_p hw) hw0)
      (hSP.2 hv hw hne), oLe (hr_p hw) (hsupp_p w hw) (lAl (hs_p hv) hv0)
      (lAr (hs_p hw) (hr_p hw) hw0) (hSP.2 hv hw hne)⟩
  obtain ⟨W, hW_pi, _, _, _, _, _, hW_src, hW_rng⟩ := exists_sotSumPartialIsometry
    (fun v hv ↦ (hSP.1 v hv).1) (fun v hv w hw hne ↦ ⟨(hpair hv hw hne).1, (hpair hv hw hne).2.1⟩)
  set a := star W * W; set b := W * star W; have ha := hW_pi.isStarProjection_star_mul_self
  have hb := hW_pi.isStarProjection_mul_star_self; have hab : a * b = 0 := oSym hb ha <| hW_rng ▸
    projSupFamily_mul_eq_zero (fun v : S ↦ hr_p v.2) ha fun w ↦ oSym ha (hr_p w.2) <| hW_src ▸
    projSupFamily_mul_eq_zero (fun v : S ↦ hs_p v.2) (hr_p w.2) fun v ↦ if hvw : v.1 = w.1 then
    hvw ▸ (hSP.1 w.1 w.2).2.2.2.2 else (hpair v.2 w.2 hvw).2.2
  have ha_f : ProjLe a f := hW_src ▸ sLe (fun v : S ↦ hs_p v.2) hf fun v ↦ (hSP.1 v.1 v.2).2.2.1
  have hb_f : ProjLe b f := hW_rng ▸ sLe (fun v : S ↦ hr_p v.2) hf fun v ↦
    (hSP.1 v.1 v.2).2.2.2.1; have hab_proj := ha.add hb hab; have hab_f := addL ha_f hb_f
  refine ⟨a, b, ha, hb, hab, ?_, ⟨W, rfl, rfl⟩⟩; by_contra hne; let r := f - (a + b)
  have hr := subP hab_f hab_proj hf; have hnot_min : ¬ IsMinimalProjection r := hdiff r
  rw [isMinimalProjection_iff] at hnot_min; push Not at hnot_min
  obtain ⟨r₁, hr₁, hr₁r, hr₁0, hr₁_ne⟩ := hnot_min (sub_ne_zero.mpr (Ne.symm hne)) hr
  have hr₂ := subP hr₁r hr₁ hr; have hr₂r := sLeS hr hr₁r; have hr₁₂ := hr₁r.mul_sub hr₁
  have hmk {x y : M} (hx : IP x) (hy : IP y) (hx0 : x ≠ 0) (hxr : ProjLe x r) (hyr : ProjLe y r)
      (hxy : x * y = 0) (hxy_s : MS x y) : ∃ u : M, IsPartialIsometry u ∧ star u * u ≠ 0 ∧
      ProjLe (star u * u) r ∧ ProjLe (u * star u) r ∧ (star u * u) * (u * star u) = 0 :=
    let ⟨c, hc, hcy, heq⟩ := hxy_s; let ⟨u, hu_pi, hu_i, hu_f, _⟩ := eqW hx hc heq
    ⟨u, hu_pi, hu_i ▸ hx0, hu_i ▸ hxr, hu_f ▸ hcy.trans hyr,
      hu_i ▸ hu_f ▸ oLe hc hy (pR hx) hcy hxy⟩
  obtain ⟨u, hu_pi, hu0, hu_src_r, hu_rng_r, hu_orth⟩ := (subOr hM hr₁ hr₂).elim
    (hmk hr₁ hr₂ hr₁0 hr₁r hr₂r hr₁₂) (hmk hr₂ hr₁ (sub_ne_zero.mpr hr₁_ne.symm) hr₂r hr₁r
      (oSym hr₁ hr₂ hr₁₂))
  have hu_supp_p : IP (supp u) := hu_pi.isStarProjection_star_mul_self.add
    hu_pi.isStarProjection_mul_star_self hu_orth
  have hu_orth_S v (hv : v ∈ S) : supp u * supp v = 0 ∧ supp v * supp u = 0 :=
    have h0 := oLe (hsupp_p v hv) hab_proj (addL hu_src_r hu_rng_r) (addL ((hW_src ▸ leS _
      (fun w : S ↦ hs_p w.2) ⟨v, hv⟩).trans (lAl ha hab)) ((hW_rng ▸ leS _ (fun w : S ↦
      hr_p w.2) ⟨v, hv⟩).trans (lAr ha hb hab))) (hab_f.sub_mul hab_proj hf)
    ⟨h0, oSym hu_supp_p (hsupp_p v hv) h0⟩
  have hu_notMem : u ∉ S := fun huS ↦ hu0 <| by
    have hm : star u * u * supp u = star u * u :=
      (lAl hu_pi.isStarProjection_star_mul_self hu_orth).mul_eq
    rwa [hu_supp_p.isIdempotentElem.eq.symm.trans (hu_orth_S u huS).1, mul_zero, eq_comm] at hm
  exact hu_notMem <| hSmax.mem_of_prop_insert ⟨fun v hv ↦ hv.elim (fun h ↦ h ▸ ⟨hu_pi, hu0,
    hu_src_r.trans (sLeS hf hab_f), hu_rng_r.trans (sLeS hf hab_f), hu_orth⟩) (fun h ↦ hSP.1 v
    h), fun v hv w hw hne' ↦ hv.elim (fun hv0 ↦ hw.elim (fun hw0 ↦ absurd (hv0.trans hw0.symm)
    hne') fun hwS ↦ hv0 ▸ (hu_orth_S w hwS).1) (fun hvS ↦ hw.elim (fun hw0 ↦ hw0 ▸
    (hu_orth_S v hvS).2) fun hwS ↦ hSP.2 hvS hwS hne')⟩

private alias fin_of_eq := isFiniteProjection_of_murrayVonNeumannEquiv

private alias fin_of_le := isFiniteProjection_of_projLe

private alias fin_add := isFiniteProjection_add_of_isProjectionCentral

private inductive IsProjDiv (q : M) : M → ℕ → M → Prop
  | zero {p : M} (hp : IP p) (hnot : ¬ MS q p) : IsProjDiv q p 0 p
  | succ (c r : M) {p rem : M} {k : ℕ} (hc : IP c) (hr : IP r) (hcr : c * r = 0)
      (hsum : c + r = p) (heq : ME q c) (hd : IsProjDiv q r k rem) : IsProjDiv q p (k + 1) rem

private lemma div_props {q p rem : M} {k : ℕ} : IsProjDiv q p k rem →
    IP p ∧ IP rem ∧ ProjLe rem p ∧ ¬ MS q rem
  | .zero hp hnot => ⟨hp, hp, pR hp, hnot⟩
  | .succ _ _ hc hr hcr hsum _ hd =>
    let ih := div_props hd
    ⟨hsum ▸ hc.add hr hcr, ih.2.1, ih.2.2.1.trans (hsum ▸ lAr hc hr hcr), ih.2.2.2⟩

private lemma div_fin (hM : IC M) {q p rem : M} {k : ℕ} (hq : IF q) (hrem : IF rem) :
    IsProjDiv q p k rem → IF p
  | .zero _ _ => hrem
  | .succ _ _ hc _ hcr hsum heq hd =>
    hsum ▸ fin_add hM (fin_of_eq hq hc heq) (div_fin hM hq hrem hd) hcr

private lemma div_le (hM : IC M) {q : M} (hq : IP q) : ∀ {k₂ k₁ : ℕ} {p p' rem₁ rem₂ : M},
    IF p → IP p' → ME p p' → IsProjDiv q p k₁ rem₁ → IsProjDiv q p' k₂ rem₂ → k₁ ≤ k₂
  | _, 0, _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | 0, _ + 1, _, _, _, _, hp, _, hpp', .succ _ _ hc _ hcr hsum heq _, .zero hp' hnot => absurd
      ((toS heq hc).trans hq hc (((hsum ▸ lAl hc hcr).murrayVonNeumannSubequiv hc).trans hc hp.1
      (toS hpp' hp'))) hnot
  | _ + 1, _ + 1, p, p', _, _, hp, hp', hpp', .succ c₁ r₁ hc₁ hr₁ hcr₁ hsum₁ heq₁ hd₁,
      .succ c₂ r₂ hc₂ hr₂ hcr₂ hsum₂ heq₂ hd₂ =>
    Nat.succ_le_succ <| div_le hM hq (fin_of_le hp hr₁ (hsum₁ ▸ lAr hc₁ hr₁ hcr₁)) hr₂
      ((show p - c₁ = r₁ by rw [← hsum₁, add_sub_cancel_left]) ▸ (show p' - c₂ = r₂ by
      rw [← hsum₂, add_sub_cancel_left]) ▸ murrayVonNeumannEquiv_sub_of_isFiniteProjection hM hp
      hp' hc₁ hc₂ (hsum₁ ▸ lAl hc₁ hcr₁) (hsum₂ ▸ lAl hc₂ hcr₂) hpp'
      (heq₁.symm.trans hc₁ hq hc₂ heq₂)) hd₁ hd₂

private lemma div_eq (hM : IC M) {q p p' rem₁ rem₂ : M} {k₁ k₂ : ℕ} (hq : IP q) (hp : IF p)
    (hp' : IP p') (hpp' : ME p p') (hd₁ : IsProjDiv q p k₁ rem₁) (hd₂ : IsProjDiv q p' k₂ rem₂) :
    k₁ = k₂ := le_antisymm (div_le hM hq hp hp' hpp' hd₁ hd₂)
  (div_le hM hq (fin_of_eq hp hp' hpp') hp.1 hpp'.symm hd₂ hd₁)

private lemma orth_seq {q p : M} (hp : IP p) (hnot_div : ¬ ∃ k rem, IsProjDiv q p k rem) :
    ∃ d : ℕ → M, (∀ n, IP (d n) ∧ ProjLe (d n) p ∧ ME q (d n)) ∧
      ∀ i j, i ≠ j → d i * d j = 0 := by classical
  let Bad (x : M) := IP x ∧ ProjLe x p ∧ ¬ ∃ k rem, IsProjDiv q x k rem
  have hsub {x : M} (hx : Bad x) : MS q x := of_not_not fun hn ↦ hx.2.2 ⟨0, _, .zero hx.1 hn⟩
  let step : {x : M // Bad x} → {x : M // Bad x} := fun ⟨x, hx⟩ ↦ let hs := hsub hx
    let hsp := hs.isStarProjection_subproj; ⟨x - hs.subproj, subP hs.projLe_subproj hsp hx.1,
      (sLeS hx.1 hs.projLe_subproj).trans hx.2.1, fun ⟨k, rem, hd⟩ ↦ hx.2.2 ⟨k + 1, rem,
      .succ hs.subproj (x - hs.subproj) hsp (subP hs.projLe_subproj hsp hx.1)
      (hs.projLe_subproj.mul_sub hsp) (add_sub_cancel _ _) hs.murrayVonNeumannEquiv_subproj hd⟩⟩
  let seq n : {x : M // Bad x} := step^[n] ⟨p, hp, pR hp, hnot_div⟩; let hs n := hsub (seq n).2
  let d n := (hs n).subproj; have hsucc n : (seq (n + 1)).1 = (seq n).1 - d n := by
    change (step^[n + 1] ⟨p, hp, pR hp, hnot_div⟩).1 = _; rw [Function.iterate_succ_apply']
  have hr_anti {i j : ℕ} (hij : i ≤ j) : ProjLe (seq j).1 (seq i).1 :=
    Nat.leRec (pR (seq i).2.1) (fun {m} _ ih ↦ (hsucc m ▸ sLeS (seq m).2.1
      (hs m).projLe_subproj).trans ih) hij
  have hlt {i j : ℕ} (hij : i < j) : d i * d j = 0 := oLe (hs j).isStarProjection_subproj
    (subP (hs i).projLe_subproj (hs i).isStarProjection_subproj (seq i).2.1)
    (pR (hs i).isStarProjection_subproj) (hsucc i ▸ (hs j).projLe_subproj.trans (hr_anti
    (Nat.succ_le_of_lt hij))) ((hs i).projLe_subproj.mul_sub (hs i).isStarProjection_subproj)
  exact ⟨d, fun n ↦ ⟨(hs n).isStarProjection_subproj, (hs n).projLe_subproj.trans (seq n).2.2.1,
    (hs n).murrayVonNeumannEquiv_subproj⟩, fun i j hij ↦ (lt_trichotomy i j).elim hlt fun h ↦
    h.elim (fun he ↦ absurd he hij) fun hgt ↦ oSym (hs j).isStarProjection_subproj
    (hs i).isStarProjection_subproj (hlt hgt)⟩

private noncomputable def projMult (q p : M) : ℕ :=
  let _ := Classical.propDecidable; if h : ∃ k rem, IsProjDiv q p k rem then h.choose else 0

private lemma remMult {q p : M} (hp : IF p) (hq : IP q) (hq0 : q ≠ 0) :
    ∃ rem, IsProjDiv q p (projMult q p) rem := by
  have hex : ∃ k rem, IsProjDiv q p k rem := by
    by_contra hnot; obtain ⟨d, hd, hd_orth⟩ := orth_seq hp.1 hnot; have hS₀_fin := fin_of_le hp
      (pS d) (sLe (fun n ↦ (hd n).1) hp.1 fun n ↦ (hd n).2.1); obtain ⟨hd0_orth, hS₀_eq⟩ :=
      projSupFamily_head_add_tail (fun n ↦ (hd n).1) hd_orth; have hS₁_p := pS (d <| · + 1)
    have hS₁_eq : projSupFamily (d <| · + 1) = projSupFamily d := hS₀_fin.eq_of_projLe_of_equiv
      hS₁_p (hS₀_eq ▸ lAr (hd 0).1 hS₁_p hd0_orth) (murrayVonNeumannEquiv_projSupFamily
      (fun n ↦ (hd n).1) (fun n ↦ (hd (n + 1)).1) hd_orth (fun i j hij ↦ hd_orth (i + 1)
      (j + 1) (by omega)) fun n ↦ (hd n).2.2.symm.trans (hd n).1 hq (hd (n + 1)).1
      (hd (n + 1)).2.2); rw [hS₁_eq] at hS₀_eq
    have hd0 : d 0 = 0 := by simpa using congrArg (· - projSupFamily d) hS₀_eq.symm
    exact hq0 ((murrayVonNeumannEquiv_zero_right_iff hq).mp (hd0 ▸ (hd 0).2.2))
  exact ⟨_, (congrArg (fun k ↦ IsProjDiv q p k hex.choose_spec.choose) (dite_eq_left_of_eq_true
    (eq_true hex) : projMult q p = hex.choose)).mpr hex.choose_spec.choose_spec⟩

private lemma mult_eq_div (hM : IC M) {q p rem : M} {k : ℕ} (hp : IF p) (hq : IP q) (hq0 : q ≠ 0)
    (hd : IsProjDiv q p k rem) : projMult q p = k :=
  div_eq hM hq hp hp.1 (eqR hp.1) (remMult hp hq hq0).choose_spec hd

private lemma div_prepend {q p₁ p₂ r₁ rem : M} {k₁ m : ℕ} (hp₂ : IP p₂)
    (hd₁ : IsProjDiv q p₁ k₁ r₁) (hp₁₂ : p₁ * p₂ = 0) (hd : IsProjDiv q (r₁ + p₂) m rem) :
    IsProjDiv q (p₁ + p₂) (k₁ + m) rem := by induction hd₁ with
  | zero => simpa using hd
  | succ c r hc hr hcr hsum heq _ ih =>
    have hrp₂ := oLe hp₂ hp₂ (hsum ▸ lAr hc hr hcr) (pR hp₂) hp₁₂
    simpa [Nat.succ_add] using IsProjDiv.succ c (r + p₂) hc (hr.add hp₂ hrp₂) (by
      rw [mul_add, hcr, oLe hp₂ hp₂ (hsum ▸ lAl hc hcr) (pR hp₂) hp₁₂, add_zero])
      (by rw [← add_assoc, hsum]) heq (ih hrp₂ hd)

private lemma two_copies {q x rem : M} {m : ℕ} (hdm : IsProjDiv q x m rem) (hm2 : ¬ m ≤ 1) :
    ∃ c₀ c₁ : M, IP c₀ ∧ IP c₁ ∧ c₀ * c₁ = 0 ∧ ProjLe c₀ x ∧ ProjLe c₁ x ∧ ME q c₀ ∧
    ME q c₁ := let ⟨n, hn⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩; match hn ▸ hdm with
  | .succ c₀ mid hc₀ hmid hc₀_mid hs₀ hqc₀ (.succ c₁ _ hc₁ _ hc₁t hs₁ hqc₁ _) =>
    ⟨c₀, c₁, hc₀, hc₁, oLe hc₁ hmid (pR hc₀) (hs₁ ▸ lAl hc₁ hc₁t) hc₀_mid,
      hs₀ ▸ lAl hc₀ hc₀_mid, (hs₁ ▸ lAl hc₁ hc₁t).trans (hs₀ ▸ lAr hc₀ hmid hc₀_mid),
      hqc₀, hqc₁⟩

private lemma mult_add_bds (hM : IC M) {q p₁ p₂ : M} (hp₁ : IF p₁) (hp₂ : IF p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hq : IP q) (hq0 : q ≠ 0) : projMult q p₁ + projMult q p₂ ≤ projMult q
    (p₁ + p₂) ∧ projMult q (p₁ + p₂) ≤ projMult q p₁ + projMult q p₂ + 1 := by
  obtain ⟨r₁, hd₁⟩ := remMult hp₁ hq hq0; obtain ⟨r₂, hd₂⟩ := remMult hp₂ hq hq0
  obtain ⟨_, hr₁, hr₁_p₁, hnot₁⟩ := div_props hd₁; obtain ⟨_, hr₂, hr₂_p₂, hnot₂⟩ := div_props hd₂
  have hr₁₂ := oLe hr₂ hp₂.1 hr₁_p₁ hr₂_p₂ hp₁₂; have hr_fin := fin_add hM (fin_of_le hp₁ hr₁
    hr₁_p₁) (fin_of_le hp₂ hr₂ hr₂_p₂) hr₁₂; obtain ⟨rem, hdm⟩ := remMult hr_fin hq hq0
  set m := projMult q (r₁ + r₂); have hstep₂ := div_prepend hr₁ hd₂ (oSym hr₁ hp₂.1 (oLe hp₂.1
    hp₂.1 hr₁_p₁ (pR hp₂.1) hp₁₂)) (add_comm r₁ r₂ ▸ hdm); rw [add_comm p₂ r₁] at hstep₂
  have heq_m := mult_eq_div hM (fin_add hM hp₁ hp₂ hp₁₂) hq hq0
    (div_prepend hp₂.1 hd₁ hp₁₂ hstep₂); have hm_le : m ≤ 1 := by
    by_contra hm2; obtain ⟨c₀, c₁, hc₀, hc₁, hc₀₁, hc₀_r, hc₁_r, hqc₀, hqc₁⟩ := two_copies hdm hm2
    obtain ⟨d₀, hd₀, hd₀c₀, hr₁_d₀⟩ := ((subOr hM hr₁ hq).resolve_right hnot₁).trans hr₁ hq
      (toS hqc₀ hc₀); obtain ⟨d₁, hd₁', hd₁c₁, hr₂_d₁⟩ := ((subOr hM hr₂ hq).resolve_right
      hnot₂).trans hr₂ hq (toS hqc₁ hc₁); have hd₀₁ := oLe hd₁' hc₁ hd₀c₀ hd₁c₁ hc₀₁
    have hd_eq := hr_fin.eq_of_projLe_of_equiv (hd₀.add hd₁' hd₀₁) (addL (hd₀c₀.trans hc₀_r)
      (hd₁c₁.trans hc₁_r)) (hr₁_d₀.add hr₁ hr₂ hd₀ hd₁' hr₁₂ hd₀₁ hr₂_d₁)
    have hd₀_eq : d₀ = c₀ := by have hm := congrArg (· * c₀) hd_eq; rwa [add_mul, hd₀c₀.mul_eq,
      oLe hc₀ hc₀ hd₁c₁ (pR hc₀) (oSym hc₀ hc₁ hc₀₁), add_zero, hc₀_r.mul_eq_right hc₀
      hr_fin.1] at hm
    exact hnot₁ (toS (hqc₀.trans hq hc₀ hr₁ (hd₀_eq ▸ hr₁_d₀).symm) hr₁)
  omega

private lemma div_double {a b p r rem : M} {k m : ℕ} (ha : IP a) (hb : IP b) (hab : a * b = 0)
    (heq_ab : ME a b) (hd : IsProjDiv (a + b) p k r) (hdr : IsProjDiv a r m rem) :
    IsProjDiv a p (2 * k + m) rem := by induction hd with
  | zero => simpa using hdr
  | @succ c r' _ _ k' hc hr' hcr hsum heq _ ih =>
    obtain ⟨w, _, hw_i, hw_f, hw_r⟩ := eqW (ha.add hb hab) hc heq; have ha_w : ProjLe a
      (star w * w) := hw_i ▸ lAl ha hab; have hb_w : ProjLe b (star w * w) := hw_i ▸ lAr ha hb hab
    let c₀ := w * a * star w; let c₁ := w * b * star w; have hc₀ := pCj ha ha_w
    have hc₁ := pCj hb hb_w; have hc₀₁ : c₀ * c₁ = 0 := by
      rw [conj_mul_conj_of_projLe ha_w, hab, mul_zero, zero_mul]
    have hc_sum : c₀ + c₁ = c := by simp only [c₀, c₁, ← add_mul, ← mul_add, hw_r, hw_f]
    have hc₁r' := oLe hr' hr' (hc_sum ▸ lAr hc₀ hc₁ hc₀₁) (pR hr') hcr
    have hc₀_rest : c₀ * (c₁ + r') = 0 := by
      rw [mul_add, hc₀₁, zero_add]; exact oLe hr' hr' (hc_sum ▸ lAl hc₀ hc₀₁) (pR hr') hcr
    exact (show 2 * (k' + 1) + m = (2 * k' + m) + 1 + 1 by omega) ▸
      IsProjDiv.succ c₀ (c₁ + r') hc₀ (hc₁.add hr' hc₁r') hc₀_rest (by
      rw [← add_assoc, hc_sum, hsum]) (eqCj ha ha_w) (IsProjDiv.succ c₁ r' hc₁ hr' hc₁r' rfl
      (heq_ab.trans ha hb hc₁ (eqCj hb hb_w)) (ih hdr))

private noncomputable def dSeq (hM : IC M) (hdiff : ID M) {e₀ : M} (he₀ : IF e₀) :
    ℕ → {q : M // IP q}
  | 0 => ⟨e₀, he₀.1⟩
  | n + 1 => let s := exists_orth_equiv_add_eq_of_isDiffuse hM hdiff (dSeq hM hdiff he₀ n).2
    ⟨s.choose, s.choose_spec.choose_spec.1⟩

private noncomputable abbrev dElt (hM : IC M) (hdiff : ID M) {e₀ : M} (he₀ : IF e₀) (n : ℕ) :=
  (dSeq hM hdiff he₀ n).1

private lemma dSeq_step (hM : IC M) (hdiff : ID M) {e₀ : M} (he₀ : IF e₀) n : ∃ b : M, IP b ∧
    dElt hM hdiff he₀ (n + 1) * b = 0 ∧ dElt hM hdiff he₀ (n + 1) + b = dElt hM hdiff he₀ n ∧
    ME (dElt hM hdiff he₀ (n + 1)) b :=
  let s := exists_orth_equiv_add_eq_of_isDiffuse hM hdiff (dSeq hM hdiff he₀ n).2
  let t := s.choose_spec.choose_spec
  ⟨s.choose_spec.choose, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩

private lemma dSeq_ne (hM : IC M) (hdiff : ID M) {e₀ : M} (he₀ : IF e₀) (he₀0 : e₀ ≠ 0) :
    ∀ n, dElt hM hdiff he₀ n ≠ 0
  | 0 => he₀0
  | n + 1 => fun h0 ↦ dSeq_ne hM hdiff he₀ he₀0 n <|
    let ⟨b, hb, _, hsum, heq⟩ := dSeq_step hM hdiff he₀ n
    by simpa [h0, (murrayVonNeumannEquiv_zero_left_iff hb).mp (h0 ▸ heq)] using hsum.symm

private lemma dSeq_anchor (hM : IC M) (hdiff : ID M) {e₀ : M} (he₀ : IF e₀) (he₀0 : e₀ ≠ 0) :
    ∀ n, IsProjDiv (dElt hM hdiff he₀ n) e₀ (2 ^ n) 0
  | 0 => .succ e₀ 0 he₀.1 (.zero M) (mul_zero e₀) (add_zero e₀) (eqR he₀.1)
      (.zero (.zero M) fun h ↦ he₀0 ((s0r he₀.1).mp h))
  | n + 1 =>
    let ⟨b, hb, hob, hsumb, heqb⟩ := dSeq_step hM hdiff he₀ n
    have he1_p := (dSeq hM hdiff he₀ (n + 1)).2
    by simpa [pow_succ'] using div_double he1_p hb hob heqb (hsumb ▸ dSeq_anchor hM hdiff he₀
      he₀0 n) (.zero (.zero M) fun h ↦ dSeq_ne hM hdiff he₀ he₀0 (n + 1) ((s0r he1_p).mp h))

private lemma dMult_bds (hM : IC M) (hdiff : ID M) {e₀ : M} (he₀ : IF e₀) (he₀0 : e₀ ≠ 0)
    {p : M} (hp : IF p) n : 2 * projMult (dElt hM hdiff he₀ n) p ≤ projMult (dElt hM hdiff he₀
    (n + 1)) p ∧ projMult (dElt hM hdiff he₀ (n + 1)) p ≤ 2 * projMult (dElt hM hdiff he₀ n) p +
    1 := by
  let e := dElt hM hdiff he₀; have he_p k : IP (e k) := (dSeq hM hdiff he₀ k).2
  have he_ne k : e k ≠ 0 := dSeq_ne hM hdiff he₀ he₀0 k; obtain ⟨r, hd⟩ := remMult hp (he_p n)
    (he_ne n); obtain ⟨_, hr, hr_p, hnot⟩ := div_props hd; obtain ⟨rem, hdm⟩ := remMult
    (fin_of_le hp hr hr_p) (he_p (n + 1)) (he_ne (n + 1)); obtain ⟨b, hb, hob, hsumb, heqb⟩ :=
    dSeq_step hM hdiff he₀ n
  have heq_m := mult_eq_div hM hp (he_p (n + 1)) (he_ne (n + 1)) (div_double (he_p (n + 1)) hb hob
    heqb (show IsProjDiv (e (n + 1) + b) p (projMult (e n) p) r from hsumb ▸ hd) hdm)
  have hm_le : projMult (e (n + 1)) r ≤ 1 := by
    by_contra hm2; obtain ⟨c₀, c₁, hc₀, hc₁, hc₀₁, hc₀_r, hc₁_r, hec₀, hec₁⟩ := two_copies hdm hm2
    have hsub_c : MS (e n) (c₀ + c₁) := ⟨c₀ + c₁, hc₀.add hc₁ hc₀₁, pR (hc₀.add hc₁ hc₀₁), by
      dsimp [e]; rw [← hsumb]; exact hec₀.add (he_p (n + 1)) hb hc₀ hc₁ hob hc₀₁
        (heqb.symm.trans hb (he_p (n + 1)) hc₁ hec₁)⟩
    exact hnot (hsub_c.trans (he_p n) (hc₀.add hc₁ hc₀₁)
      ((addL hc₀_r hc₁_r).murrayVonNeumannSubequiv (hc₀.add hc₁ hc₀₁)))
  exact ⟨by change 2 * projMult (e n) p ≤ projMult (e (n + 1)) p; omega,
    by change projMult (e (n + 1)) p ≤ 2 * projMult (e n) p + 1; omega⟩

/-- Intrinsic $[0, \infty]$-valued dimension function normalized at a finite projection $e_0$. -/
noncomputable def dyadicDimension (hM : IsProjectionCentral M) (hdiff : IsDiffuse M) {e₀ : M}
    (he₀ : IsFiniteProjection e₀) (p : M) : ℝ≥0∞ := let _ := Classical.propDecidable
  if ¬ IsStarProjection p then 0 else if IsFiniteProjection p then
    ⨆ n : ℕ, (projMult (dElt hM hdiff he₀ n) p : ℝ≥0∞) / 2 ^ n else ⊤

/-- Non-projections evaluate to $0$ under `dyadicDimension`. -/
theorem dyadicDimension_of_not_isStarProjection (hM : IsProjectionCentral M) (hdiff : IsDiffuse M)
    {e₀ : M} (he₀ : IsFiniteProjection e₀) {p : M} (hp : ¬ IsStarProjection p) :
    dyadicDimension hM hdiff he₀ p = 0 := by simp [dyadicDimension, hp]

/-- Murray–von Neumann infinite projections evaluate to $\infty$ under `dyadicDimension`. -/
theorem dyadicDimension_of_isInfiniteProjection (hM : IsProjectionCentral M) (hdiff : IsDiffuse M)
    {e₀ : M} (he₀ : IsFiniteProjection e₀) {p : M} (hp : IsInfiniteProjection p) :
    dyadicDimension hM hdiff he₀ p = ⊤ :=
  by simp [dyadicDimension, hp.isStarProjection, hp.not_isFiniteProjection]

private lemma dApprox_mono (hM : IC M) (hdiff : ID M) {e₀ : M} (he₀ : IF e₀) (he₀0 : e₀ ≠ 0)
    {p : M} (hp : IF p) : Monotone fun n ↦ (projMult (dElt hM hdiff he₀ n) p : ℝ≥0∞) / 2 ^ n :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [pow_succ', ← ENNReal.mul_div_mul_left _ _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) nTop,
      ← Nat.cast_ofNat, ← Nat.cast_mul]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (dMult_bds hM hdiff he₀ he₀0 hp n).1) _

private lemma tendsto_inv2 : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ n) Filter.atTop (𝓝 0) :=
  ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr (by norm_num))

/-- A $*$-projection has finite `dyadicDimension` if and only if it is finite. -/
theorem dyadicDimension_lt_top_iff (hM : IsProjectionCentral M) (hdiff : IsDiffuse M) {e₀ : M}
    (he₀ : IsFiniteProjection e₀) (he₀0 : e₀ ≠ 0) {p : M} (hp : IsStarProjection p) :
    dyadicDimension hM hdiff he₀ p < ⊤ ↔ IsFiniteProjection p := by
  refine ⟨fun hlt ↦ of_not_not fun hinf ↦ lt_irrefl _ (dyadicDimension_of_isInfiniteProjection hM
    hdiff he₀ ⟨hp, hinf⟩ ▸ hlt), fun hp_fin ↦ (?_ : dyadicDimension hM hdiff he₀ p ≤
    ((projMult (dElt hM hdiff he₀ 0) p + 1 : ℕ) : ℝ≥0∞)).trans_lt (ENNReal.natCast_lt_top _)⟩
  have hbound (n : ℕ) : projMult (dElt hM hdiff he₀ n) p + 1 ≤
      2 ^ n * (projMult (dElt hM hdiff he₀ 0) p + 1) := by induction n with
    | zero => simp
    | succ n ih =>
      have hs := (dMult_bds hM hdiff he₀ he₀0 hp_fin n).2; rw [pow_succ', mul_assoc]; omega
  simp only [dyadicDimension, hp, not_true_eq_false, ↓reduceIte, hp_fin]
  exact iSup_le fun n ↦ ENNReal.div_le_of_le_mul'
    (by exact_mod_cast (Nat.le_succ _).trans (hbound n))

/-- Normalization of `dyadicDimension` at the finite anchor projection: $D(e_0) = 1$. -/
theorem dyadicDimension_anchor (hM : IsProjectionCentral M) (hdiff : IsDiffuse M) {e₀ : M}
    (he₀ : IsFiniteProjection e₀) (he₀0 : e₀ ≠ 0) : dyadicDimension hM hdiff he₀ e₀ = 1 := by
  simp only [dyadicDimension, he₀.1, not_true_eq_false, ↓reduceIte, he₀, show ∀ n,
    (projMult (dElt hM hdiff he₀ n) e₀ : ℝ≥0∞) / 2 ^ n = 1 from fun n ↦ by
    rw [mult_eq_div hM he₀ (dSeq hM hdiff he₀ n).2 (dSeq_ne hM hdiff he₀ he₀0 n)
      (dSeq_anchor hM hdiff he₀ he₀0 n), Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.div_self (pow_ne_zero n (by norm_num)) (ENNReal.pow_ne_top nTop)], iSup_const]

private lemma le_mult_div (hM : IC M) {q p x rem : M} {k : ℕ} (hp : IP p) (hp0 : p ≠ 0)
    (hq : IP q) (hpq : MS p q) (hx : IF x) : IsProjDiv q x k rem → k ≤ projMult p x
  | .zero _ _ => Nat.zero_le _
  | .succ c r hc hr hcr hsum heq hd => by
    have hc_fin := fin_of_le hx hc (hsum ▸ lAl hc hcr); have hr_fin := fin_of_le hx hr
      (hsum ▸ lAr hc hr hcr); have h1 : 1 ≤ projMult p c := by
      by_contra h0; obtain ⟨_, hdiv⟩ := remMult hc_fin hp hp0
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fun hlt ↦ h0 hlt)] at hdiv
      rcases hdiv with ⟨_, hnot⟩; exact hnot (hpq.trans hp hq (toS heq hc))
    have hb := (mult_add_bds hM hc_fin hr_fin hcr hp hp0).1
    have hih := le_mult_div hM hp hp0 hq hpq hr_fin hd; rw [← hsum]; omega

/-- `dyadicDimension` is a $[0, \infty]$-valued Murray–von Neumann dimension function on $M$. -/
theorem isDimensionFunction_dyadicDimension (hM : IsProjectionCentral M) (hdiff : IsDiffuse M)
    {e₀ : M} (he₀ : IsFiniteProjection e₀) (he₀0 : e₀ ≠ 0) :
    IsDimensionFunction (dyadicDimension hM hdiff he₀) := by
  let e := dElt hM hdiff he₀; have he_p n : IP (e n) := (dSeq hM hdiff he₀ n).2
  have he_ne n : e n ≠ 0 := dSeq_ne hM hdiff he₀ he₀0 n; have hdInf {x : M} (hx : IP x)
    (hxf : ¬ IF x) := dyadicDimension_of_isInfiniteProjection hM hdiff he₀ ⟨hx, hxf⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dyadicDimension, IsStarProjection.zero, isFiniteProjection_zero, e, fun n ↦
      mult_eq_div hM isFiniteProjection_zero (he_p n) (he_ne n) (.zero (.zero M) fun h ↦
      he_ne n ((s0r (he_p n)).mp h))]
  · intro p hp hp0; by_cases hp_fin : IsFiniteProjection p
    · let N := projMult p e₀ + 1; have hpos_N : 1 ≤ projMult (e N) p := by
        by_contra h0; obtain ⟨_, hdiv⟩ := remMult hp_fin (he_p N) (he_ne N)
        rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fun hlt ↦ h0 hlt)] at hdiv
        rcases hdiv with ⟨_, hnot⟩; have h2N := le_mult_div hM hp hp0 (he_p N) ((subOr hM (he_p N)
          hp).resolve_left hnot) he₀ (dSeq_anchor hM hdiff he₀ he₀0 N)
        exact absurd (h2N.trans_lt (Nat.lt_succ_self _)) (not_lt.mpr N.lt_two_pow_self.le)
      simp only [dyadicDimension, hp, not_true_eq_false, ↓reduceIte, hp_fin]
      exact (ENNReal.div_pos (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.pow_ne_top nTop)).trans_le
        (le_iSup (fun n ↦ (projMult (e n) p : ℝ≥0∞) / 2 ^ n) N)
    · rw [hdInf hp hp_fin]; exact ENNReal.zero_lt_top
  · intro p q hp hq hpq; by_cases hp_fin : IsFiniteProjection p
    · by_cases hq_fin : IsFiniteProjection q
      · have hpq_fin := fin_add hM hp_fin hq_fin hpq; have htp := tendsto_atTop_iSup (dApprox_mono
          hM hdiff he₀ he₀0 hp_fin); have htq := tendsto_atTop_iSup (dApprox_mono hM hdiff he₀
          he₀0 hq_fin); have htpq := tendsto_atTop_iSup (dApprox_mono hM hdiff he₀ he₀0 hpq_fin)
        simp only [dyadicDimension, hp, hq, hp.add hq hpq, not_true_eq_false, ↓reduceIte, hp_fin,
          hq_fin, hpq_fin]
        exact le_antisymm (le_of_tendsto_of_tendsto htpq
          (by simpa using (htp.add htq).add tendsto_inv2) (.of_forall fun n ↦
          (ENNReal.div_le_div_right (show (projMult (e n) (p + q) : ℝ≥0∞) ≤ (projMult (e n) p :
          ℝ≥0∞) + (projMult (e n) q : ℝ≥0∞) + 1 by exact_mod_cast (mult_add_bds hM hp_fin hq_fin
          hpq (he_p n) (he_ne n)).2) _).trans_eq (by rw [ENNReal.add_div, ENNReal.add_div,
          one_div, ENNReal.inv_pow]))) (le_of_tendsto_of_tendsto (htp.add htq) htpq
          (.of_forall fun n ↦ by dsimp only; rw [← ENNReal.add_div]; exact
            ENNReal.div_le_div_right (by exact_mod_cast (mult_add_bds hM hp_fin hq_fin hpq
              (he_p n) (he_ne n)).1) _))
      · rw [hdInf (hp.add hq hpq) (fun hf ↦ hq_fin (fin_of_le hf hq (lAr hp hq hpq))),
          hdInf hq hq_fin, add_top]
    · rw [hdInf (hp.add hq hpq) (fun hf ↦ hp_fin (fin_of_le hf hp (lAl hp hpq))),
        hdInf hp hp_fin, top_add]
  · intro p q hp hq hpq_eq; by_cases hp_fin : IsFiniteProjection p
    · have hq_fin := fin_of_eq hp_fin hq hpq_eq; simp only [dyadicDimension, hp, hq,
        not_true_eq_false, ↓reduceIte, hp_fin, hq_fin]; refine iSup_congr fun n ↦ ?_
      obtain ⟨_, hd₁⟩ := remMult hp_fin (he_p n) (he_ne n); obtain ⟨_, hd₂⟩ := remMult hq_fin
        (he_p n) (he_ne n); rw [div_eq hM (he_p n) hp_fin hq hpq_eq hd₁ hd₂]
    · rw [hdInf hp hp_fin, hdInf hq fun hqf ↦ hp_fin (fin_of_eq hqf hp hpq_eq.symm)]

/-- Every $r \in [0, 1]$ is realized by $q \le_{\mathrm{proj}} e_0$ under `dyadicDimension`. -/
theorem exists_projLe_dyadicDimension_eq (hM : IsProjectionCentral M) (hdiff : IsDiffuse M)
    {e₀ : M} (he₀ : IsFiniteProjection e₀) (he₀0 : e₀ ≠ 0) {r : ℝ≥0∞} (hr : r ≤ 1) : ∃ q : M,
    IsStarProjection q ∧ ProjLe q e₀ ∧ dyadicDimension hM hdiff he₀ q = r := by classical
  let D := dyadicDimension hM hdiff he₀
  have hD : IsDimensionFunction D := isDimensionFunction_dyadicDimension hM hdiff he₀ he₀0
  have hDe₀ : D e₀ = 1 := dyadicDimension_anchor hM hdiff he₀ he₀0
  let Inv (n : ℕ) (ab : M × M) := IP ab.1 ∧ IP ab.2 ∧ ProjLe ab.1 ab.2 ∧ ProjLe ab.2 e₀ ∧
    D ab.1 ≤ r ∧ r ≤ D ab.2 ∧ D ab.2 = D ab.1 + (2⁻¹ : ℝ≥0∞) ^ n
  let next {n : ℕ} {ab : M × M} (hi : Inv n ab) :
      {cd : M × M // Inv (n + 1) cd ∧ ProjLe ab.1 cd.1 ∧ ProjLe cd.2 ab.2} := by
    let hG := subP hi.2.2.1 hi.1 hi.2.1; let sp := exists_orth_equiv_add_eq_of_isDiffuse hM hdiff
      hG; let L := sp.choose; refine ⟨if D (ab.1 + L) ≤ r then (ab.1 + L, ab.2) else (ab.1, ab.1 +
      L), ?_⟩; obtain ⟨hA, hB, hAB, hBe₀, hAr, hrB, hgap⟩ := hi; obtain ⟨R, hL, hR, hLR, hLR_G,
      heqLR⟩ := sp.choose_spec; have hL' : IP L := hL
    have hAL_sub : ProjLe L (ab.2 - ab.1) := hLR_G ▸ lAl hL' hLR
    have hAL : ab.1 * L = 0 := oLe hL' hG (pR hA) hAL_sub (hAB.mul_sub hA)
    have hDA_top : D ab.1 ≠ ⊤ := ((hD.mono_of_projLe he₀.1 hA (hAB.trans hBe₀)).trans_lt
      (show D e₀ < ⊤ by rw [hDe₀]; exact ENNReal.one_lt_top)).ne
    have hDG := (ENNReal.add_right_inj hDA_top).mp <| (hD.apply_eq_add_sub hB hA hAB).symm.trans
      hgap; have hDL : D L = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := (ENNReal.mul_right_inj
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) nTop).mp <| by
        rw [two_mul]; nth_rw 2 [hD.congr_of_murrayVonNeumannEquiv hL' hR heqLR]
        rw [← hD.map_add_of_mul_eq_zero hL' hR hLR, hLR_G, hDG, pow_succ', ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) nTop, one_mul]
    have hmid_B := addL hAB (hAL_sub.trans (sLeS hB hAB)); have hDmid : D (ab.1 + L) = D ab.1 +
      (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by rw [hD.map_add_of_mul_eq_zero hA hL' hAL, hDL]
    split_ifs with hle
    · refine ⟨⟨hA.add hL' hAL, hB, hmid_B, hBe₀, hle, hrB, ?_⟩, lAl hA hAL, pR hB⟩
      rw [hgap, hDmid, add_assoc, pow_succ', ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel
        (by norm_num) nTop, one_mul]
    · exact ⟨⟨hA, hA.add hL' hAL, lAl hA hAL, hmid_B.trans hBe₀, hAr, le_of_not_ge hle, hDmid⟩,
        pR hA, hmid_B⟩
  let st : ∀ n : ℕ, {ab : M × M // Inv n ab} := Nat.rec ⟨(0, e₀), .zero M, he₀.1,
    projLe_zero_left e₀, pR he₀.1, hD.apply_zero.symm ▸ (by simp : (0 : ℝ≥0∞) ≤ r),
    hDe₀.symm ▸ hr, by simp [hD.apply_zero, hDe₀]⟩ fun _ s ↦ ⟨(next s.2).1, (next s.2).2.1⟩
  have hinv (n : ℕ) := (st n).2; have hAB_m {i j : ℕ} (hij : i ≤ j) : ProjLe (st i).1.1
      (st j).1.1 ∧ ProjLe (st j).1.2 (st i).1.2 :=
    Nat.leRec (⟨pR (hinv i).1, pR (hinv i).2.1⟩) (fun {m} _ ih ↦ ⟨ih.1.trans
      (next (st m).2).2.2.1, (next (st m).2).2.2.2.trans ih.2⟩) hij
  let Q := projSupFamily (fun n ↦ (st n).1.1); have hQ := pS (fun n ↦ (st n).1.1)
  have hQ_B (n : ℕ) : ProjLe Q (st n).1.2 := sLe (fun k ↦ (hinv k).1) (hinv n).2.1 fun k ↦
    (le_total k n).elim (fun h ↦ (hAB_m h).1.trans (hinv n).2.2.1) fun h ↦
    (hinv k).2.2.1.trans (hAB_m h).2
  have htB : Filter.Tendsto (fun n ↦ D (st n).1.2) Filter.atTop (𝓝 (⨆ n, D (st n).1.1)) := by
    have h := (tendsto_atTop_iSup fun _ _ hij ↦ hD.mono_of_projLe (hinv _).1 (hinv _).1
      (hAB_m hij).1).add tendsto_inv2; rw [add_zero] at h
    exact h.congr fun n ↦ (hinv n).2.2.2.2.2.2.symm
  exact ⟨Q, hQ, (hQ_B 0).trans (hinv 0).2.2.2.1, (le_antisymm (le_of_tendsto_of_tendsto
    tendsto_const_nhds htB (.of_forall fun n ↦ hD.mono_of_projLe (hinv n).2.1 hQ (hQ_B n)))
    (iSup_le fun n ↦ hD.mono_of_projLe hQ (hinv n).1 (leS _ (fun k ↦ (hinv k).1) n))).trans
    (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htB
      (.of_forall fun n ↦ (hinv n).2.2.2.2.2.1)) (iSup_le fun n ↦ (hinv n).2.2.2.2.1)).symm⟩

/-- Diffuse projection-central projection-finite algebras admit Type $\mathrm{II}_1$ dimension. -/
theorem exists_isTypeII1Factor_of_isProjectionFinite (hM : IsProjectionCentral M)
    (hdiff : IsDiffuse M) (hfin : IsProjectionFinite M) :
    ∃ D : M → ℝ≥0∞, IsTypeII1Factor M D :=
  let hD := isDimensionFunction_dyadicDimension hM hdiff hfin hM.one_ne_zero
  ⟨dyadicDimension hM hdiff hfin, hM, hdiff, hD, Set.ext fun x ↦ by
    rw [mem_dimensionRange_iff, mem_typeII1Range_iff]
    exact ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ dyadicDimension_anchor hM hdiff hfin hM.one_ne_zero ▸
      hD.apply_le_apply_one hp, fun hx ↦
      let ⟨q, hq, _, hDq⟩ := exists_projLe_dyadicDimension_eq hM hdiff hfin hM.one_ne_zero hx
      ⟨q, hq, hDq⟩⟩⟩

/-- Diffuse projection-central algebras with finite $p_0 \ne 0$ and infinite $q$ are Type II. -/
theorem exists_isTypeIIInftyFactor_of_isFiniteProjection (hM : IsProjectionCentral M)
    (hdiff : IsDiffuse M) {p₀ : M} (hp₀ : IsFiniteProjection p₀) (hp₀0 : p₀ ≠ 0)
    (hinf : ∃ q : M, IsInfiniteProjection q) :
    ∃ D : M → ℝ≥0∞, IsTypeIIInftyFactor M D ∧ D p₀ = 1 := by
  let D := dyadicDimension hM hdiff hp₀
  have hD : IsDimensionFunction D := isDimensionFunction_dyadicDimension hM hdiff hp₀ hp₀0
  have hDp₀ : D p₀ = 1 := dyadicDimension_anchor hM hdiff hp₀ hp₀0
  refine ⟨D, ⟨hM, hdiff, hD, Set.ext fun x ↦ ?_⟩, hDp₀⟩
  simp only [mem_dimensionRange_iff, mem_typeIIInftyRange, iff_true]; by_cases hx_top : x = ⊤
  · exact let ⟨q, hq⟩ := hinf; ⟨q, hq.isStarProjection, hx_top ▸
      dyadicDimension_of_isInfiniteProjection hM hdiff hp₀ hq⟩
  · have hnot_div1 : ¬ ∃ k rem, IsProjDiv p₀ (1 : M) k rem := fun ⟨_, rem, hd⟩ ↦ by
      obtain ⟨_, hrem, _, hnot_rem⟩ := div_props hd
      rcases (subOr hM hrem hp₀.1).resolve_right hnot_rem with ⟨c, hc, hcp₀, hrc⟩
      have h1_fin := div_fin hM hp₀ (fin_of_eq (fin_of_le hp₀ hc hcp₀) hrem hrc.symm) hd
      exact let ⟨q, hq⟩ := hinf; hq.not_isFiniteProjection
        (fin_of_le h1_fin hq.isStarProjection (projLe_one_right q))
    obtain ⟨f, hf, hf_orth⟩ := orth_seq (.one M) hnot_div1; let k := ⌊x.toReal⌋₊
    have hkx : (k : ℝ≥0∞) ≤ x := (ENNReal.ofReal_natCast k ▸ ENNReal.ofReal_le_ofReal
      (Nat.floor_le ENNReal.toReal_nonneg)).trans_eq (ENNReal.ofReal_toReal hx_top)
    have hδ1 : x - (k : ℝ≥0∞) ≤ 1 := tsub_le_iff_right.mpr <| by
      rw [← ENNReal.ofReal_toReal hx_top, ← ENNReal.ofReal_natCast, add_comm,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one]
      exact ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one x.toReal).le
    obtain ⟨q₀, hq₀, hq₀_p₀, hDq₀⟩ := exists_projLe_dyadicDimension_eq hM hdiff hp₀ hp₀0 hδ1
    obtain ⟨w, _, hw_i, hw_f, _⟩ := eqW hp₀.1 (hf k).1 (hf k).2.2
    let q_δ := w * q₀ * star w; have hq_δ := pCj hq₀ (hw_i ▸ hq₀_p₀)
    have hq_δ_fk : ProjLe q_δ (f k) := hw_f ▸ projLe_conj_mul_star_self (w := w) (r := q₀)
      (hw_i ▸ hp₀.1); let S := ∑ j ∈ Finset.range k, f j
    have hS := isStarProjection_finset_sum (Finset.range k) f (fun j _ ↦ (hf j).1) fun i _ j _ ↦
      hf_orth i j; have hS_qδ : S * q_δ = 0 := (Finset.sum_mul _ _ _).trans <|
      Finset.sum_eq_zero fun j hj ↦ oLe hq_δ (hf k).1 (pR (hf j).1) hq_δ_fk
      (hf_orth j k (Finset.mem_range.mp hj).ne)
    exact ⟨S + q_δ, hS.add hq_δ hS_qδ, by rw [hD.map_add_of_mul_eq_zero hS hq_δ hS_qδ,
      dimension_finset_sum hD (Finset.range k) f (fun j _ ↦ (hf j).1) fun i _ j _ ↦ hf_orth i j,
      Finset.sum_congr rfl fun j _ ↦ (hD.congr_of_murrayVonNeumannEquiv hp₀.1 (hf j).1
      (hf j).2.2).symm.trans hDp₀, ← hD.congr_of_murrayVonNeumannEquiv hq₀ hq_δ (eqCj hq₀ (hw_i ▸
      hq₀_p₀)), show D q₀ = x - (k : ℝ≥0∞) from hDq₀, Finset.sum_const, Finset.card_range,
      nsmul_one, add_tsub_cancel_of_le hkx]⟩

/-- Every concrete von Neumann algebra admitting a faithful tracial state is projection-finite. -/
theorem isProjectionFinite_of_isTracialState_isFaithful {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hfaith : τ.IsFaithful) : IsProjectionFinite M := ⟨.one M, fun q hq hq1 ⟨v, hv1, hv2⟩ ↦
  (sub_eq_zero.mp (hfaith (1 - q) (by rw [(subP hq1 hq (.one M)).isSelfAdjoint.star_eq,
    (subP hq1 hq (.one M)).isIdempotentElem.eq, map_sub, ← hv1, ← hv2,
    hτ.map_mul_comm (star v) v, sub_self]))).symm⟩

private lemma mem_span_one {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {N : VonNeumannAlgebra K} (htriv : ∀ Q : N, IsStarProjection Q → Q = 0 ∨
    Q = 1) (X : N) : X ∈ Submodule.span ℂ {(1 : N)} := by
  by_cases h1 : (1 : N) = 0
  · exact (by rw [← mul_one X, h1, mul_zero] : X = 0) ▸ Submodule.zero_mem _
  · let _ : Nontrivial N := ⟨0, 1, Ne.symm h1⟩
    have halg (c : ℝ) : algebraMap ℝ N c ∈ Submodule.span ℂ {(1 : N)} := by
      rw [IsScalarTower.algebraMap_apply ℝ ℂ N, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hpos {A : N} (hA : 0 ≤ A) : A ∈ Submodule.span ℂ {(1 : N)} := by
      obtain ⟨c, hcm⟩ : ∃ c, c ∈ spectrum ℝ A := (CStarAlgebra.norm_or_neg_norm_mem_spectrum A
        hA.isSelfAdjoint).elim (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨_, h⟩
      have hle {a b : ℝ} (ha : a ∈ spectrum ℝ A) (hb : b ∈ spectrum ℝ A) : a ≤ b := by
        by_contra hlt; have hm : (((a + b) / 2 : ℝ) : ℂ) • (1 : N) = algebraMap ℝ N ((a + b) / 2)
          := by rw [IsScalarTower.algebraMap_apply ℝ ℂ N, Algebra.algebraMap_eq_smul_one]; rfl
        rcases htriv _ (isStarProjection_spectralProjLe A hA ((a + b) / 2)) with h0 | h1p
        · have h := le_spectralProjGt_mul A hA ((a + b) / 2)
          rw [spectralProjGt_def, h0, sub_zero, one_mul, mul_one, hm] at h
          linarith [(algebraMap_le_iff_le_spectrum (a := A)).mp h b hb]
        · have h := spectralProjLe_mul_le A hA ((a + b) / 2); rw [h1p, one_mul, mul_one, hm] at h
          linarith [(le_algebraMap_iff_spectrum_le (a := A)).mp h a ha]
      exact (le_antisymm ((le_algebraMap_iff_spectrum_le (a := A)).mpr fun y hy ↦ hle hy hcm)
        ((algebraMap_le_iff_le_spectrum (a := A)).mpr fun y hy ↦ hle hcm hy) :
        A = algebraMap ℝ N c) ▸ halg c
    have hsa (B : selfAdjoint N) : (B : N) ∈ Submodule.span ℂ {(1 : N)} := by
      have h := Submodule.sub_mem _ (hpos <| (sub_neg_eq_add (B : N) _).symm ▸
        sub_nonneg.mpr B.2.neg_algebraMap_norm_le_self) (halg ‖(B : N)‖)
      rwa [add_sub_cancel_right] at h
    exact (realPart_add_I_smul_imaginaryPart X) ▸ Submodule.add_mem _ (hsa (realPart X))
      (Submodule.smul_mem _ _ (hsa (imaginaryPart X)))

private lemma corner_smul {p : M} (hp_min : IsMinimalProjection p) (x : M) :
    ∃ c : ℂ, p * x * p = c • p := by
  obtain ⟨_, hp, hmin⟩ := isMinimalProjection_iff.mp hp_min
  let N := cornerVonNeumannAlgebra M p.2 (cP hp); have htriv (Q : N) (hQ : IsStarProjection Q) :
      Q = 0 ∨ Q = 1 :=
    let E := cornerEmbed M p.2 (cP hp); have hEQ : IP (E Q) := ⟨show E Q * E Q = E Q by
      rw [← map_mul, hQ.isIdempotentElem.eq], by rw [IsSelfAdjoint, ← map_star,
      hQ.isSelfAdjoint.star_eq]⟩
    (hmin (E Q) hEQ (Subtype.ext (mul_liftCornerOp_eq (cP hp) Q.1).2)).imp (fun h0 ↦
      cornerEmbed_injective M p.2 (cP hp) (h0.trans (map_zero E).symm)) fun h1 ↦
      cornerEmbed_injective M p.2 (cP hp) (h1.trans (Subtype.ext (liftCornerOp_one (cP hp)).symm))
  let X : N := ⟨compressOp p.1 x.1, compressOp_mem_cornerVonNeumannAlgebra p.2 (cP hp) x.2⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (mem_span_one htriv X)
  exact ⟨c, Subtype.ext <| by
    have hl : liftCornerOp p.1 X.1 = liftCornerOp p.1 (c • (1 : cornerSubspace p.1 →L[ℂ] _)) :=
      congrArg (liftCornerOp p.1) (congrArg Subtype.val hc.symm)
    rwa [liftCornerOp_compressOp (cP hp), liftCornerOp_smul, liftCornerOp_one (cP hp)] at hl⟩

/-- Infinite-dimensional projection-central projection-finite von Neumann algebras are diffuse. -/
theorem isDiffuse_of_not_finiteDimensional (hM : IsProjectionCentral M)
    (hfin : IsProjectionFinite M) (hinf : ¬ FiniteDimensional ℂ M) : IsDiffuse M := by
  intro p hp_min; obtain ⟨hp0, hp, hmin⟩ := isMinimalProjection_iff.mp hp_min
  obtain ⟨rem, hd1⟩ := remMult hfin hp hp0; obtain ⟨_, hrem, _, hnot_rem⟩ := div_props hd1
  rcases (subOr hM hrem hp).resolve_right hnot_rem with ⟨b, hb, hbp, hrem_b⟩
  have hrem0 : rem = 0 := (hmin b hb hbp).elim (fun hb0 ↦ (murrayVonNeumannEquiv_zero_right_iff
    hrem).mp (hb0 ▸ hrem_b)) fun hbp_eq ↦ absurd (toS (hbp_eq ▸ hrem_b).symm hrem) hnot_rem
  let cMap (a d : M) : M →ₗ[ℂ] M := ⟨⟨fun x ↦ a * x * d, fun _ _ ↦ by simp [mul_add, add_mul]⟩,
    fun _ _ ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]⟩
  have hpair {c d : M} (hc : IP c) (hd : IP d) (hpc : ME p c) (hpd : ME p d) :
      FiniteDimensional ℂ (LinearMap.range (cMap c d)) := by
    obtain ⟨u, _, _, hu_f, hup⟩ := eqW hp hc hpc; obtain ⟨v, _, _, hv_f, hvp⟩ := eqW hp hd hpd
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {u * p * star v}) ?_
    rintro _ ⟨x, rfl⟩; obtain ⟨α, hα⟩ := corner_smul hp_min (star u * x * v)
    have hpv : p * star v = star v := by
      simpa [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star hvp
    refine Submodule.mem_span_singleton.mpr ⟨α, ?_⟩
    rw [← smul_mul_assoc, ← mul_smul_comm, ← hα]; simp only [← mul_assoc, hup]
    simp only [cMap, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, hpv, hu_f, hv_f]
  have hspan (F : M → M →ₗ[ℂ] M) (hadd : ∀ c r x, F (c + r) x = F c x + F r x) (h0 : ∀ x,
      F 0 x = 0) (hbase : ∀ c, IP c → ME p c → FiniteDimensional ℂ (LinearMap.range (F c)))
      {k : ℕ} {q r₀ : M} (hdq : IsProjDiv p q k r₀) :
      r₀ = 0 → FiniteDimensional ℂ (LinearMap.range (F q)) := by induction hdq with
    | zero =>
      rintro rfl; exact Submodule.finiteDimensional_of_le (S₂ := (⊥ : Submodule ℂ M))
        fun _ ⟨_, hx⟩ ↦ by rw [← hx, h0]; exact Submodule.zero_mem _
    | succ c r hc _ _ hsum heq _ ih =>
      intro hr0; have _ := hbase c hc heq; have _ := ih hr0
      refine Submodule.finiteDimensional_of_le (S₂ := (F c).range ⊔ (F r).range) ?_
      rintro _ ⟨x, rfl⟩; rw [← hsum, hadd]; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have htop_fd := hspan (cMap 1) (fun _ _ _ ↦ by simp [cMap, mul_add]) (fun _ ↦ by simp [cMap])
    (fun d hd hpd ↦ hspan (fun q ↦ cMap q d) (fun _ _ _ ↦ by simp [cMap, add_mul]) (fun _ ↦ by
      simp [cMap]) (fun c hc hpc ↦ hpair hc hd hpc hpd) hd1 hrem0) hd1 hrem0
  rw [show LinearMap.range (cMap 1 1) = ⊤ from top_unique fun x _ ↦ ⟨x, by simp [cMap]⟩]
    at htop_fd
  exact hinf (Module.Finite.equiv Submodule.topEquiv)

private lemma nontriv_lp_F2 : Nontrivial (lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) := by classical
  exact ⟨⟨0, groupDelta (1 : FreeGroup (Fin 2)), fun h ↦ zero_ne_one (α := ℂ) <| by
    simpa [groupDelta_eq_single] using (congrArg (fun ξ : lp _ 2 ↦ ξ 1) h).symm⟩⟩

/-- The free group von Neumann algebra $L(\mathbb{F}_2)$ is projection-finite. -/
theorem isProjectionFinite_groupVonNeumannAlgebra_freeGroup :
    IsProjectionFinite (groupVonNeumannAlgebra (FreeGroup (Fin 2))) :=
  isProjectionFinite_of_isTracialState_isFaithful (isTracialState_groupTrace _)
    (isFaithful_groupTrace _)

/-- The free group von Neumann algebra $L(\mathbb{F}_2)$ is diffuse. -/
theorem isDiffuse_groupVonNeumannAlgebra_freeGroup : IsDiffuse
    (groupVonNeumannAlgebra (FreeGroup (Fin 2))) := let _ := nontriv_lp_F2
  isDiffuse_of_not_finiteDimensional isFactor_groupVonNeumannAlgebra_freeGroup.isProjectionCentral
    isProjectionFinite_groupVonNeumannAlgebra_freeGroup freeGroupTwo_factor_sharpness.2.1

/-- $L(\mathbb{F}_2)$ admits an intrinsic Type $\mathrm{II}_1$ factor dimension function. -/
theorem exists_isTypeII1Factor_groupVonNeumannAlgebra_freeGroup :
    ∃ D : groupVonNeumannAlgebra (FreeGroup (Fin 2)) → ℝ≥0∞,
      IsTypeII1Factor (groupVonNeumannAlgebra (FreeGroup (Fin 2))) D := let _ := nontriv_lp_F2
  exists_isTypeII1Factor_of_isProjectionFinite
    isFactor_groupVonNeumannAlgebra_freeGroup.isProjectionCentral
    isDiffuse_groupVonNeumannAlgebra_freeGroup isProjectionFinite_groupVonNeumannAlgebra_freeGroup

/-- On $\mathbb{C}^2$, $\top$ is projection-central and finite, yet neither diffuse nor II₁. -/
theorem not_isDiffuse_top_euclideanSpace_fin2 :
    let M := (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
    IsProjectionCentral M ∧ IsProjectionFinite M ∧
      ¬ IsDiffuse M ∧ ¬ ∃ D : M → ℝ≥0∞, IsTypeII1Factor M D := by
  intro M; let hb := ContinuousLinearMap.isDimensionFunction_rangeDimension
    (H := EuclideanSpace ℂ (Fin 2))
  have hD₀ : IsDimensionFunction (fun x : M ↦ ContinuousLinearMap.rangeDimension x.1) :=
    ⟨hb.apply_zero, fun p hp hp0 ↦ hb.pos_of_ne_zero (cP hp) (Subtype.coe_ne_coe.mpr hp0),
      fun _ _ hp hq hpq ↦ hb.map_add_of_mul_eq_zero (cP hp) (cP hq) (congrArg Subtype.val hpq),
      fun _ _ hp hq ⟨v, hv1, hv2⟩ ↦ hb.congr_of_murrayVonNeumannEquiv (cP hp) (cP hq) ⟨v.1,
      congrArg Subtype.val hv1, congrArg Subtype.val hv2⟩⟩
  have hnd : ¬ IsDiffuse M := fun hd ↦ isTypeIIFactor_iff_not_isTypeIFactor.mp
    (isTypeIIFactor_iff.mpr hd) (isTypeIFactor_top_euclideanSpace 1)
  exact ⟨isFactor_top.isProjectionCentral, hD₀.isFiniteProjection_of_lt_top (.one M) (by simp
    [ContinuousLinearMap.rangeDimension_def, Submodule.extendedDim_of_finite]), hnd, fun ⟨_, hT⟩ ↦
    hnd hT.2.1⟩
end VonNeumannAlgebra
