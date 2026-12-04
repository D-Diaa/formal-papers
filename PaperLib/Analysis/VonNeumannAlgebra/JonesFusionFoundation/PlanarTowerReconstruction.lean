module

public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.ConnesAmenableBridge
public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.DiscretePlanarTower
public import PaperLib.Analysis.VonNeumannAlgebra.SubfactorPlanarAlgebra

import PaperLib.Analysis.OperatorAlgebraClassification.ConnesHaagerup
import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
import PaperLib.Analysis.OperatorAlgebraClassification.FactorTrace
import PaperLib.Analysis.OperatorAlgebraClassification.InjectiveFactors
import PaperLib.Analysis.OperatorAlgebraClassification.StandardHypertrace
import PaperLib.Analysis.VonNeumannAlgebra.CoxeterPathAlgebra
import PaperLib.Analysis.VonNeumannAlgebra.DimensionFunction
import PaperLib.Analysis.VonNeumannAlgebra.InjectivityPermanence
import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.JonesBasicConstruction
import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.JonesTowerIteration
import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.JonesTowerQuantization
import PaperLib.Analysis.VonNeumannAlgebra.TracialCondExp
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Continuous-Series Subfactors and Full Jones–Popa Planar Tower Reconstruction

This module completes the unconditional realization of the entire Jones index spectrum
$\{4\cos^2(\pi/m) : m \ge 3\} \cup [4, \infty)$ by hyperfinite (AFD) Type $\mathrm{II}_1$
subfactor towers on $\ell^2(\mathbb{N})$ and proves the full Jones–Popa subfactor planar
reconstruction theorem under standard Lean axioms.

## Main declarations

* `PaperLib.VonNeumannAlgebra.exists_afd_jonesSubfactorTower_of_four_le`: for every real
  $N \ge 4$, realizes index $N$ by a `JonesSubfactorTower` on $\ell^2(\mathbb{N})$ whose
  level-$0$ and level-$1$ factors are hyperfinite Type $\mathrm{II}_1$ factors with
  non-vanishing Jones projections and genuine subfactor index $[T_1 : T_0] = N$ (via Jones's
  diagonal two-corner embedding $R \hookrightarrow pRp \oplus (1-p)R(1-p) \le R$ with trace
  weight $t(1-t) = N^{-1}$ and the iterated basic construction).
* `PaperLib.VonNeumannAlgebra.jones_popa_subfactor_planar_reconstruction_proved`: unconditional
  proof of the full Jones–Popa subfactor planar reconstruction theorem, combining the discrete
  series and the continuous series $[4, \infty)$ (with non-vanishing Jones projections and
  genuine index $[T_1 : T_0] = N$) together with the contrasting non-AFD Type $\mathrm{II}_1$
  free group factor $L(\mathbb{F}_\infty)$.
* `PaperLib.VonNeumannAlgebra.exists_afd_jonesSubfactorTower_with_tlHom`: exhibits for every
  Jones index value $N$ an AFD Type $\mathrm{II}_1$ subfactor tower on $\ell^2(\mathbb{N})$
  with non-vanishing Jones projections and genuine index $[T_1 : T_0] = N$, together with the
  compatible family of Temperley–Lieb $*$-algebra homomorphisms
  $\mathrm{TL}_k(\sqrt{N}) \to A_0' \cap A_k$.

All proofs use only standard Lean axioms.
-/

public section

open scoped ENNReal InnerProductSpace ComplexOrder TauCeti.TemperleyLieb Pointwise
open TauCeti VonNeumannAlgebra

namespace PaperLib.VonNeumannAlgebra

/-! ### Section 1: Continuous-Series Subfactor Realization ($N \ge 4$) -/

section ContinuousSeries

private lemma sah_mul {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) (x y : A) : f (x * y) = f x * f y := f.map_mul' x y

private lemma sah_add {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) (x y : A) : f (x + y) = f x + f y := f.map_add' x y

private lemma sah_sub {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) (x y : A) : f (x - y) = f x - f y :=
  f.toAlgHom.toLinearMap.map_sub x y

private lemma sah_smul {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) (c : ℂ) (x : A) : f (c • x) = c • f x :=
  f.toAlgHom.toLinearMap.map_smul c x

private lemma sah_star {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) (x : A) : f (star x) = star (f x) := f.map_star' x

private lemma sah_one {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) : f 1 = 1 := f.map_one'

private lemma sah_zero {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) : f 0 = 0 := f.map_zero'

private lemma sah_sum {A B ι : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) (s : Finset ι) (g : ι → A) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := map_sum f g s

private lemma nsah_mul {A B : Type*} [NonUnitalSemiring A] [NonUnitalSemiring B]
    [DistribMulAction ℂ A] [DistribMulAction ℂ B] [Star A] [Star B]
    (f : A →⋆ₙₐ[ℂ] B) (x y : A) : f (x * y) = f x * f y := f.map_mul' x y

private lemma nsah_add {A B : Type*} [NonUnitalSemiring A] [NonUnitalSemiring B]
    [DistribMulAction ℂ A] [DistribMulAction ℂ B] [Star A] [Star B]
    (f : A →⋆ₙₐ[ℂ] B) (x y : A) : f (x + y) = f x + f y := f.map_add' x y

private lemma nsah_smul {A B : Type*} [NonUnitalSemiring A] [NonUnitalSemiring B]
    [DistribMulAction ℂ A] [DistribMulAction ℂ B] [Star A] [Star B]
    (f : A →⋆ₙₐ[ℂ] B) (c : ℂ) (x : A) : f (c • x) = c • f x :=
  f.toNonUnitalAlgHom.toDistribMulActionHom.map_smul c x

private lemma nsah_star {A B : Type*} [NonUnitalSemiring A] [NonUnitalSemiring B]
    [DistribMulAction ℂ A] [DistribMulAction ℂ B] [Star A] [Star B]
    (f : A →⋆ₙₐ[ℂ] B) (x : A) : f (star x) = star (f x) := f.map_star' x

private lemma nsah_zero {A B : Type*} [NonUnitalSemiring A] [NonUnitalSemiring B]
    [DistribMulAction ℂ A] [DistribMulAction ℂ B] [Star A] [Star B]
    (f : A →⋆ₙₐ[ℂ] B) : f 0 = 0 := f.map_zero'

private lemma plm_add {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (τ : A →ₚ[ℂ] ℂ) (x y : A) : τ (x + y) = τ x + τ y := τ.toLinearMap.map_add' x y

private lemma plm_smul {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (τ : A →ₚ[ℂ] ℂ) (c : ℂ) (x : A) : τ (c • x) = c • τ x := τ.toLinearMap.map_smul' c x

private lemma plm_zero {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (τ : A →ₚ[ℂ] ℂ) : τ 0 = 0 := map_zero τ

private lemma exists_continuous_weight {N : ℝ} (hN : 4 ≤ N) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t * (1 - t) = N⁻¹ := by
  have hNpos : 0 < N := by linarith
  have hdisc_nonneg : 0 ≤ 1 - 4 / N := by have : 4 / N ≤ 1 := (div_le_one hNpos).mpr hN; linarith
  have hdisc_lt_one : 1 - 4 / N < 1 := by linarith [show 0 < 4 / N by positivity]
  refine ⟨(1 - Real.sqrt (1 - 4 / N)) / 2, ?_, ?_, ?_⟩
  · linarith [(Real.sqrt_lt_sqrt hdisc_nonneg hdisc_lt_one).trans_eq Real.sqrt_one]
  · linarith [Real.sqrt_nonneg (1 - 4 / N)]
  · rw [show ((1 - Real.sqrt (1 - 4 / N)) / 2) * (1 - (1 - Real.sqrt (1 - 4 / N)) / 2) =
        (1 - Real.sqrt (1 - 4 / N) ^ 2) / 4 by ring, Real.sq_sqrt hdisc_nonneg]
    field_simp [hNpos.ne']; ring

private lemma isStarProjection_one_sub {M : Type*} [Ring M] [StarRing M] {p : M}
    (hp : IsStarProjection p) : IsStarProjection (1 - p) :=
  ⟨by change (1 - p) * (1 - p) = 1 - p
      simp only [mul_sub, sub_mul, mul_one, one_mul, hp.isIdempotentElem.eq]; abel,
   by change star (1 - p) = 1 - p; rw [star_sub, star_one, hp.isSelfAdjoint.star_eq]⟩

private lemma isStarProjection_mul_comm {M : Type*} [Semigroup M] [StarMul M] {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hcomm : p * q = q * p) :
    IsStarProjection (p * q) :=
  ⟨by change (p * q) * (p * q) = p * q
      rw [mul_assoc, ← mul_assoc q p, ← hcomm, ← mul_assoc, ← mul_assoc, hp.1.eq, mul_assoc,
        hq.1.eq],
   by change star (p * q) = p * q
      rw [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, ← hcomm]⟩

private lemma isStarProjection_starAlgHom {A B : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    [Semiring B] [StarRing B] [Algebra ℂ B] (f : A →⋆ₐ[ℂ] B) {p : A} (hp : IsStarProjection p) :
    IsStarProjection (f p) :=
  ⟨by change f p * f p = f p; rw [← sah_mul f, hp.isIdempotentElem.eq],
   by change star (f p) = f p; rw [← sah_star f, hp.isSelfAdjoint.star_eq]⟩

private lemma murrayVonNeumannSubequiv_of_dim_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H} {D : R → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor R D) {a b : R}
    (ha : IsStarProjection a) (hb : IsStarProjection b) (hle : D a ≤ D b) :
    StarProjection.MurrayVonNeumannSubequiv a b := by
  rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral hT.1 ha hb with h | h
  · exact h
  · have hDle : D b ≤ D a := hT.2.2.1.mono_of_murrayVonNeumannSubequiv ha hb h
    have hDeq : D a = D b := le_antisymm hle hDle
    have hDsub : D h.subproj = D a := by
      rw [← hT.2.2.1.congr_of_murrayVonNeumannEquiv hb h.isStarProjection_subproj
        h.murrayVonNeumannEquiv_subproj, hDeq]
    have hfin : D a < ⊤ :=
      lt_of_le_of_lt (by rw [← hT.apply_one_eq_one]; exact hT.2.2.1.apply_le_apply_one ha)
        ENNReal.one_lt_top
    have hsub_eq : h.subproj = a :=
      hT.2.2.1.eq_of_projLe_of_eq ha h.isStarProjection_subproj h.projLe_subproj hfin hDsub
    have heq : StarProjection.MurrayVonNeumannEquiv a b := by
      rw [← hsub_eq]; exact h.murrayVonNeumannEquiv_subproj.symm
    exact heq.murrayVonNeumannSubequiv hb

private lemma exists_fin_partition_dim_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H} {D : R → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor R D) {p : R} (hp : IsStarProjection p) :
    ∀ (k : ℕ) (q : R), IsStarProjection q → D q ≤ (k : ℝ≥0∞) * D p →
      ∃ s : Fin k → R, (∀ i, IsStarProjection (s i)) ∧ (∀ i j, i ≠ j → s i * s j = 0) ∧
        (∑ i : Fin k, s i = q) ∧ (∀ i, D (s i) ≤ D p) := by
  intro k
  induction k with
  | zero =>
    intro q hq hDq
    simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero] at hDq
    have hq0 : q = 0 := (hT.2.2.1.eq_zero_iff hq).mp hDq
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [hq0], fun i ↦ i.elim0⟩
  | succ k ih =>
    intro q hq hDq
    by_cases hle : D q ≤ D p
    · refine ⟨Fin.cons q (fun _ ↦ 0), fun i ↦ Fin.cases hq (fun _ ↦ IsStarProjection.zero R) i,
        fun i j ↦ Fin.cases (Fin.cases (fun h ↦ (h rfl).elim) (fun _ _ ↦ mul_zero q) j)
          (fun _ ↦ Fin.cases (fun _ ↦ zero_mul q) (fun _ _ ↦ zero_mul 0) j) i,
        by rw [Fin.sum_univ_succ]; simp,
        fun i ↦ Fin.cases hle (fun _ ↦ by simp [hT.2.2.1.apply_zero]) i⟩
    · have hlt : D p < D q := lt_of_not_ge hle
      have hsub : StarProjection.MurrayVonNeumannSubequiv p q :=
        murrayVonNeumannSubequiv_of_dim_le hT hp hq hlt.le
      let s₀ : R := hsub.subproj
      have hs₀ : IsStarProjection s₀ := hsub.isStarProjection_subproj
      have hs₀q : StarProjection.ProjLe s₀ q := hsub.projLe_subproj
      have hDs₀ : D s₀ = D p :=
        (hT.2.2.1.congr_of_murrayVonNeumannEquiv hp hs₀ hsub.murrayVonNeumannEquiv_subproj).symm
      have hrem_proj : IsStarProjection (q - s₀) := hs₀q.isStarProjection_sub hs₀ hq
      have hDp_ne_top : D p ≠ ⊤ :=
        (lt_of_le_of_lt (by rw [← hT.apply_one_eq_one]; exact hT.2.2.1.apply_le_apply_one hp)
          ENNReal.one_lt_top).ne
      have hDrem : D (q - s₀) ≤ (k : ℝ≥0∞) * D p := by
        have hadd : D q = D p + D (q - s₀) := by
          rw [← hDs₀]; exact hT.2.2.1.apply_eq_add_sub hq hs₀ hs₀q
        have hbound : D p + D (q - s₀) ≤ D p + (k : ℝ≥0∞) * D p := by
          rw [← hadd]
          calc D q ≤ ((k + 1 : ℕ) : ℝ≥0∞) * D p := hDq
            _ = (k : ℝ≥0∞) * D p + D p := by push_cast; ring
            _ = D p + (k : ℝ≥0∞) * D p := add_comm _ _
        exact (ENNReal.add_le_add_iff_left hDp_ne_top).mp hbound
      obtain ⟨s', hs'_proj, hs'_orth, hs'_sum, hs'_dim⟩ := ih (q - s₀) hrem_proj hDrem
      have hs₀_mul_s' : ∀ i : Fin k, s₀ * s' i = 0 := fun i ↦ by
        have hsum_mul : (q - s₀) * s' i = s' i := by
          rw [← hs'_sum, Finset.sum_mul, Finset.sum_eq_single i]
          · exact (hs'_proj i).isIdempotentElem.eq
          · intro j _ hji; exact hs'_orth j i hji
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        calc s₀ * s' i = s₀ * ((q - s₀) * s' i) := by rw [hsum_mul]
          _ = (s₀ * (q - s₀)) * s' i := by rw [mul_assoc]
          _ = 0 * s' i := by rw [hs₀q.mul_sub hs₀]
          _ = 0 := zero_mul _
      refine ⟨Fin.cons s₀ s', fun i ↦ Fin.cases hs₀ hs'_proj i, fun i j ↦ ?_,
        by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hs'_sum]; abel,
        fun i ↦ Fin.cases hDs₀.le hs'_dim i⟩
      refine Fin.cases (Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ hs₀_mul_s' j') j)
        (fun i' ↦ Fin.cases (fun _ ↦ StarProjection.mul_eq_zero_symm_of_isStarProjection
            hs₀ (hs'_proj i') (hs₀_mul_s' i'))
          (fun j' h ↦ hs'_orth i' j' (fun h' ↦ h (congrArg Fin.succ h'))) j) i

/-- Non-unital $*$-algebra endomorphism $R \to pRp \hookrightarrow R$ induced by a corner
$*$-isomorphism $\varphi : R \xrightarrow{\sim} pRp$. -/
private noncomputable def cornerStarHom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H} {p : R}
    (hp : IsStarProjection p)
    (φ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp)) : R →⋆ₙₐ[ℂ] R :=
  (cornerEmbed R p.2 (isStarProjection_coe hp)).comp φ.toStarAlgHom.toNonUnitalStarAlgHom

private lemma cornerStarHom_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : VonNeumannAlgebra H} {p : R} (hp : IsStarProjection p)
    (φ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp)) :
    cornerStarHom hp φ 1 = p := Subtype.ext <| by
  change liftCornerOp p.1 (φ.toStarAlgHom 1).1 = p.1
  rw [sah_one φ.toStarAlgHom]
  exact liftCornerOp_one (isStarProjection_coe hp)

private lemma mul_cornerStarHom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : VonNeumannAlgebra H} {p : R} (hp : IsStarProjection p)
    (φ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp)) (x : R) :
    p * cornerStarHom hp φ x = cornerStarHom hp φ x ∧
      cornerStarHom hp φ x * p = cornerStarHom hp φ x :=
  ⟨Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe hp) (φ x).1).1,
   Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe hp) (φ x).1).2⟩

private lemma cornerStarHom_mul_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : VonNeumannAlgebra H} {p p' : R}
    (hp : IsStarProjection p) (hp' : IsStarProjection p') (hpp' : p * p' = 0)
    (φ₁ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp))
    (φ₂ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p'.2 (isStarProjection_coe hp')) (x y : R) :
    cornerStarHom hp φ₁ x * cornerStarHom hp' φ₂ y = 0 := by
  rw [← (mul_cornerStarHom hp φ₁ x).2, ← (mul_cornerStarHom hp' φ₂ y).1]
  calc (cornerStarHom hp φ₁ x * p) * (p' * cornerStarHom hp' φ₂ y)
      = cornerStarHom hp φ₁ x * (p * p') * cornerStarHom hp' φ₂ y := by simp only [mul_assoc]
    _ = 0 := by rw [hpp', mul_zero, zero_mul]

/-- Auxiliary diagonal embedding $x \mapsto \varphi_1(x) \oplus \varphi_2(x)$ of a Type
$\mathrm{II}_1$ factor $R$ into itself along complementary corners $p$ and $p'$. -/
private noncomputable def diagEmbed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : VonNeumannAlgebra H} {p p' : R}
    (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hpp' : p * p' = 0) (hp'p : p' * p = 0) (hadd : p + p' = 1)
    (φ₁ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp))
    (φ₂ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p'.2 (isStarProjection_coe hp')) :
    R →⋆ₐ[ℂ] R where
  toFun x := cornerStarHom hp φ₁ x + cornerStarHom hp' φ₂ x
  map_one' := by rw [cornerStarHom_one, cornerStarHom_one, hadd]
  map_mul' x y := by
    rw [nsah_mul (cornerStarHom hp φ₁), nsah_mul (cornerStarHom hp' φ₂),
      add_mul, mul_add, mul_add,
      cornerStarHom_mul_orth hp hp' hpp' φ₁ φ₂ x y,
      cornerStarHom_mul_orth hp' hp hp'p φ₂ φ₁ x y, add_zero, zero_add]
  map_zero' := by rw [nsah_zero (cornerStarHom hp φ₁), nsah_zero (cornerStarHom hp' φ₂), add_zero]
  map_add' x y := by rw [nsah_add (cornerStarHom hp φ₁), nsah_add (cornerStarHom hp' φ₂)]; abel
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [nsah_smul (cornerStarHom hp φ₁), nsah_smul (cornerStarHom hp' φ₂),
      cornerStarHom_one, cornerStarHom_one, ← smul_add, hadd]
  map_star' x := by
    rw [nsah_star (cornerStarHom hp φ₁), nsah_star (cornerStarHom hp' φ₂), star_add]

private lemma mul_diagEmbed_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : VonNeumannAlgebra H} {p p' : R}
    (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hpp' : p * p' = 0) (hp'p : p' * p = 0) (hadd : p + p' = 1)
    (φ₁ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp))
    (φ₂ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p'.2 (isStarProjection_coe hp')) (x : R) :
    p * diagEmbed hp hp' hpp' hp'p hadd φ₁ φ₂ x = cornerStarHom hp φ₁ x := by
  change p * (cornerStarHom hp φ₁ x + cornerStarHom hp' φ₂ x) = cornerStarHom hp φ₁ x
  rw [mul_add, (mul_cornerStarHom hp φ₁ x).1, ← (mul_cornerStarHom hp' φ₂ x).1,
    ← mul_assoc, hpp', zero_mul, add_zero]

private lemma mul_diagEmbed_left_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : VonNeumannAlgebra H} {p p' : R}
    (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hpp' : p * p' = 0) (hp'p : p' * p = 0) (hadd : p + p' = 1)
    (φ₁ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp))
    (φ₂ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p'.2 (isStarProjection_coe hp')) (x : R) :
    p' * diagEmbed hp hp' hpp' hp'p hadd φ₁ φ₂ x = cornerStarHom hp' φ₂ x := by
  change p' * (cornerStarHom hp φ₁ x + cornerStarHom hp' φ₂ x) = cornerStarHom hp' φ₂ x
  rw [mul_add, ← (mul_cornerStarHom hp φ₁ x).1, ← mul_assoc, hp'p, zero_mul, zero_add,
    (mul_cornerStarHom hp' φ₂ x).1]

private lemma diagEmbed_mul_p_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : VonNeumannAlgebra H} {p p' : R}
    (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hpp' : p * p' = 0) (hp'p : p' * p = 0) (hadd : p + p' = 1)
    (φ₁ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp))
    (φ₂ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p'.2 (isStarProjection_coe hp')) (x : R) :
    diagEmbed hp hp' hpp' hp'p hadd φ₁ φ₂ x * p =
      p * diagEmbed hp hp' hpp' hp'p hadd φ₁ φ₂ x := by
  rw [mul_diagEmbed_left]
  change (cornerStarHom hp φ₁ x + cornerStarHom hp' φ₂ x) * p = cornerStarHom hp φ₁ x
  rw [add_mul, (mul_cornerStarHom hp φ₁ x).2, ← (mul_cornerStarHom hp' φ₂ x).2,
    mul_assoc, hp'p, mul_zero, add_zero]

private lemma norm_diagEmbed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : VonNeumannAlgebra H} {p p' : R}
    (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hpp' : p * p' = 0) (hp'p : p' * p = 0) (hadd : p + p' = 1)
    (φ₁ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp))
    (φ₂ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p'.2 (isStarProjection_coe hp')) (x : R) :
    ‖diagEmbed hp hp' hpp' hp'p hadd φ₁ φ₂ x‖ = ‖x‖ := by
  have hle : ‖diagEmbed hp hp' hpp' hp'p hadd φ₁ φ₂ x‖ ≤ ‖x‖ :=
    NonUnitalStarAlgHom.norm_apply_le
      (diagEmbed hp hp' hpp' hp'p hadd φ₁ φ₂).toNonUnitalStarAlgHom x
  have hge : ‖x‖ ≤ ‖diagEmbed hp hp' hpp' hp'p hadd φ₁ φ₂ x‖ := by
    have h1 : ‖x‖ ≤ ‖φ₁ x‖ := by
      have := NonUnitalStarAlgHom.norm_apply_le
        φ₁.symm.toStarAlgHom.toNonUnitalStarAlgHom (φ₁ x)
      simpa using this
    have h2 : ‖φ₁ x‖ ≤ ‖cornerStarHom hp φ₁ x‖ := by
      change ‖(φ₁ x).1‖ ≤ ‖liftCornerOp p.1 (φ₁ x).1‖
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      have hv : liftCornerOp p.1 (φ₁ x).1 v.1 = ((φ₁ x).1 v : H) := by
        rw [liftCornerOp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      calc ‖(φ₁ x).1 v‖ = ‖liftCornerOp p.1 (φ₁ x).1 v.1‖ := by rw [hv]; rfl
        _ ≤ ‖liftCornerOp p.1 (φ₁ x).1‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    have h3 : ‖cornerStarHom hp φ₁ x‖ ≤ ‖diagEmbed hp hp' hpp' hp'p hadd φ₁ φ₂ x‖ := by
      rw [← mul_diagEmbed_left hp hp' hpp' hp'p hadd φ₁ φ₂ x]
      calc ‖p * diagEmbed hp hp' hpp' hp'p hadd φ₁ φ₂ x‖
          ≤ ‖p‖ * ‖diagEmbed hp hp' hpp' hp'p hadd φ₁ φ₂ x‖ := norm_mul_le _ _
        _ ≤ 1 * ‖diagEmbed hp hp' hpp' hp'p hadd φ₁ φ₂ x‖ := by
            gcongr; change ‖p.1‖ ≤ 1
            rw [← starProjection_cornerSubspace_eq (isStarProjection_coe hp)]
            exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
              simpa using Submodule.norm_starProjection_apply_le (cornerSubspace p.1) v
        _ = ‖diagEmbed hp hp' hpp' hp'p hadd φ₁ φ₂ x‖ := one_mul _
    exact h1.trans (h2.trans h3)
  exact le_antisymm hle hge

private lemma trace_cornerStarHom_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : VonNeumannAlgebra H} {D : R → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor R D) {τ : R →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hτ_proj : ∀ q : R, IsStarProjection q → τ q = ((D q).toReal : ℂ))
    {p : R} (hp : IsStarProjection p) {s : ℝ} (hs : 0 < s) (hDp : D p = ENNReal.ofReal s)
    (φ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp)) (x : R) :
    τ (cornerStarHom hp φ x) = (s : ℂ) * τ x := by
  let f : R →⋆ₙₐ[ℂ] R := cornerStarHom hp φ
  let L : R →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ ((s⁻¹ : ℝ) : ℂ) * τ (f a)
      map_add' := fun a b ↦ by rw [nsah_add f, plm_add τ, mul_add]
      map_smul' := fun c a ↦ by
        rw [nsah_smul f, plm_smul τ]
        simp only [RingHom.id_apply, smul_eq_mul]; ring }
  have hL_pos : ∀ a : R, 0 ≤ a → 0 ≤ L a := fun a ha ↦ by
    have hsnn : (0 : ℂ) ≤ ((s⁻¹ : ℝ) : ℂ) := by
      rw [Complex.le_def]; exact ⟨inv_nonneg.mpr hs.le, rfl⟩
    refine AddSubmonoid.closure_induction ?_ (by rw [map_zero])
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_nonneg hx hy)
      (StarOrderedRing.nonneg_iff.mp ha)
    rintro _ ⟨b, rfl⟩
    have hnonneg : 0 ≤ f (star b * b) := by
      rw [nsah_mul f, nsah_star f]; exact star_mul_self_nonneg _
    exact mul_nonneg hsnn (τ.map_nonneg hnonneg)
  let ψ : R →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ L hL_pos
  have hψ1 : ψ 1 = 1 := by
    change ((s⁻¹ : ℝ) : ℂ) * τ (cornerStarHom hp φ 1) = 1
    rw [cornerStarHom_one, hτ_proj p hp, hDp, ENNReal.toReal_ofReal hs.le]
    exact_mod_cast inv_mul_cancel₀ hs.ne'
  have hψ_tr : ψ.IsTracialState := by
    refine ⟨hψ1, fun a b ↦ ?_⟩
    change ((s⁻¹ : ℝ) : ℂ) * τ (f (a * b)) = ((s⁻¹ : ℝ) : ℂ) * τ (f (b * a))
    rw [nsah_mul f, nsah_mul f, hτ_tr.map_mul_comm]
  have hx := congrArg (fun g : R →ₚ[ℂ] ℂ ↦ g x)
    (eq_of_isTracialState_of_isTypeII1Factor hT hψ_tr hτ_tr)
  change ((s⁻¹ : ℝ) : ℂ) * τ (f x) = τ x at hx
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  calc τ (f x) = (s : ℂ) * (((s⁻¹ : ℝ) : ℂ) * τ (f x)) := by
        rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hsC, one_mul]
    _ = (s : ℂ) * τ x := by rw [hx]

private lemma trace_mul_cornerStarHom_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H} {D : R → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor R D) {τ : R →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hτ_proj : ∀ q : R, IsStarProjection q → τ q = ((D q).toReal : ℂ))
    {p : R} (hp : IsStarProjection p) {s : ℝ} (hs : 0 < s) (hDp : D p = ENNReal.ofReal s)
    (φ : R ≃⋆ₐ[ℂ] cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp)) (x c : R) :
    τ (cornerStarHom hp φ x * c) =
      (s : ℂ) * τ (x * φ.symm ⟨compressOp p.1 c.1,
        compressOp_mem_cornerVonNeumannAlgebra p.2 (isStarProjection_coe hp) c.2⟩) := by
  have hp1 : IsStarProjection p.1 := isStarProjection_coe hp
  let f : R →⋆ₙₐ[ℂ] R := cornerStarHom hp φ
  let cc : cornerVonNeumannAlgebra R p.2 hp1 :=
    ⟨compressOp p.1 c.1, compressOp_mem_cornerVonNeumannAlgebra p.2 hp1 c.2⟩
  have htr : τ (f x * c) = τ (f x * (p * c * p)) := by
    calc τ (f x * c) = τ ((p * f x * p) * c) := by
          rw [(mul_cornerStarHom hp φ x).1, (mul_cornerStarHom hp φ x).2]
      _ = τ (p * (f x * (p * c))) := by simp only [mul_assoc]
      _ = τ (f x * (p * c) * p) := hτ_tr.map_mul_comm p (f x * (p * c))
      _ = τ (f x * (p * c * p)) := by simp only [mul_assoc]
  have hpcp : p * c * p = f (φ.symm cc) := by
    apply Subtype.ext
    change p.1 * c.1 * p.1 = liftCornerOp p.1 (φ (φ.symm cc)).1
    rw [φ.apply_symm_apply]
    exact (liftCornerOp_compressOp hp1 c.1).symm
  rw [htr, hpcp, ← nsah_mul f]
  exact trace_cornerStarHom_eq hT hτ_tr hτ_proj hp hs hDp φ (x * φ.symm cc)

/-- Algebraic conditional-expectation map $E_R : R \to R$ for the diagonal two-corner embedding
with trace weights $t$ and $1 - t$. -/
private noncomputable def diagCondExp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H} {p p' : R}
    (hp : IsStarProjection p) (hp' : IsStarProjection p') (t : ℝ)
    (θ₁ : cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp) ≃⋆ₐ[ℂ] R)
    (θ₂ : cornerVonNeumannAlgebra R p'.2 (isStarProjection_coe hp') ≃⋆ₐ[ℂ] R) (c : R) : R :=
  (t : ℂ) • θ₁ ⟨compressOp p.1 c.1,
    compressOp_mem_cornerVonNeumannAlgebra p.2 (isStarProjection_coe hp) c.2⟩ +
  ((1 - t : ℝ) : ℂ) • θ₂ ⟨compressOp p'.1 c.1,
    compressOp_mem_cornerVonNeumannAlgebra p'.2 (isStarProjection_coe hp') c.2⟩

private lemma compressOp_eq_zero_of_mul_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p T : H →L[ℂ] H}
    (hp : IsStarProjection p) (h : p * T = 0) : compressOp p T = 0 := by
  have h1 := liftCornerOp_compressOp hp T
  rw [h, zero_mul] at h1
  rw [← compressOp_liftCornerOp p (compressOp p T), h1, ← liftCornerOp_zero p,
    compressOp_liftCornerOp]

private lemma compressOp_mul_self_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p T : H →L[ℂ] H}
    (hp : IsStarProjection p) : compressOp p (p * T) = compressOp p T := by
  have h1 := liftCornerOp_compressOp hp (p * T)
  have h2 := liftCornerOp_compressOp hp T
  have h3 : p * (p * T) * p = p * T * p := by rw [← mul_assoc p p, hp.isIdempotentElem.eq]
  rw [← compressOp_liftCornerOp p (compressOp p (p * T)), h1, h3, ← h2, compressOp_liftCornerOp]

private lemma diagCondExp_trace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H} {D : R → ℝ≥0∞}
    (hR_II1 : StarProjection.IsTypeII1Factor R D)
    {τ : R →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState)
    (hτ_proj : ∀ q : R, IsStarProjection q → τ q = ((D q).toReal : ℂ))
    {t : ℝ} (ht_pos : 0 < t) (ht_lt_one : t < 1)
    {p p' : R} (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hpp' : p * p' = 0) (hp'p : p' * p = 0) (hadd : p + p' = 1)
    (hDp : D p = ENNReal.ofReal t) (hDp' : D p' = ENNReal.ofReal (1 - t))
    (θ₁ : cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp) ≃⋆ₐ[ℂ] R)
    (θ₂ : cornerVonNeumannAlgebra R p'.2 (isStarProjection_coe hp') ≃⋆ₐ[ℂ] R) :
    (∀ x : R, τ (diagEmbed hp hp' hpp' hp'p hadd θ₁.symm θ₂.symm x) = τ x) ∧
    (∀ x c : R, τ (diagEmbed hp hp' hpp' hp'p hadd θ₁.symm θ₂.symm x * c) =
      τ (x * diagCondExp hp hp' t θ₁ θ₂ c)) := by
  have ht'_pos : 0 < 1 - t := by linarith
  refine ⟨fun x ↦ ?_, fun x c ↦ ?_⟩
  · change τ (cornerStarHom hp θ₁.symm x + cornerStarHom hp' θ₂.symm x) = τ x
    rw [plm_add τ,
      trace_cornerStarHom_eq hR_II1 hτ_tr hτ_proj hp ht_pos hDp θ₁.symm x,
      trace_cornerStarHom_eq hR_II1 hτ_tr hτ_proj hp' ht'_pos hDp' θ₂.symm x,
      ← add_mul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_mul]
  · change τ ((cornerStarHom hp θ₁.symm x + cornerStarHom hp' θ₂.symm x) * c) =
      τ (x * diagCondExp hp hp' t θ₁ θ₂ c)
    rw [add_mul, plm_add τ,
      trace_mul_cornerStarHom_eq hR_II1 hτ_tr hτ_proj hp ht_pos hDp θ₁.symm x c,
      trace_mul_cornerStarHom_eq hR_II1 hτ_tr hτ_proj hp' ht'_pos hDp' θ₂.symm x c]
    simp only [diagCondExp, mul_add, mul_smul_comm, StarAlgEquiv.symm_symm]
    rw [plm_add τ, plm_smul τ, plm_smul τ]
    simp only [smul_eq_mul]

private lemma diagCondExp_proj_eval {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H} {t : ℝ}
    {p p' : R} (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hpp' : p * p' = 0) (hp'p : p' * p = 0)
    (θ₁ : cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp) ≃⋆ₐ[ℂ] R)
    (θ₂ : cornerVonNeumannAlgebra R p'.2 (isStarProjection_coe hp') ≃⋆ₐ[ℂ] R) :
    diagCondExp hp hp' t θ₁ θ₂ p = (t : ℂ) • 1 ∧
    diagCondExp hp hp' t θ₁ θ₂ p' = ((1 - t : ℝ) : ℂ) • 1 := by
  have hp1 := isStarProjection_coe hp; have hp'1 := isStarProjection_coe hp'
  refine ⟨?_, ?_⟩
  · have h1 : (⟨compressOp p.1 p.1, compressOp_mem_cornerVonNeumannAlgebra p.2 hp1 p.2⟩ :
        cornerVonNeumannAlgebra R p.2 hp1) = 1 := Subtype.ext (compressOp_self p.1)
    have h2 : (⟨compressOp p'.1 p.1, compressOp_mem_cornerVonNeumannAlgebra p'.2 hp'1 p.2⟩ :
        cornerVonNeumannAlgebra R p'.2 hp'1) = 0 :=
      Subtype.ext (compressOp_eq_zero_of_mul_eq_zero hp'1 (congrArg Subtype.val hp'p))
    dsimp only [diagCondExp]
    rw [congrArg θ₁ h1, congrArg θ₂ h2, show θ₁ 1 = 1 from sah_one θ₁.toStarAlgHom,
      show θ₂ 0 = 0 from sah_zero θ₂.toStarAlgHom, smul_zero, add_zero]
  · have h1 : (⟨compressOp p.1 p'.1, compressOp_mem_cornerVonNeumannAlgebra p.2 hp1 p'.2⟩ :
        cornerVonNeumannAlgebra R p.2 hp1) = 0 :=
      Subtype.ext (compressOp_eq_zero_of_mul_eq_zero hp1 (congrArg Subtype.val hpp'))
    have h2 : (⟨compressOp p'.1 p'.1, compressOp_mem_cornerVonNeumannAlgebra p'.2 hp'1 p'.2⟩ :
        cornerVonNeumannAlgebra R p'.2 hp'1) = 1 := Subtype.ext (compressOp_self p'.1)
    dsimp only [diagCondExp]
    rw [congrArg θ₁ h1, congrArg θ₂ h2, show θ₁ 0 = 0 from sah_zero θ₁.toStarAlgHom,
      show θ₂ 1 = 1 from sah_one θ₂.toStarAlgHom, smul_zero, zero_add]

private lemma diagCondExp_mul_corner_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H} {t : ℝ}
    {p p' : R} (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hpp' : p * p' = 0) (hp'p : p' * p = 0) (hadd : p + p' = 1)
    (θ₁ : cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp) ≃⋆ₐ[ℂ] R)
    (θ₂ : cornerVonNeumannAlgebra R p'.2 (isStarProjection_coe hp') ≃⋆ₐ[ℂ] R) (a : R) :
    p * diagEmbed hp hp' hpp' hp'p hadd θ₁.symm θ₂.symm (diagCondExp hp hp' t θ₁ θ₂ (p * a)) =
      (t : ℂ) • (p * a * p) := by
  have hp1 := isStarProjection_coe hp; have hp'1 := isStarProjection_coe hp'
  have hc1 : (⟨compressOp p.1 (p * a).1,
      compressOp_mem_cornerVonNeumannAlgebra p.2 hp1 (p * a).2⟩ :
      cornerVonNeumannAlgebra R p.2 hp1) =
      ⟨compressOp p.1 a.1, compressOp_mem_cornerVonNeumannAlgebra p.2 hp1 a.2⟩ :=
    Subtype.ext (compressOp_mul_self_left hp1)
  have hc2 : (⟨compressOp p'.1 (p * a).1,
      compressOp_mem_cornerVonNeumannAlgebra p'.2 hp'1 (p * a).2⟩ :
      cornerVonNeumannAlgebra R p'.2 hp'1) = 0 :=
    Subtype.ext (compressOp_eq_zero_of_mul_eq_zero hp'1 (by
      change p'.1 * (p.1 * a.1) = 0
      rw [← mul_assoc, show p'.1 * p.1 = 0 from congrArg Subtype.val hp'p, zero_mul]))
  have hER : diagCondExp hp hp' t θ₁ θ₂ (p * a) = (t : ℂ) • θ₁ ⟨compressOp p.1 a.1,
      compressOp_mem_cornerVonNeumannAlgebra p.2 hp1 a.2⟩ := by
    dsimp only [diagCondExp]
    rw [congrArg θ₁ hc1, congrArg θ₂ hc2, show θ₂ 0 = 0 from sah_zero θ₂.toStarAlgHom,
      smul_zero, add_zero]
  rw [mul_diagEmbed_left hp hp' hpp' hp'p hadd θ₁.symm θ₂.symm, hER,
    nsah_smul (cornerStarHom hp θ₁.symm)]
  apply Subtype.ext
  change (t : ℂ) • liftCornerOp p.1 (θ₁.symm (θ₁ ⟨compressOp p.1 a.1, _⟩)).1 =
    (t : ℂ) • (p.1 * a.1 * p.1)
  rw [θ₁.symm_apply_apply, liftCornerOp_compressOp hp1]

private lemma diagCondExp_mul_corner_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H} {t : ℝ}
    {p p' : R} (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hpp' : p * p' = 0) (hp'p : p' * p = 0) (hadd : p + p' = 1)
    (θ₁ : cornerVonNeumannAlgebra R p.2 (isStarProjection_coe hp) ≃⋆ₐ[ℂ] R)
    (θ₂ : cornerVonNeumannAlgebra R p'.2 (isStarProjection_coe hp') ≃⋆ₐ[ℂ] R) (a : R) :
    p' * diagEmbed hp hp' hpp' hp'p hadd θ₁.symm θ₂.symm (diagCondExp hp hp' t θ₁ θ₂ (p' * a)) =
      ((1 - t : ℝ) : ℂ) • (p' * a * p') := by
  have hp1 := isStarProjection_coe hp; have hp'1 := isStarProjection_coe hp'
  have hc1 : (⟨compressOp p.1 (p' * a).1,
      compressOp_mem_cornerVonNeumannAlgebra p.2 hp1 (p' * a).2⟩ :
      cornerVonNeumannAlgebra R p.2 hp1) = 0 :=
    Subtype.ext (compressOp_eq_zero_of_mul_eq_zero hp1 (by
      change p.1 * (p'.1 * a.1) = 0
      rw [← mul_assoc, show p.1 * p'.1 = 0 from congrArg Subtype.val hpp', zero_mul]))
  have hc2 : (⟨compressOp p'.1 (p' * a).1,
      compressOp_mem_cornerVonNeumannAlgebra p'.2 hp'1 (p' * a).2⟩ :
      cornerVonNeumannAlgebra R p'.2 hp'1) =
      ⟨compressOp p'.1 a.1, compressOp_mem_cornerVonNeumannAlgebra p'.2 hp'1 a.2⟩ :=
    Subtype.ext (compressOp_mul_self_left hp'1)
  have hER : diagCondExp hp hp' t θ₁ θ₂ (p' * a) = ((1 - t : ℝ) : ℂ) • θ₂ ⟨compressOp p'.1 a.1,
      compressOp_mem_cornerVonNeumannAlgebra p'.2 hp'1 a.2⟩ := by
    dsimp only [diagCondExp]
    rw [congrArg θ₁ hc1, congrArg θ₂ hc2, show θ₁ 0 = 0 from sah_zero θ₁.toStarAlgHom,
      smul_zero, zero_add]
  rw [mul_diagEmbed_left_right hp hp' hpp' hp'p hadd θ₁.symm θ₂.symm, hER,
    nsah_smul (cornerStarHom hp' θ₂.symm)]
  apply Subtype.ext
  change ((1 - t : ℝ) : ℂ) • liftCornerOp p'.1 (θ₂.symm (θ₂ ⟨compressOp p'.1 a.1, _⟩)).1 =
    ((1 - t : ℝ) : ℂ) • (p'.1 * a.1 * p'.1)
  rw [θ₂.symm_apply_apply, liftCornerOp_compressOp hp'1]

private lemma tracialState_mul_comm_proj_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M₁ M₂ : VonNeumannAlgebra H}
    {D₁ : M₁ → ℝ≥0∞} (hLe : M₁ ≤ M₂) (hT₁ : StarProjection.IsTypeII1Factor M₁ D₁)
    {τ₁ : M₁ →ₚ[ℂ] ℂ} (hτ₁ : τ₁.IsTracialState)
    {τ₂ : M₂ →ₚ[ℂ] ℂ} (hτ₂ : τ₂.IsTracialState) (hτ₂_faith : τ₂.IsFaithful)
    {z : M₂} (hz : IsStarProjection z) (hz0 : z ≠ 0)
    (hcomm : ∀ x : M₁, inclusion hLe x * z = z * inclusion hLe x) (x : M₁) :
    τ₂ (inclusion hLe x * z) = τ₂ z * τ₁ x := by
  have hz_nn : (0 : ℂ) ≤ τ₂ z := by
    have : z = star z * z := by rw [hz.isSelfAdjoint.star_eq, hz.isIdempotentElem.eq]
    rw [this]; exact τ₂.map_nonneg (star_mul_self_nonneg z)
  have hz_ne : τ₂ z ≠ 0 := fun h0 ↦
    hz0 (hτ₂_faith z (by rwa [hz.isSelfAdjoint.star_eq, hz.isIdempotentElem.eq]))
  have hz_re_pos : 0 < (τ₂ z).re := by
    have hle : 0 ≤ (τ₂ z).re := (Complex.le_def.mp hz_nn).1
    have him : (τ₂ z).im = 0 := (Complex.le_def.mp hz_nn).2.symm
    exact hle.lt_of_ne' fun h ↦ hz_ne (Complex.ext h him)
  have hz_eq_re : τ₂ z = ((τ₂ z).re : ℂ) := Complex.ext rfl (Complex.le_def.mp hz_nn).2.symm
  let L : M₁ →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ (τ₂ z)⁻¹ * τ₂ (inclusion hLe a * z)
      map_add' := fun a b ↦ by rw [sah_add (inclusion hLe), add_mul, plm_add τ₂, mul_add]
      map_smul' := fun c a ↦ by
        rw [sah_smul (inclusion hLe), smul_mul_assoc, plm_smul τ₂]
        simp only [RingHom.id_apply, smul_eq_mul]; ring }
  have hL_pos : ∀ a : M₁, 0 ≤ a → 0 ≤ L a := fun a ha ↦ by
    have hinv_nn : (0 : ℂ) ≤ (τ₂ z)⁻¹ := by
      rw [hz_eq_re, ← Complex.ofReal_inv, Complex.le_def]
      exact ⟨inv_nonneg.mpr hz_re_pos.le, rfl⟩
    refine AddSubmonoid.closure_induction ?_ (by rw [map_zero])
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_nonneg hx hy)
      (StarOrderedRing.nonneg_iff.mp ha)
    rintro _ ⟨b, rfl⟩
    have hprod : inclusion hLe (star b * b) * z =
        star (inclusion hLe b * z) * (inclusion hLe b * z) := by
      rw [star_mul, hz.isSelfAdjoint.star_eq, sah_mul (inclusion hLe), sah_star (inclusion hLe)]
      calc (star (inclusion hLe b) * inclusion hLe b) * z
          = (star (inclusion hLe b) * inclusion hLe b) * (z * z) := by rw [hz.isIdempotentElem.eq]
        _ = (star (inclusion hLe b) * (inclusion hLe b * z)) * z := by simp only [mul_assoc]
        _ = (star (inclusion hLe b) * (z * inclusion hLe b)) * z := by rw [hcomm b]
        _ = ((star (inclusion hLe b) * z) * inclusion hLe b) * z := by simp only [mul_assoc]
        _ = ((z * star (inclusion hLe b)) * inclusion hLe b) * z := by
              rw [← sah_star (inclusion hLe) b, hcomm (star b)]
        _ = (z * star (inclusion hLe b)) * (inclusion hLe b * z) := by simp only [mul_assoc]
    exact mul_nonneg hinv_nn (by rw [hprod]; exact τ₂.map_nonneg (star_mul_self_nonneg _))
  let ψ : M₁ →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ L hL_pos
  have hψ_tr : ψ.IsTracialState := by
    refine ⟨?_, fun a b ↦ ?_⟩
    · change (τ₂ z)⁻¹ * τ₂ (inclusion hLe 1 * z) = 1
      rw [sah_one (inclusion hLe), one_mul, inv_mul_cancel₀ hz_ne]
    · change (τ₂ z)⁻¹ * τ₂ (inclusion hLe (a * b) * z) =
        (τ₂ z)⁻¹ * τ₂ (inclusion hLe (b * a) * z)
      congr 1; rw [sah_mul (inclusion hLe) a b, sah_mul (inclusion hLe) b a]
      calc τ₂ (inclusion hLe a * inclusion hLe b * z)
          = τ₂ (inclusion hLe a * (inclusion hLe b * z)) := by rw [mul_assoc]
        _ = τ₂ (inclusion hLe a * (z * inclusion hLe b)) := by rw [hcomm b]
        _ = τ₂ ((inclusion hLe a * z) * inclusion hLe b) := by rw [mul_assoc]
        _ = τ₂ (inclusion hLe b * (inclusion hLe a * z)) :=
            hτ₂.map_mul_comm (inclusion hLe a * z) (inclusion hLe b)
        _ = τ₂ (inclusion hLe b * inclusion hLe a * z) := by rw [mul_assoc]
  have hx := congrArg (fun f : M₁ →ₚ[ℂ] ℂ ↦ f x)
    (eq_of_isTracialState_of_isTypeII1Factor hT₁ hψ_tr hτ₁)
  change (τ₂ z)⁻¹ * τ₂ (inclusion hLe x * z) = τ₁ x at hx
  calc τ₂ (inclusion hLe x * z)
      = τ₂ z * ((τ₂ z)⁻¹ * τ₂ (inclusion hLe x * z)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
    _ = τ₂ z * τ₁ x := by rw [hx]

/-- Symmetric partial-isometry equivalence $e_1 \sim Q \cdot r_Q$ in $M_2$ from the relations
$e_1 Q e_1 = s\, e_1$ and $Q e_1 Q = s\, (Q r_Q)$. -/
private lemma exists_partialIsometry_e₁_corner {M : Type*} [Ring M] [StarRing M] [Algebra ℂ M]
    [StarModule ℂ M] {e Q rQ : M} (he : IsStarProjection e) (hQ : IsStarProjection Q)
    {s : ℝ} (hs : 0 < s) (heQe : e * Q * e = (s : ℂ) • e)
    (hQeQ : Q * e * Q = (s : ℂ) • (Q * rQ)) :
    ∃ u : M, star u * u = e ∧ u * star u = Q * rQ := by
  let c : ℝ := (Real.sqrt s)⁻¹
  have hsq : c * c * s = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  refine ⟨(c : ℂ) • (Q * e), ?_, ?_⟩
  · rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, star_mul,
      he.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
    calc ((c : ℂ) * (c : ℂ)) • ((e * Q) * (Q * e))
        = ((c * c : ℝ) : ℂ) • (e * (Q * Q) * e) := by push_cast; simp only [mul_assoc]
      _ = ((c * c : ℝ) : ℂ) • ((s : ℂ) • e) := by rw [hQ.isIdempotentElem.eq, heQe]
      _ = ((c * c * s : ℝ) : ℂ) • e := by rw [smul_smul]; push_cast; rfl
      _ = e := by rw [hsq, Complex.ofReal_one, one_smul]
  · rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, star_mul,
      he.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
    calc ((c : ℂ) * (c : ℂ)) • ((Q * e) * (e * Q))
        = ((c * c : ℝ) : ℂ) • (Q * (e * e) * Q) := by push_cast; simp only [mul_assoc]
      _ = ((c * c : ℝ) : ℂ) • ((s : ℂ) • (Q * rQ)) := by rw [he.isIdempotentElem.eq, hQeQ]
      _ = ((c * c * s : ℝ) : ℂ) • (Q * rQ) := by rw [smul_smul]; push_cast; rfl
      _ = Q * rQ := by rw [hsq, Complex.ofReal_one, one_smul]

/-- Transfer finiteness of `b * z` to `a * z` inside `M₂` when `a ≲ b` in `R` and `z ∈ M₁' ∩ M₂`. -/
private lemma isFiniteProjection_mul_comm_of_subequiv {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {R : VonNeumannAlgebra H}
    {M₁ M₂ : VonNeumannAlgebra K} (hLe : M₁ ≤ M₂) (eG₁ : R →⋆ₐ[ℂ] M₁)
    {a b : R} (ha : IsStarProjection a) (hsub : StarProjection.MurrayVonNeumannSubequiv a b)
    {z : M₂} (hz : IsStarProjection z)
    (hcomm : ∀ x : M₁, inclusion hLe x * z = z * inclusion hLe x)
    (hbz_fin : StarProjection.IsFiniteProjection (inclusion hLe (eG₁ b) * z)) :
    StarProjection.IsFiniteProjection (inclusion hLe (eG₁ a) * z) := by
  let inc₁₂ := inclusion hLe
  let r : R := hsub.subproj
  have hr_proj : IsStarProjection r := hsub.isStarProjection_subproj
  have hrb : StarProjection.ProjLe r b := hsub.projLe_subproj
  let w : R := hsub.murrayVonNeumannEquiv_subproj.witness
  have hw := hsub.murrayVonNeumannEquiv_subproj.witness_spec
  let A : M₂ := inc₁₂ (eG₁ a)
  let B : M₂ := inc₁₂ (eG₁ b)
  let Rz : M₂ := inc₁₂ (eG₁ r)
  let W : M₂ := inc₁₂ (eG₁ w)
  have hA_proj : IsStarProjection A :=
    isStarProjection_starAlgHom inc₁₂ (isStarProjection_starAlgHom eG₁ ha)
  have hRz_proj : IsStarProjection Rz :=
    isStarProjection_starAlgHom inc₁₂ (isStarProjection_starAlgHom eG₁ hr_proj)
  have hRz_le : StarProjection.ProjLe (Rz * z) (B * z) := by
    change (Rz * z) * (B * z) = Rz * z
    calc (Rz * z) * (B * z) = Rz * (z * B) * z := by simp only [mul_assoc]
      _ = Rz * (B * z) * z := by rw [← hcomm (eG₁ b)]
      _ = (Rz * B) * (z * z) := by simp only [mul_assoc]
      _ = Rz * z := by
          rw [hz.isIdempotentElem.eq]; congr 1
          change inc₁₂ (eG₁ r) * inc₁₂ (eG₁ b) = inc₁₂ (eG₁ r)
          rw [← sah_mul inc₁₂, ← sah_mul eG₁, hrb]
  have hRz_fin : StarProjection.IsFiniteProjection (Rz * z) :=
    isFiniteProjection_of_projLe hbz_fin
      (isStarProjection_mul_comm hRz_proj hz (hcomm (eG₁ r))) hRz_le
  have hV_eq : StarProjection.MurrayVonNeumannEquiv (Rz * z) (A * z) := by
    refine ⟨star W * z, ?_, ?_⟩
    · rw [star_mul, star_star, hz.isSelfAdjoint.star_eq]
      calc (z * W) * (star W * z) = z * (W * star W) * z := by simp only [mul_assoc]
        _ = z * Rz * z := by
            congr 2; change inc₁₂ (eG₁ w) * star (inc₁₂ (eG₁ w)) = inc₁₂ (eG₁ r)
            rw [← sah_star inc₁₂, ← sah_star eG₁, ← sah_mul inc₁₂, ← sah_mul eG₁, hw.2]
        _ = Rz * (z * z) := by rw [← hcomm (eG₁ r), mul_assoc]
        _ = Rz * z := by rw [hz.isIdempotentElem.eq]
    · rw [star_mul, star_star, hz.isSelfAdjoint.star_eq]
      calc (star W * z) * (z * W) = star W * (z * z) * W := by simp only [mul_assoc]
        _ = star W * z * W := by rw [hz.isIdempotentElem.eq]
        _ = (star W * W) * z := by rw [mul_assoc, ← hcomm (eG₁ w), ← mul_assoc]
        _ = A * z := by
            congr 1; change star (inc₁₂ (eG₁ w)) * inc₁₂ (eG₁ w) = inc₁₂ (eG₁ a)
            rw [← sah_star inc₁₂, ← sah_star eG₁, ← sah_mul inc₁₂, ← sah_mul eG₁, hw.1]
  exact isFiniteProjection_of_murrayVonNeumannEquiv hRz_fin
    (isStarProjection_mul_comm hA_proj hz (hcomm (eG₁ a))) hV_eq

/-- Partition-of-unity proof that the basic construction $M_2$ is projection-finite given the
two corner partial isometries $u_1, u_2 \in M_2$ from $e_1$ onto $P r_P$ and $P' r_{P'}$. -/
private lemma basicConstruction_isProjectionFinite_of_u {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {R : VonNeumannAlgebra H} {D : R → ℝ≥0∞}
    (hR_II1 : StarProjection.IsTypeII1Factor R D)
    {M₁ : VonNeumannAlgebra K} {Ω : K} (hΩ : IsTracialCyclicVector M₁ Ω)
    (eG₁ : R →⋆ₐ[ℂ] M₁) {A₀ : VonNeumannAlgebra K} {D₀ : A₀ → ℝ≥0∞}
    (hA₀M₁ : A₀ ≤ M₁) (hA₀_II1 : StarProjection.IsTypeII1Factor A₀ D₀)
    {t : ℝ} (ht_pos : 0 < t) (ht_half : t ≤ 1 / 2)
    {p p' : R} (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hpp' : p * p' = 0) (hadd : p + p' = 1)
    (hDp : D p = ENNReal.ofReal t) (hDp' : D p' = ENNReal.ofReal (1 - t))
    {rPM₂ rP'M₂ : basicConstructionVNA hΩ hA₀M₁}
    (hrPM₂_proj : IsStarProjection rPM₂) (hrP'M₂_proj : IsStarProjection rP'M₂)
    (hrP_comm : ∀ x : M₁, inclusion (le_basicConstructionVNA hΩ hA₀M₁) x * rPM₂ =
      rPM₂ * inclusion (le_basicConstructionVNA hΩ hA₀M₁) x)
    (hrP'_comm : ∀ x : M₁, inclusion (le_basicConstructionVNA hΩ hA₀M₁) x * rP'M₂ =
      rP'M₂ * inclusion (le_basicConstructionVNA hΩ hA₀M₁) x)
    (hrPM₂_add : rPM₂ + rP'M₂ = 1) (hrPM₂_mul : rPM₂ * rP'M₂ = 0)
    (u₁ u₂ : basicConstructionVNA hΩ hA₀M₁)
    (hu₁ : star u₁ * u₁ = ⟨basicConstructionProj hΩ hA₀M₁,
        basicConstructionProj_mem_basicConstructionVNA hΩ hA₀M₁⟩ ∧
      u₁ * star u₁ = inclusion (le_basicConstructionVNA hΩ hA₀M₁) (eG₁ p) * rPM₂)
    (hu₂ : star u₂ * u₂ = ⟨basicConstructionProj hΩ hA₀M₁,
        basicConstructionProj_mem_basicConstructionVNA hΩ hA₀M₁⟩ ∧
      u₂ * star u₂ = inclusion (le_basicConstructionVNA hΩ hA₀M₁) (eG₁ p') * rP'M₂) :
    StarProjection.IsProjectionFinite (basicConstructionVNA hΩ hA₀M₁) := by
  have : Nontrivial K := ⟨⟨Ω, 0, fun h0 ↦ by have h := hΩ.norm_eq_one; simp [h0] at h⟩⟩
  let M₂ := basicConstructionVNA hΩ hA₀M₁
  let inc₁₂ : M₁ →⋆ₐ[ℂ] M₂ := inclusion (le_basicConstructionVNA hΩ hA₀M₁)
  let PM₂ : M₂ := inc₁₂ (eG₁ p)
  let P'M₂ : M₂ := inc₁₂ (eG₁ p')
  have hPM₂_proj : IsStarProjection PM₂ :=
    isStarProjection_starAlgHom inc₁₂ (isStarProjection_starAlgHom eG₁ hp)
  have hP'M₂_proj : IsStarProjection P'M₂ :=
    isStarProjection_starAlgHom inc₁₂ (isStarProjection_starAlgHom eG₁ hp')
  have hA₀_fin : StarProjection.IsProjectionFinite A₀ := hA₀_II1.2.2.1.isFiniteProjection_of_lt_top
    (IsStarProjection.one A₀) (by rw [hA₀_II1.apply_one_eq_one]; exact ENNReal.one_lt_top)
  have he₁_fin : StarProjection.IsFiniteProjection
      (⟨basicConstructionProj hΩ hA₀M₁, basicConstructionProj_mem_basicConstructionVNA hΩ hA₀M₁⟩ :
        M₂) := isFiniteProjection_basicConstructionProj_basicConstructionVNA hΩ hA₀M₁ hA₀_fin
  have hq₁₁_fin : StarProjection.IsFiniteProjection (PM₂ * rPM₂) :=
    isFiniteProjection_of_murrayVonNeumannEquiv he₁_fin
      (isStarProjection_mul_comm hPM₂_proj hrPM₂_proj (hrP_comm (eG₁ p))) ⟨u₁, hu₁.1, hu₁.2⟩
  have hq₂₂_fin : StarProjection.IsFiniteProjection (P'M₂ * rP'M₂) :=
    isFiniteProjection_of_murrayVonNeumannEquiv he₁_fin
      (isStarProjection_mul_comm hP'M₂_proj hrP'M₂_proj (hrP'_comm (eG₁ p'))) ⟨u₂, hu₂.1, hu₂.2⟩
  have hq₁₂_fin : StarProjection.IsFiniteProjection (PM₂ * rP'M₂) :=
    isFiniteProjection_mul_comm_of_subequiv (le_basicConstructionVNA hΩ hA₀M₁) eG₁ hp
      (murrayVonNeumannSubequiv_of_dim_le hR_II1 hp hp'
        (by rw [hDp, hDp']; exact ENNReal.ofReal_le_ofReal (by linarith)))
      hrP'M₂_proj hrP'_comm hq₂₂_fin
  have hM₂_pc : StarProjection.IsProjectionCentral M₂ :=
    (isFactor_basicConstructionVNA hΩ hA₀M₁
      (isFactor_of_isTypeII1Factor hA₀_II1)).isProjectionCentral
  have hq₂₁_fin : StarProjection.IsFiniteProjection (P'M₂ * rPM₂) := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((1 - t) / t)
    have hDp'_le : D p' ≤ (k : ℝ≥0∞) * D p := by
      rw [hDp', hDp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
      exact ENNReal.ofReal_le_ofReal ((div_lt_iff₀ ht_pos).mp hk).le
    obtain ⟨s, hs_proj, hs_orth, hs_sum, hs_dim⟩ :=
      exists_fin_partition_dim_le hR_II1 hp k p' hp' hDp'_le
    have hsum_eq : ∑ i : Fin k, inc₁₂ (eG₁ (s i)) * rPM₂ = P'M₂ * rPM₂ := by
      rw [← Finset.sum_mul, ← sah_sum inc₁₂, ← sah_sum eG₁, hs_sum]
    rw [← hsum_eq]
    refine isFiniteProjection_finset_sum_of_isProjectionCentral hM₂_pc Finset.univ
      (fun i ↦ inc₁₂ (eG₁ (s i)) * rPM₂) ?_ ?_
    · intro i _
      exact isFiniteProjection_mul_comm_of_subequiv (le_basicConstructionVNA hΩ hA₀M₁) eG₁
        (hs_proj i) (murrayVonNeumannSubequiv_of_dim_le hR_II1 (hs_proj i) hp (hs_dim i))
        hrPM₂_proj hrP_comm hq₁₁_fin
    · intro i _ j _ hij
      calc (inc₁₂ (eG₁ (s i)) * rPM₂) * (inc₁₂ (eG₁ (s j)) * rPM₂)
          = inc₁₂ (eG₁ (s i)) * (rPM₂ * inc₁₂ (eG₁ (s j))) * rPM₂ := by simp only [mul_assoc]
        _ = inc₁₂ (eG₁ (s i)) * (inc₁₂ (eG₁ (s j)) * rPM₂) * rPM₂ := by rw [← hrP_comm]
        _ = (inc₁₂ (eG₁ (s i)) * inc₁₂ (eG₁ (s j))) * (rPM₂ * rPM₂) := by simp only [mul_assoc]
        _ = 0 := by rw [← sah_mul inc₁₂, ← sah_mul eG₁, hs_orth i j hij, sah_zero eG₁,
            sah_zero inc₁₂, zero_mul]
  have hP_fin : StarProjection.IsFiniteProjection PM₂ := by
    have horth : (PM₂ * rPM₂) * (PM₂ * rP'M₂) = 0 := by
      calc (PM₂ * rPM₂) * (PM₂ * rP'M₂) = PM₂ * (rPM₂ * PM₂) * rP'M₂ := by simp only [mul_assoc]
        _ = PM₂ * (PM₂ * rPM₂) * rP'M₂ := by rw [← hrP_comm (eG₁ p)]
        _ = (PM₂ * PM₂) * (rPM₂ * rP'M₂) := by simp only [mul_assoc]
        _ = 0 := by rw [hrPM₂_mul, mul_zero]
    rw [show PM₂ = PM₂ * rPM₂ + PM₂ * rP'M₂ by rw [← mul_add, hrPM₂_add, mul_one]]
    exact isFiniteProjection_add_of_isProjectionCentral hM₂_pc hq₁₁_fin hq₁₂_fin horth
  have hP'_fin : StarProjection.IsFiniteProjection P'M₂ := by
    have horth : (P'M₂ * rPM₂) * (P'M₂ * rP'M₂) = 0 := by
      calc (P'M₂ * rPM₂) * (P'M₂ * rP'M₂) = P'M₂ * (rPM₂ * P'M₂) * rP'M₂ := by simp only [mul_assoc]
        _ = P'M₂ * (P'M₂ * rPM₂) * rP'M₂ := by rw [← hrP_comm (eG₁ p')]
        _ = (P'M₂ * P'M₂) * (rPM₂ * rP'M₂) := by simp only [mul_assoc]
        _ = 0 := by rw [hrPM₂_mul, mul_zero]
    rw [show P'M₂ = P'M₂ * rPM₂ + P'M₂ * rP'M₂ by rw [← mul_add, hrPM₂_add, mul_one]]
    exact isFiniteProjection_add_of_isProjectionCentral hM₂_pc hq₂₁_fin hq₂₂_fin horth
  have hP_add : PM₂ + P'M₂ = 1 := by
    change inc₁₂ (eG₁ p) + inc₁₂ (eG₁ p') = 1
    rw [← sah_add inc₁₂, ← sah_add eG₁, hadd, sah_one eG₁, sah_one inc₁₂]
  have hP_mul : PM₂ * P'M₂ = 0 := by
    change inc₁₂ (eG₁ p) * inc₁₂ (eG₁ p') = 0
    rw [← sah_mul inc₁₂, ← sah_mul eG₁, hpp', sah_zero eG₁, sah_zero inc₁₂]
  rw [StarProjection.isProjectionFinite_iff, ← hP_add]
  exact isFiniteProjection_add_of_isProjectionCentral hM₂_pc hP_fin hP'_fin hP_mul

/-- Evaluate $[M_1 : A_0] = (t(1 - t))^{-1}$ once $M_2$ is projection-finite and the partial
isometries $u_1, u_2 \in M_2$ witness $e_1 \sim P r_P$ and $e_1 \sim P' r_{P'}$. -/
private lemma subfactorIndex_eq_of_u {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {M₁ : VonNeumannAlgebra K} {Ω : K}
    (hΩ : IsTracialCyclicVector M₁ Ω) {A₀ : VonNeumannAlgebra K}
    {D₀ : A₀ → ℝ≥0∞} {D₁ : M₁ → ℝ≥0∞} (hA₀M₁ : A₀ ≤ M₁)
    (hA₀_II1 : StarProjection.IsTypeII1Factor A₀ D₀)
    (hM₁_II1 : StarProjection.IsTypeII1Factor M₁ D₁)
    (hM₂_fin : StarProjection.IsProjectionFinite (basicConstructionVNA hΩ hA₀M₁))
    {t : ℝ} {P P' : M₁}
    (hvecP : vectorTrace M₁ Ω P = (t : ℂ))
    (hvecP' : vectorTrace M₁ Ω P' = ((1 - t : ℝ) : ℂ))
    {rPM₂ rP'M₂ : basicConstructionVNA hΩ hA₀M₁}
    (hrPM₂_proj : IsStarProjection rPM₂) (hrP'M₂_proj : IsStarProjection rP'M₂)
    (hrP_comm : ∀ x : M₁, inclusion (le_basicConstructionVNA hΩ hA₀M₁) x * rPM₂ =
      rPM₂ * inclusion (le_basicConstructionVNA hΩ hA₀M₁) x)
    (hrP'_comm : ∀ x : M₁, inclusion (le_basicConstructionVNA hΩ hA₀M₁) x * rP'M₂ =
      rP'M₂ * inclusion (le_basicConstructionVNA hΩ hA₀M₁) x)
    (hrPM₂_add : rPM₂ + rP'M₂ = 1)
    (u₁ u₂ : basicConstructionVNA hΩ hA₀M₁)
    (hu₁ : star u₁ * u₁ = ⟨basicConstructionProj hΩ hA₀M₁,
        basicConstructionProj_mem_basicConstructionVNA hΩ hA₀M₁⟩ ∧
      u₁ * star u₁ = inclusion (le_basicConstructionVNA hΩ hA₀M₁) P * rPM₂)
    (hu₂ : star u₂ * u₂ = ⟨basicConstructionProj hΩ hA₀M₁,
        basicConstructionProj_mem_basicConstructionVNA hΩ hA₀M₁⟩ ∧
      u₂ * star u₂ = inclusion (le_basicConstructionVNA hΩ hA₀M₁) P' * rP'M₂) :
    subfactorIndex A₀ M₁ = ENNReal.ofReal (t * (1 - t))⁻¹ := by
  let M₂ := basicConstructionVNA hΩ hA₀M₁
  let e₁M₂ : M₂ := ⟨basicConstructionProj hΩ hA₀M₁,
    basicConstructionProj_mem_basicConstructionVNA hΩ hA₀M₁⟩
  have he₁M₂_proj : IsStarProjection e₁M₂ :=
    ⟨Subtype.ext (isStarProjection_basicConstructionProj hΩ hA₀M₁).isIdempotentElem.eq,
     Subtype.ext (isStarProjection_basicConstructionProj hΩ hA₀M₁).isSelfAdjoint.star_eq⟩
  obtain ⟨D₂, hM₂_II1⟩ :=
    exists_isTypeII1Factor_basicConstructionVNA hΩ hA₀M₁ hA₀_II1 hM₁_II1 hM₂_fin
  obtain ⟨τ₂, hτ₂_tr, hτ₂_faith, -, -⟩ :=
    exists_normal_faithful_tracialState_of_isTypeII1Factor hM₂_II1
  have hrP_ne : rPM₂ ≠ 0 := fun h0 ↦ by
    have h1 : τ₂ (star e₁M₂ * e₁M₂) = 0 := by
      rw [he₁M₂_proj.isSelfAdjoint.star_eq, he₁M₂_proj.isIdempotentElem.eq]; dsimp only [e₁M₂]
      rw [← hu₁.1, hτ₂_tr.map_mul_comm, hu₁.2, h0, mul_zero, plm_zero τ₂]
    exact basicConstructionProj_ne_zero hΩ hA₀M₁ (congrArg Subtype.val (hτ₂_faith e₁M₂ h1))
  have hrP'_ne : rP'M₂ ≠ 0 := fun h0 ↦ by
    have h1 : τ₂ (star e₁M₂ * e₁M₂) = 0 := by
      rw [he₁M₂_proj.isSelfAdjoint.star_eq, he₁M₂_proj.isIdempotentElem.eq]; dsimp only [e₁M₂]
      rw [← hu₂.1, hτ₂_tr.map_mul_comm, hu₂.2, h0, mul_zero, plm_zero τ₂]
    exact basicConstructionProj_ne_zero hΩ hA₀M₁ (congrArg Subtype.val (hτ₂_faith e₁M₂ h1))
  have hτ₂_e₁_eq₁ : τ₂ e₁M₂ = τ₂ rPM₂ * (t : ℂ) := by
    calc τ₂ e₁M₂ = τ₂ (star u₁ * u₁) := by dsimp only [e₁M₂]; rw [hu₁.1]
      _ = τ₂ (u₁ * star u₁) := hτ₂_tr.map_mul_comm (star u₁) u₁
      _ = τ₂ (inclusion (le_basicConstructionVNA hΩ hA₀M₁) P * rPM₂) := by rw [hu₁.2]
      _ = τ₂ rPM₂ * vectorTrace M₁ Ω P :=
          tracialState_mul_comm_proj_eq (le_basicConstructionVNA hΩ hA₀M₁) hM₁_II1
            hΩ.isTracialState_vectorTrace hτ₂_tr hτ₂_faith hrPM₂_proj hrP_ne hrP_comm P
      _ = τ₂ rPM₂ * (t : ℂ) := by rw [hvecP]
  have hτ₂_e₁_eq₂ : τ₂ e₁M₂ = τ₂ rP'M₂ * ((1 - t : ℝ) : ℂ) := by
    calc τ₂ e₁M₂ = τ₂ (star u₂ * u₂) := by dsimp only [e₁M₂]; rw [hu₂.1]
      _ = τ₂ (u₂ * star u₂) := hτ₂_tr.map_mul_comm (star u₂) u₂
      _ = τ₂ (inclusion (le_basicConstructionVNA hΩ hA₀M₁) P' * rP'M₂) := by rw [hu₂.2]
      _ = τ₂ rP'M₂ * vectorTrace M₁ Ω P' :=
          tracialState_mul_comm_proj_eq (le_basicConstructionVNA hΩ hA₀M₁) hM₁_II1
            hΩ.isTracialState_vectorTrace hτ₂_tr hτ₂_faith hrP'M₂_proj hrP'_ne hrP'_comm P'
      _ = τ₂ rP'M₂ * ((1 - t : ℝ) : ℂ) := by rw [hvecP']
  have hre_e₁ : (τ₂ e₁M₂).re = t * (1 - t) := by
    have h1 : (τ₂ e₁M₂).re = (τ₂ rPM₂).re * t := by simpa using congrArg Complex.re hτ₂_e₁_eq₁
    have h2 : (τ₂ e₁M₂).re = (τ₂ rP'M₂).re * (1 - t) := by
      simpa using congrArg Complex.re hτ₂_e₁_eq₂
    have h3 : (τ₂ rPM₂).re + (τ₂ rP'M₂).re = 1 := by
      simpa using congrArg Complex.re (show τ₂ rPM₂ + τ₂ rP'M₂ = 1 by
        rw [← plm_add τ₂, hrPM₂_add, hτ₂_tr.1])
    have hmul : (τ₂ e₁M₂).re * (1 - t) + (τ₂ e₁M₂).re * t =
        ((τ₂ rPM₂).re + (τ₂ rP'M₂).re) * (t * (1 - t)) := by
      calc (τ₂ e₁M₂).re * (1 - t) + (τ₂ e₁M₂).re * t
          = ((τ₂ rPM₂).re * t) * (1 - t) + ((τ₂ rP'M₂).re * (1 - t)) * t := by rw [← h1, ← h2]
        _ = ((τ₂ rPM₂).re + (τ₂ rP'M₂).re) * (t * (1 - t)) := by ring
    rw [h3, one_mul] at hmul
    linarith
  rw [subfactorIndex_eq_of_isProjectionFinite hΩ hA₀M₁ hA₀_II1 hM₁_II1 hM₂_fin hτ₂_tr, hre_e₁]

/-- Two continuous linear maps agreeing on the cyclic orbit $M_1 \Omega$ are equal. -/
private lemma clm_ext_of_isTracialCyclicVector {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {M₁ : VonNeumannAlgebra K} {Ω : K}
    (hΩ : IsTracialCyclicVector M₁ Ω) {S T : K →L[ℂ] K}
    (h : ∀ m : M₁, S (m.1 Ω) = T (m.1 Ω)) : S = T := by
  ext v
  have hv : v ∈ M₁.cyclicSubspace Ω := by rw [isCyclicVector_iff.mp hΩ.isCyclic]; trivial
  have hclosed : IsClosed {w : K | S w = T w} := isClosed_eq S.continuous T.continuous
  refine closure_minimal ?_ hclosed hv
  rintro _ ⟨a, ha, rfl⟩
  exact h ⟨a, ha⟩

/-- Identify the tracial conditional expectation onto `A₀ ≤ M₁` in an abstract tracial cyclic
representation `(K, M₁, Ω, eG₁)`. -/
private lemma tracialCondExp_of_diag_data {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {R : VonNeumannAlgebra H}
    {τ : R →ₚ[ℂ] ℂ} {M₁ : VonNeumannAlgebra K} {Ω : K}
    (hΩ : IsTracialCyclicVector M₁ Ω) (eG₁ : R ≃⋆ₐ[ℂ] M₁)
    (htrace : ∀ x : R, vectorTrace M₁ Ω (eG₁ x) = τ x)
    (ι : R →⋆ₐ[ℂ] R) (E_R : R → R)
    (hτ_ι : ∀ x : R, τ (ι x) = τ x)
    (hτ_ι_mul : ∀ x c : R, τ (ι x * c) = τ (x * E_R c))
    {A₀ : VonNeumannAlgebra K} (hA₀M₁ : A₀ ≤ M₁)
    (hA₀_mem : ∀ T : K →L[ℂ] K, T ∈ A₀ ↔ ∃ x : R, (eG₁ (ι x)).1 = T) (c : R) :
    (tracialCondExp hΩ hA₀M₁ (eG₁ c)).1 = (eG₁ (ι (E_R c))).1 := by
  have hinner : ∀ a b : R, ⟪(eG₁ a).1 Ω, (eG₁ b).1 Ω⟫_ℂ = τ (star a * b) := fun a b ↦ by
    have h1 : ⟪(eG₁ a).1 Ω, (eG₁ b).1 Ω⟫_ℂ = ⟪Ω, (star (eG₁ a) * eG₁ b).1 Ω⟫_ℂ := by
      change ⟪(eG₁ a).1 Ω, (eG₁ b).1 Ω⟫_ℂ = ⟪Ω, (star (eG₁ a).1 * (eG₁ b).1) Ω⟫_ℂ
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have h2 : star (eG₁ a) * eG₁ b = eG₁ (star a * b) :=
      ((eG₁.map_mul' (star a) b).trans (congrArg (· * eG₁ b) (eG₁.map_star' a))).symm
    rw [h1, ← vectorTrace_apply M₁ Ω, h2, htrace]
  have hmem : (eG₁ (ι (E_R c))).1 ∈ A₀ := (hA₀_mem _).mpr ⟨E_R c, rfl⟩
  have hvec : basicConstructionProj hΩ hA₀M₁ ((eG₁ c).1 Ω) = (eG₁ (ι (E_R c))).1 Ω := by
    have hpy_mem : (eG₁ (ι (E_R c))).1 Ω ∈ A₀.cyclicSubspace Ω :=
      subset_closure ⟨(eG₁ (ι (E_R c))).1, hmem, rfl⟩
    rw [basicConstructionProj_def]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hpy_mem fun u hu ↦ ?_
    have hclosed : IsClosed {w : K | ⟪(eG₁ c).1 Ω - (eG₁ (ι (E_R c))).1 Ω, w⟫_ℂ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    refine closure_minimal ?_ hclosed hu
    rintro _ ⟨a, ha, rfl⟩
    rcases (hA₀_mem a).mp ha with ⟨x, hx⟩
    change ⟪(eG₁ c).1 Ω - (eG₁ (ι (E_R c))).1 Ω, a Ω⟫_ℂ = 0
    rw [← hx, inner_eq_zero_symm, inner_sub_right, hinner (ι x) c, hinner (ι x) (ι (E_R c)),
      ← sah_star ι, hτ_ι_mul (star x) c, ← sah_mul ι, hτ_ι (star x * E_R c), sub_self]
  have hsep : ((tracialCondExp hΩ hA₀M₁ (eG₁ c)).1 - (eG₁ (ι (E_R c))).1) Ω = 0 := by
    rw [sub_apply, tracialCondExp_apply_vec hΩ hA₀M₁ (eG₁ c), ← basicConstructionProj_def hΩ hA₀M₁,
      hvec, sub_self]
  have hdiff_mem : (tracialCondExp hΩ hA₀M₁ (eG₁ c)).1 - (eG₁ (ι (E_R c))).1 ∈ M₁ :=
    M₁.sub_mem (hA₀M₁ (tracialCondExp hΩ hA₀M₁ (eG₁ c)).2) (hA₀M₁ hmem)
  exact sub_eq_zero.mp (isSeparatingVector_iff.mp hΩ.isSeparatingVector hdiff_mem hsep)

/-- Verify the right-multiplication projection relations in `basicConstructionVNA hΩ hA₀M₁` on
an abstract Hilbert space `K`. -/
private lemma rightMul_proj_relations_of_diag_data {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {R : VonNeumannAlgebra H}
    {M₁ : VonNeumannAlgebra K} {Ω : K} (hΩ : IsTracialCyclicVector M₁ Ω) (eG₁ : R ≃⋆ₐ[ℂ] M₁)
    {p p' : R} (hp : IsStarProjection p) (hadd : p + p' = 1)
    (ι : R →⋆ₐ[ℂ] R) (hι_comm_p : ∀ x : R, ι x * p = p * ι x)
    {A₀ : VonNeumannAlgebra K} (hA₀M₁ : A₀ ≤ M₁)
    (hA₀_mem : ∀ T : K →L[ℂ] K, T ∈ A₀ ↔ ∃ x : R, (eG₁ (ι x)).1 = T) :
    tracialRightMul hΩ (eG₁ p) ∈ basicConstructionVNA hΩ hA₀M₁ ∧
    IsStarProjection (tracialRightMul hΩ (eG₁ p)) ∧
    tracialRightMul hΩ (eG₁ p') = 1 - tracialRightMul hΩ (eG₁ p) := by
  have hr : ∀ b a : R, tracialRightMul hΩ (eG₁ b) ((eG₁ a).1 Ω) = (eG₁ (a * b)).1 Ω := fun b a ↦ by
    rw [tracialRightMul_apply_orbit hΩ (eG₁ b) (eG₁ a)]
    exact congrArg (fun m : M₁ ↦ m.1 Ω) (eG₁.map_mul' a b).symm
  have hclm : ∀ {S T : K →L[ℂ] K}, (∀ a : R, S ((eG₁ a).1 Ω) = T ((eG₁ a).1 Ω)) → S = T :=
    fun h ↦ clm_ext_of_isTracialCyclicVector hΩ fun m ↦ by
      have hm := eG₁.apply_symm_apply m; rw [← hm]; exact h (eG₁.symm m)
  refine ⟨?_, ?_, ?_⟩
  · rw [← (basicConstructionVNA hΩ hA₀M₁).commutant_commutant]
    intro T hT
    have hT' : T ∈ (basicConstructionVNA hΩ hA₀M₁).commutant := hT.elim id fun h ↦ by
      simpa [star_star] using star_mem (s := (basicConstructionVNA hΩ hA₀M₁).commutant) h
    rcases (mem_commutant_basicConstructionVNA_iff hΩ hA₀M₁).mp hT' with ⟨a, rfl⟩
    rcases (hA₀_mem a.1).mp a.2 with ⟨x, hx⟩
    have ha_eq : inclusion hA₀M₁ a = eG₁ (ι x) := Subtype.ext hx.symm
    refine hclm fun b ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      ha_eq, hr, hr, hr, hr, mul_assoc, mul_assoc, hι_comm_p x]
  · refine ⟨?_, ?_⟩
    · change tracialRightMul hΩ (eG₁ p) * tracialRightMul hΩ (eG₁ p) = tracialRightMul hΩ (eG₁ p)
      exact hclm fun a ↦ by rw [mul_apply_eq_comp, hr, hr, mul_assoc, hp.isIdempotentElem.eq]
    · change star (tracialRightMul hΩ (eG₁ p)) = tracialRightMul hΩ (eG₁ p)
      rw [tracialRightMul_star]
      exact congrArg (tracialRightMul hΩ)
        ((eG₁.map_star' p).symm.trans (congrArg eG₁ hp.isSelfAdjoint.star_eq))
  · refine hclm fun a ↦ ?_
    have hap' : a * p' = a - a * p := by
      rw [show p' = 1 - p from eq_sub_of_add_eq' hadd, mul_sub, mul_one]
    have hsub : (eG₁ (a - a * p)).1 = (eG₁ a).1 - (eG₁ (a * p)).1 :=
      congrArg Subtype.val (eG₁.toStarAlgHom.toAlgHom.toLinearMap.map_sub a (a * p))
    rw [sub_apply, one_apply_eq_self, hr, hr, hap', hsub, sub_apply]

/-- Verify the Jones compression relations $e_1 Q e_1 = s e_1$ and $Q e_1 Q = s (Q r_Q)$ on an
abstract Hilbert space `K`. -/
private lemma jonesProj_corner_relation_of_diag_data {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {R : VonNeumannAlgebra H}
    {M₁ : VonNeumannAlgebra K} {Ω : K} (hΩ : IsTracialCyclicVector M₁ Ω) (eG₁ : R ≃⋆ₐ[ℂ] M₁)
    (ι : R →⋆ₐ[ℂ] R) (E_R : R → R) {A₀ : VonNeumannAlgebra K} (hA₀M₁ : A₀ ≤ M₁)
    (hcond_eq : ∀ c : R, (tracialCondExp hΩ hA₀M₁ (eG₁ c)).1 = (eG₁ (ι (E_R c))).1)
    (q : R) (s : ℝ)
    (hq_ER : E_R q = (s : ℂ) • 1)
    (hq_mul : ∀ a : R, q * ι (E_R (q * a)) = (s : ℂ) • (q * a * q)) :
    basicConstructionProj hΩ hA₀M₁ * (eG₁ q).1 * basicConstructionProj hΩ hA₀M₁ =
      (s : ℂ) • basicConstructionProj hΩ hA₀M₁ ∧
    (eG₁ q).1 * basicConstructionProj hΩ hA₀M₁ * (eG₁ q).1 =
      (s : ℂ) • ((eG₁ q).1 * tracialRightMul hΩ (eG₁ q)) := by
  have hclm : ∀ {S T : K →L[ℂ] K}, (∀ a : R, S ((eG₁ a).1 Ω) = T ((eG₁ a).1 Ω)) → S = T :=
    fun h ↦ clm_ext_of_isTracialCyclicVector hΩ fun m ↦ by
      have hm := eG₁.apply_symm_apply m; rw [← hm]; exact h (eG₁.symm m)
  refine ⟨?_, ?_⟩
  · have h1 : (eG₁ (ι (E_R q))).1 = (s : ℂ) • (1 : K →L[ℂ] K) := by
      rw [hq_ER, sah_smul ι, sah_one ι]
      have hsm : eG₁ ((s : ℂ) • (1 : R)) = (s : ℂ) • (1 : M₁) := by
        rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
        exact eG₁.toStarAlgHom.toAlgHom.commutes' (s : ℂ)
      exact congrArg Subtype.val hsm
    rw [basicConstructionProj_mul_mul_basicConstructionProj hΩ hA₀M₁ (eG₁ q), hcond_eq q, h1,
      smul_mul_assoc, one_mul]
  · refine hclm fun a ↦ ?_
    have hqa : (eG₁ q).1 ((eG₁ a).1 Ω) = (eG₁ (q * a)).1 Ω :=
      congrArg (fun m : M₁ ↦ m.1 Ω) (eG₁.map_mul' q a).symm
    have he₁_qa : basicConstructionProj hΩ hA₀M₁ ((eG₁ (q * a)).1 Ω) =
        (eG₁ (ι (E_R (q * a)))).1 Ω := by
      rw [basicConstructionProj_def, ← tracialCondExp_apply_vec hΩ hA₀M₁ (eG₁ (q * a)),
        hcond_eq (q * a)]
    have hmul1 : (eG₁ q).1 ((eG₁ (ι (E_R (q * a)))).1 Ω) = (s : ℂ) • (eG₁ (q * a * q)).1 Ω := by
      have hm : (eG₁ q).1 * (eG₁ (ι (E_R (q * a)))).1 = (s : ℂ) • (eG₁ (q * a * q)).1 := by
        have h : eG₁ q * eG₁ (ι (E_R (q * a))) = (s : ℂ) • eG₁ (q * a * q) := by
          calc eG₁ q * eG₁ (ι (E_R (q * a)))
              = eG₁ (q * ι (E_R (q * a))) := (eG₁.map_mul' q _).symm
            _ = eG₁ ((s : ℂ) • (q * a * q)) := congrArg eG₁ (hq_mul a)
            _ = eG₁ (algebraMap ℂ R (s : ℂ) * (q * a * q)) := by rw [Algebra.smul_def]
            _ = eG₁ (algebraMap ℂ R (s : ℂ)) * eG₁ (q * a * q) := eG₁.map_mul' _ _
            _ = algebraMap ℂ M₁ (s : ℂ) * eG₁ (q * a * q) :=
                congrArg (· * _) (eG₁.toStarAlgHom.toAlgHom.commutes' (s : ℂ))
            _ = (s : ℂ) • eG₁ (q * a * q) := (Algebra.smul_def _ _).symm
        exact congrArg Subtype.val h
      exact congrArg (· Ω) hm
    have hmul2 : (eG₁ q).1 (tracialRightMul hΩ (eG₁ q) ((eG₁ a).1 Ω)) = (eG₁ (q * a * q)).1 Ω := by
      rw [tracialRightMul_apply_orbit hΩ (eG₁ q) (eG₁ a)]
      have h1 : (eG₁ a).1 * (eG₁ q).1 = (eG₁ (a * q)).1 :=
        congrArg Subtype.val (eG₁.map_mul' a q).symm
      have h2 : (eG₁ q).1 * (eG₁ (a * q)).1 = (eG₁ (q * a * q)).1 := by
        rw [mul_assoc]; exact congrArg Subtype.val (eG₁.map_mul' q (a * q)).symm
      rw [h1]; exact congrArg (· Ω) h2
    calc ((eG₁ q).1 * basicConstructionProj hΩ hA₀M₁ * (eG₁ q).1) ((eG₁ a).1 Ω)
        = (eG₁ q).1 (basicConstructionProj hΩ hA₀M₁ ((eG₁ q).1 ((eG₁ a).1 Ω))) := rfl
      _ = (eG₁ q).1 (basicConstructionProj hΩ hA₀M₁ ((eG₁ (q * a)).1 Ω)) := by rw [hqa]
      _ = (eG₁ q).1 ((eG₁ (ι (E_R (q * a)))).1 Ω) := by rw [he₁_qa]
      _ = (s : ℂ) • (eG₁ (q * a * q)).1 Ω := hmul1
      _ = ((s : ℂ) • ((eG₁ q).1 * tracialRightMul hΩ (eG₁ q))) ((eG₁ a).1 Ω) := by
          rw [smul_apply, mul_apply_eq_comp, hmul2]

/-- Evaluate $[M_1 : A_0] = (t(1 - t))^{-1}$ on an abstract tracial cyclic space `K`. -/
private lemma subfactorIndex_eq_of_tracial_diag_data {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {R : VonNeumannAlgebra H} {D : R → ℝ≥0∞}
    (hR_II1 : StarProjection.IsTypeII1Factor R D)
    {τ : R →ₚ[ℂ] ℂ} (hτ_proj : ∀ q : R, IsStarProjection q → τ q = ((D q).toReal : ℂ))
    {M₁ : VonNeumannAlgebra K} {Ω : K} (hΩ : IsTracialCyclicVector M₁ Ω) (eG₁ : R ≃⋆ₐ[ℂ] M₁)
    (htrace : ∀ x : R, vectorTrace M₁ Ω (eG₁ x) = τ x)
    {t : ℝ} (ht_pos : 0 < t) (ht_half : t ≤ 1 / 2)
    {p p' : R} (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hpp' : p * p' = 0) (hadd : p + p' = 1)
    (hDp : D p = ENNReal.ofReal t) (hDp' : D p' = ENNReal.ofReal (1 - t))
    (ι : R →⋆ₐ[ℂ] R) (E_R : R → R)
    (hτ_ι : ∀ x : R, τ (ι x) = τ x)
    (hτ_ι_mul : ∀ x c : R, τ (ι x * c) = τ (x * E_R c))
    (hι_comm_p : ∀ x : R, ι x * p = p * ι x)
    (hER_p : E_R p = (t : ℂ) • 1)
    (hER_p' : E_R p' = ((1 - t : ℝ) : ℂ) • 1)
    (hp_mul_ER : ∀ a : R, p * ι (E_R (p * a)) = (t : ℂ) • (p * a * p))
    (hp'_mul_ER : ∀ a : R, p' * ι (E_R (p' * a)) = ((1 - t : ℝ) : ℂ) • (p' * a * p'))
    {A₀ : VonNeumannAlgebra K} {D₀ : A₀ → ℝ≥0∞} (hA₀M₁ : A₀ ≤ M₁)
    (hA₀_II1 : StarProjection.IsTypeII1Factor A₀ D₀)
    (hA₀_mem : ∀ T : K →L[ℂ] K, T ∈ A₀ ↔ ∃ x : R, (eG₁ (ι x)).1 = T) :
    subfactorIndex A₀ M₁ = ENNReal.ofReal (t * (1 - t))⁻¹ := by
  have ht'_pos : 0 < 1 - t := by linarith
  have hM₁_II1 := isTypeII1Factor_of_starAlgEquiv eG₁ hR_II1
  have hcond_eq := tracialCondExp_of_diag_data hΩ eG₁ htrace ι E_R hτ_ι hτ_ι_mul hA₀M₁ hA₀_mem
  obtain ⟨hrP_mem, hrP_proj, hrP'_eq⟩ :=
    rightMul_proj_relations_of_diag_data hΩ eG₁ hp hadd ι hι_comm_p hA₀M₁ hA₀_mem
  obtain ⟨hePe, hPeP⟩ :=
    jonesProj_corner_relation_of_diag_data hΩ eG₁ ι E_R hA₀M₁ hcond_eq p t hER_p hp_mul_ER
  obtain ⟨heP'e, hP'eP'⟩ :=
    jonesProj_corner_relation_of_diag_data hΩ eG₁ ι E_R hA₀M₁ hcond_eq p' (1 - t) hER_p' hp'_mul_ER
  let M₂ := basicConstructionVNA hΩ hA₀M₁
  let inc₁₂ : M₁ →⋆ₐ[ℂ] M₂ := inclusion (le_basicConstructionVNA hΩ hA₀M₁)
  let e₁M₂ : M₂ :=
    ⟨basicConstructionProj hΩ hA₀M₁, basicConstructionProj_mem_basicConstructionVNA hΩ hA₀M₁⟩
  let rPM₂ : M₂ := ⟨tracialRightMul hΩ (eG₁ p), hrP_mem⟩
  let rP'M₂ : M₂ := ⟨tracialRightMul hΩ (eG₁ p'), hrP'_eq ▸ M₂.sub_mem M₂.one_mem hrP_mem⟩
  have he₁ := isStarProjection_basicConstructionProj hΩ hA₀M₁
  have he₁M₂_proj : IsStarProjection e₁M₂ := ⟨Subtype.ext he₁.1.eq, Subtype.ext he₁.2.star_eq⟩
  have hrPM₂_proj : IsStarProjection rPM₂ :=
    ⟨Subtype.ext hrP_proj.1.eq, Subtype.ext hrP_proj.2.star_eq⟩
  have hrP'_proj : IsStarProjection (tracialRightMul hΩ (eG₁ p')) :=
    hrP'_eq ▸ isStarProjection_one_sub hrP_proj
  have hrP'M₂_proj : IsStarProjection rP'M₂ :=
    ⟨Subtype.ext hrP'_proj.1.eq, Subtype.ext hrP'_proj.2.star_eq⟩
  have hrP_comm : ∀ x : M₁, inc₁₂ x * rPM₂ = rPM₂ * inc₁₂ x :=
    fun x ↦ Subtype.ext (tracialRightMul_mem_commutant hΩ (eG₁ p) x.1 (Or.inl x.2))
  have hrP'_comm : ∀ x : M₁, inc₁₂ x * rP'M₂ = rP'M₂ * inc₁₂ x :=
    fun x ↦ Subtype.ext (tracialRightMul_mem_commutant hΩ (eG₁ p') x.1 (Or.inl x.2))
  have hrPM₂_add : rPM₂ + rP'M₂ = 1 := Subtype.ext <| by
    change tracialRightMul hΩ (eG₁ p) + tracialRightMul hΩ (eG₁ p') = 1; rw [hrP'_eq]; abel
  have hrPM₂_mul : rPM₂ * rP'M₂ = 0 := Subtype.ext <| by
    change tracialRightMul hΩ (eG₁ p) * tracialRightMul hΩ (eG₁ p') = 0
    rw [hrP'_eq, mul_sub, mul_one, hrP_proj.1.eq, sub_self]
  obtain ⟨u₁, hu₁⟩ := exists_partialIsometry_e₁_corner (rQ := rPM₂) he₁M₂_proj
    (isStarProjection_starAlgHom inc₁₂ (isStarProjection_starAlgHom eG₁.toStarAlgHom hp)) ht_pos
    (Subtype.ext hePe) (Subtype.ext hPeP)
  obtain ⟨u₂, hu₂⟩ := exists_partialIsometry_e₁_corner (rQ := rP'M₂) he₁M₂_proj
    (isStarProjection_starAlgHom inc₁₂ (isStarProjection_starAlgHom eG₁.toStarAlgHom hp')) ht'_pos
    (Subtype.ext heP'e) (Subtype.ext hP'eP')
  have hM₂_fin := basicConstruction_isProjectionFinite_of_u hR_II1 hΩ eG₁.toStarAlgHom hA₀M₁
    hA₀_II1 ht_pos ht_half hp hp' hpp' hadd hDp hDp' hrPM₂_proj hrP'M₂_proj hrP_comm hrP'_comm
    hrPM₂_add hrPM₂_mul u₁ u₂ hu₁ hu₂
  have hvecP : vectorTrace M₁ Ω (eG₁ p) = (t : ℂ) := by
    rw [htrace p, hτ_proj p hp, hDp, ENNReal.toReal_ofReal ht_pos.le]
  have hvecP' : vectorTrace M₁ Ω (eG₁ p') = ((1 - t : ℝ) : ℂ) := by
    rw [htrace p', hτ_proj p' hp', hDp', ENNReal.toReal_ofReal ht'_pos.le]
  exact subfactorIndex_eq_of_u hΩ hA₀M₁ hA₀_II1 hM₁_II1 hM₂_fin hvecP hvecP'
    hrPM₂_proj hrP'M₂_proj hrP_comm hrP'_comm hrPM₂_add u₁ u₂ hu₁ hu₂

private lemma inner_gns_comp_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H}
    {τ : R →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (ι : R →⋆ₐ[ℂ] R) (x b₁ b₂ : R) :
    ⟪τ.toGNS b₁, (τ.gnsStarAlgHom.comp ι) x (τ.toGNS b₂)⟫_ℂ = τ (ι x * (b₂ * star b₁)) := by
  rw [show (τ.gnsStarAlgHom.comp ι) x (τ.toGNS b₂) = τ.toGNS (ι x * b₂) from
    gnsStarAlgHom_apply_toGNS τ (ι x) b₂, inner_toGNS τ b₁ (ι x * b₂),
    hτ_tr.map_mul_comm (star b₁) (ι x * b₂), mul_assoc]

/-- Bicommutant closure of the range of $\pi_\tau \circ \iota$ on $L^2(R, \tau)$. -/
private lemma centralizer_centralizer_gns_comp {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H}
    {τ : R →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hτ_faith : τ.IsFaithful)
    (hτ_approx : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : R, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    (ι : R →⋆ₐ[ℂ] R) (E_R : R → R)
    (hι_norm : ∀ x : R, ‖ι x‖ = ‖x‖)
    (hτ_ι_mul : ∀ x c : R, τ (ι x * c) = τ (x * E_R c)) :
    (((τ.gnsStarAlgHom.comp ι).range : StarSubalgebra ℂ (τ.GNS →L[ℂ] τ.GNS)) :
        Set (τ.GNS →L[ℂ] τ.GNS)).centralizer.centralizer =
      ((τ.gnsStarAlgHom.comp ι).range : Set (τ.GNS →L[ℂ] τ.GNS)) := by
  let π : R →⋆ₐ[ℂ] (τ.GNS →L[ℂ] τ.GNS) := τ.gnsStarAlgHom.comp ι
  have hπ_norm : ∀ a : R, ‖π a‖ = ‖a‖ := fun a ↦ by
    change ‖τ.gnsStarAlgHom (ι a)‖ = ‖a‖
    rw [norm_gnsStarAlgHom hτ_faith (ι a), hι_norm a]
  refine centralizer_centralizer_eq_of_isometric_wot_ball π hπ_norm τ.denseRange_toGNS ?_
  rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩ ε hε
  let d : R := E_R (b₂ * star b₁)
  have hd1 : 0 < ‖d‖ + 1 := by linarith [norm_nonneg d]
  obtain ⟨n, η, hη⟩ := hτ_approx (ε / (‖d‖ + 1)) (div_pos hε hd1)
  refine ⟨n, η, fun j ↦ d.1 (η j), fun x ↦ ?_⟩
  rw [inner_gns_comp_eq hτ_tr ι x b₁ b₂, hτ_ι_mul x (b₂ * star b₁)]
  calc ‖τ (x * d) - ∑ j : Fin n, ⟪η j, ((x * d : R) : H →L[ℂ] H) (η j)⟫_ℂ‖
      ≤ (ε / (‖d‖ + 1)) * ‖x * d‖ := hη (x * d)
    _ ≤ (ε / (‖d‖ + 1)) * (‖x‖ * ‖d‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (div_pos hε hd1).le
    _ ≤ (ε / (‖d‖ + 1)) * (‖x‖ * (‖d‖ + 1)) := by gcongr; linarith
    _ = ε * ‖x‖ := by field_simp [hd1.ne']

private lemma vectorTrace_gnsStarAlgEquiv {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H}
    {τ : R →ₚ[ℂ] ℂ} (hτ_faith : τ.IsFaithful)
    (hτ_approx : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : R, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) (x : R) :
    vectorTrace (gnsVonNeumannAlgebra hτ_faith hτ_approx) τ.gnsVector
      (gnsStarAlgEquiv hτ_faith hτ_approx x) = τ x := by
  have hv1 : τ.gnsVector = τ.toGNS 1 := by
    rw [← gnsStarAlgHom_apply_gnsVector τ 1, sah_one τ.gnsStarAlgHom, one_apply_eq_self]
  rw [vectorTrace_apply, gnsStarAlgEquiv_apply hτ_faith hτ_approx x,
    gnsStarAlgHom_apply_gnsVector τ x, hv1, inner_toGNS τ 1 x, star_one, one_mul]

/-- The diagonal image of `R` under `π_τ ∘ ι` as a concrete `VonNeumannAlgebra τ.GNS`. -/
private noncomputable def gnsDiagVNA {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H}
    {τ : R →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hτ_faith : τ.IsFaithful)
    (hτ_approx : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : R, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    (ι : R →⋆ₐ[ℂ] R) (E_R : R → R)
    (hι_norm : ∀ x : R, ‖ι x‖ = ‖x‖)
    (hτ_ι_mul : ∀ x c : R, τ (ι x * c) = τ (x * E_R c)) :
    VonNeumannAlgebra τ.GNS where
  toStarSubalgebra := (τ.gnsStarAlgHom.comp ι).range
  centralizer_centralizer' :=
    centralizer_centralizer_gns_comp hτ_tr hτ_faith hτ_approx ι E_R hι_norm hτ_ι_mul

private lemma mem_gnsDiagVNA_iff {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H}
    {τ : R →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hτ_faith : τ.IsFaithful)
    (hτ_approx : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : R, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    (ι : R →⋆ₐ[ℂ] R) (E_R : R → R)
    (hι_norm : ∀ x : R, ‖ι x‖ = ‖x‖)
    (hτ_ι_mul : ∀ x c : R, τ (ι x * c) = τ (x * E_R c)) (T : τ.GNS →L[ℂ] τ.GNS) :
    T ∈ gnsDiagVNA hτ_tr hτ_faith hτ_approx ι E_R hι_norm hτ_ι_mul ↔
      ∃ x : R, (gnsStarAlgEquiv hτ_faith hτ_approx (ι x)).1 = T :=
  ⟨by rintro ⟨x, rfl⟩; exact ⟨x, gnsStarAlgEquiv_apply hτ_faith hτ_approx (ι x)⟩,
   by rintro ⟨x, rfl⟩; exact ⟨x, (gnsStarAlgEquiv_apply hτ_faith hτ_approx (ι x)).symm⟩⟩

private lemma gnsDiagVNA_le {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H}
    {τ : R →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hτ_faith : τ.IsFaithful)
    (hτ_approx : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : R, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    (ι : R →⋆ₐ[ℂ] R) (E_R : R → R)
    (hι_norm : ∀ x : R, ‖ι x‖ = ‖x‖)
    (hτ_ι_mul : ∀ x c : R, τ (ι x * c) = τ (x * E_R c)) :
    gnsDiagVNA hτ_tr hτ_faith hτ_approx ι E_R hι_norm hτ_ι_mul ≤
      gnsVonNeumannAlgebra hτ_faith hτ_approx := by
  intro T hT
  rcases (mem_gnsDiagVNA_iff hτ_tr hτ_faith hτ_approx ι E_R hι_norm hτ_ι_mul T).mp hT with ⟨x, rfl⟩
  exact (gnsStarAlgEquiv hτ_faith hτ_approx (ι x)).2

/-- Canonical $*$-isomorphism $R \simeq_{\star\mathrm{-alg}} \mathrm{gnsDiagVNA}$. -/
private noncomputable def gnsDiagStarAlgEquiv {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H}
    {τ : R →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hτ_faith : τ.IsFaithful)
    (hτ_approx : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : R, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    (ι : R →⋆ₐ[ℂ] R) (E_R : R → R)
    (hι_norm : ∀ x : R, ‖ι x‖ = ‖x‖)
    (hτ_ι_mul : ∀ x c : R, τ (ι x * c) = τ (x * E_R c)) :
    R ≃⋆ₐ[ℂ] gnsDiagVNA hτ_tr hτ_faith hτ_approx ι E_R hι_norm hτ_ι_mul :=
  let π := τ.gnsStarAlgHom.comp ι
  StarAlgEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨π x, ⟨x, rfl⟩⟩
       map_one' := Subtype.ext π.map_one'
       map_mul' := fun x y ↦ Subtype.ext (π.map_mul' x y)
       map_zero' := Subtype.ext π.map_zero'
       map_add' := fun x y ↦ Subtype.ext (π.map_add' x y)
       commutes' := fun c ↦ Subtype.ext (π.commutes c)
       map_star' := fun x ↦ Subtype.ext (π.map_star' x) } :
      R →⋆ₐ[ℂ] gnsDiagVNA hτ_tr hτ_faith hτ_approx ι E_R hι_norm hτ_ι_mul)
    ⟨fun x y h ↦ by
        have hιxy : ι x = ι y := gnsStarAlgHom_injective hτ_faith (congrArg Subtype.val h)
        have h0 : ‖x - y‖ = 0 := by
          rw [← hι_norm (x - y), sah_sub ι x y, hιxy, sub_self, norm_zero]
        exact sub_eq_zero.mp (norm_eq_zero.mp h0),
     fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- Evaluate the index $[M_1 : A_0] = (t(1 - t))^{-1}$ of `gnsDiagVNA` inside
`gnsVonNeumannAlgebra`. -/
private lemma subfactorIndex_gnsDiagVNA {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H} {D : R → ℝ≥0∞}
    (hR_II1 : StarProjection.IsTypeII1Factor R D)
    {τ : R →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hτ_faith : τ.IsFaithful)
    (hτ_proj : ∀ q : R, IsStarProjection q → τ q = ((D q).toReal : ℂ))
    (hτ_approx : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : R, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    {t : ℝ} (ht_pos : 0 < t) (ht_half : t ≤ 1 / 2)
    {p p' : R} (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hpp' : p * p' = 0) (hadd : p + p' = 1)
    (hDp : D p = ENNReal.ofReal t) (hDp' : D p' = ENNReal.ofReal (1 - t))
    (ι : R →⋆ₐ[ℂ] R) (E_R : R → R)
    (hι_norm : ∀ x : R, ‖ι x‖ = ‖x‖)
    (hτ_ι : ∀ x : R, τ (ι x) = τ x)
    (hτ_ι_mul : ∀ x c : R, τ (ι x * c) = τ (x * E_R c))
    (hι_comm_p : ∀ x : R, ι x * p = p * ι x)
    (hER_p : E_R p = (t : ℂ) • 1)
    (hER_p' : E_R p' = ((1 - t : ℝ) : ℂ) • 1)
    (hp_mul_ER : ∀ a : R, p * ι (E_R (p * a)) = (t : ℂ) • (p * a * p))
    (hp'_mul_ER : ∀ a : R, p' * ι (E_R (p' * a)) = ((1 - t : ℝ) : ℂ) • (p' * a * p')) :
    subfactorIndex (gnsDiagVNA hτ_tr hτ_faith hτ_approx ι E_R hι_norm hτ_ι_mul)
      (gnsVonNeumannAlgebra hτ_faith hτ_approx) = ENNReal.ofReal (t * (1 - t))⁻¹ :=
  subfactorIndex_eq_of_tracial_diag_data hR_II1 hτ_proj
    (isTracialCyclicVector_gnsVector hτ_tr hτ_faith hτ_approx)
    (gnsStarAlgEquiv hτ_faith hτ_approx)
    (vectorTrace_gnsStarAlgEquiv hτ_faith hτ_approx) ht_pos ht_half hp hp' hpp' hadd hDp hDp'
    ι E_R hτ_ι hτ_ι_mul hι_comm_p hER_p hER_p' hp_mul_ER hp'_mul_ER
    (gnsDiagVNA_le hτ_tr hτ_faith hτ_approx ι E_R hι_norm hτ_ι_mul)
    (isTypeII1Factor_of_starAlgEquiv
      (gnsDiagStarAlgEquiv hτ_tr hτ_faith hτ_approx ι E_R hι_norm hτ_ι_mul) hR_II1)
    (mem_gnsDiagVNA_iff hτ_tr hτ_faith hτ_approx ι E_R hι_norm hτ_ι_mul)

/-- Transport a separable Type $\mathrm{II}_1$ subfactor $A_0 \le A_1$ of finite index $N$ with
injective ambient factor $A_1$ to an AFD `JonesSubfactorTower` on $\ell^2(\mathbb{N})$ with
non-vanishing Jones projections and genuine subfactor index $[T_1 : T_0] = N$. -/
private lemma exists_afd_tower_lp_nat_of_subfactor {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {A₀ A₁ : VonNeumannAlgebra H} {D₀ : A₀ → ℝ≥0∞} {D₁ : A₁ → ℝ≥0∞}
    (hLe : A₀ ≤ A₁) (hA₁_inj : A₁.IsInjective)
    (hT₀ : StarProjection.IsTypeII1Factor A₀ D₀) (hT₁ : StarProjection.IsTypeII1Factor A₁ D₁)
    {N : ℝ} (hN_nonneg : 0 ≤ N) (hidx : subfactorIndex A₀ A₁ = ENNReal.ofReal N) :
    ∃ (T : JonesSubfactorTower (lp (fun _ : ℕ ↦ ℂ) 2) N)
      (D₀' : T.alg 0 → ℝ≥0∞) (D₁' : T.alg 1 → ℝ≥0∞),
      (T.alg 1).IsAFD ∧
      StarProjection.IsTypeII1Factor (T.alg 0) D₀' ∧
      StarProjection.IsTypeII1Factor (T.alg 1) D₁' ∧
      (∀ i : ℕ, T.proj i ≠ 0) ∧
      subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal N := by
  have hfin_idx : subfactorIndex A₀ A₁ < ⊤ := hidx ▸ ENNReal.ofReal_lt_top
  have hβ_eq : (subfactorIndex A₀ A₁).toReal = N := by rw [hidx, ENNReal.toReal_ofReal hN_nonneg]
  obtain ⟨-, K, i1, i2, i3, i4, TK, hTK_proj, hTK_idx, eK₁, heK₁⟩ :=
    subfactorIndex_quantization_and_tower hLe hT₀ hT₁ hfin_idx
  generalize _hβ : (subfactorIndex A₀ A₁).toReal = β at TK hTK_proj hTK_idx eK₁ heK₁ hβ_eq
  subst hβ_eq
  have h01 : TK.alg 0 ≤ TK.alg 1 := TK.alg_mono (Nat.zero_le 1)
  let v : A₁ → H →L[ℂ] H := Subtype.val
  let eK₀ : TK.alg 0 ≃⋆ₐ[ℂ] A₀ :=
    { toFun := fun x ↦ ⟨(eK₁ ⟨x.1, h01 x.2⟩ : H →L[ℂ] H), (heK₁ ⟨x.1, h01 x.2⟩).mpr x.2⟩
      invFun := fun y ↦ ⟨(eK₁.symm ⟨y.1, hLe y.2⟩ : K →L[ℂ] K),
        (heK₁ (eK₁.symm ⟨y.1, hLe y.2⟩)).mp (by rw [eK₁.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext <| by
        change (eK₁.symm (eK₁ ⟨x.1, h01 x.2⟩) : K →L[ℂ] K) = x.1; rw [eK₁.symm_apply_apply]
      right_inv := fun y ↦ Subtype.ext <| by
        change (eK₁ (eK₁.symm ⟨y.1, hLe y.2⟩) : H →L[ℂ] H) = y.1; rw [eK₁.apply_symm_apply]
      map_mul' := fun x y ↦ Subtype.ext (congrArg v (eK₁.map_mul' ⟨x.1, h01 x.2⟩ ⟨y.1, h01 y.2⟩))
      map_add' := fun x y ↦ Subtype.ext (congrArg v (eK₁.map_add' ⟨x.1, h01 x.2⟩ ⟨y.1, h01 y.2⟩))
      map_smul' := fun c x ↦ Subtype.ext (congrArg v (eK₁.map_smul' c ⟨x.1, h01 x.2⟩))
      map_star' := fun x ↦ Subtype.ext (congrArg v (eK₁.map_star' ⟨x.1, h01 x.2⟩)) }
  have hTK₀_II1 : ∃ D₀', StarProjection.IsTypeII1Factor (TK.alg 0) D₀' :=
    ⟨_, isTypeII1Factor_of_starAlgEquiv eK₀.symm hT₀⟩
  have hTK₁_II1 : ∃ D₁', StarProjection.IsTypeII1Factor (TK.alg 1) D₁' :=
    ⟨_, isTypeII1Factor_of_starAlgEquiv eK₁.symm hT₁⟩
  have hTK₁_afd : (TK.alg 1).IsAFD :=
    (connes_haagerup_isInjective_iff_isAFD (TK.alg 1)).mp
      (PaperLib.VonNeumannAlgebra.IsInjective.of_starAlgEquiv hA₁_inj eK₁.symm)
  have hK_inf : ¬ FiniteDimensional ℂ K := fun _ ↦ by
    obtain ⟨_, hD₁'⟩ := hTK₁_II1
    exact not_finiteDimensional_of_isTypeII1Factor hD₁'
      (FiniteDimensional.of_injective (TK.alg 1).toSubalgebra.val.toLinearMap Subtype.val_injective)
  obtain ⟨U⟩ := exists_linearIsometryEquiv_lp_nat hK_inf
  let T := JonesSubfactorTower.mapLinearIsometryEquiv U TK
  have hT0 := JonesSubfactorTower.mapLinearIsometryEquiv_alg U TK 0
  have hT1 := JonesSubfactorTower.mapLinearIsometryEquiv_alg U TK 1
  obtain ⟨D₀', hD₀'⟩ : ∃ D : T.alg 0 → ℝ≥0∞, StarProjection.IsTypeII1Factor (T.alg 0) D :=
    hT0.symm ▸ (exists_isTypeII1Factor_mapLinearIsometryEquiv_iff U _).mpr hTK₀_II1
  obtain ⟨D₁', hD₁'⟩ : ∃ D : T.alg 1 → ℝ≥0∞, StarProjection.IsTypeII1Factor (T.alg 1) D :=
    hT1.symm ▸ (exists_isTypeII1Factor_mapLinearIsometryEquiv_iff U _).mpr hTK₁_II1
  exact ⟨T, D₀', D₁', hT1 ▸ hTK₁_afd.mapLinearIsometryEquiv U, hD₀', hD₁', fun i h0 ↦ by
    rw [JonesSubfactorTower.mapLinearIsometryEquiv_proj] at h0
    exact hTK_proj i (U.conjStarAlgEquiv.injective (h0.trans (map_zero _).symm)),
    by rw [hT0, hT1, subfactorIndex_mapLinearIsometryEquiv, hTK_idx]⟩

private lemma exists_afd_jonesSubfactorTower_of_four_le_of_factor {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {R : VonNeumannAlgebra H} {D : R → ℝ≥0∞}
    (hR_inj : R.IsInjective) (hR_II1 : StarProjection.IsTypeII1Factor R D)
    {N : ℝ} (hN : 4 ≤ N) :
    ∃ (T : JonesSubfactorTower (lp (fun _ : ℕ ↦ ℂ) 2) N)
      (D₀ : T.alg 0 → ℝ≥0∞) (D₁ : T.alg 1 → ℝ≥0∞),
      (T.alg 1).IsAFD ∧
      StarProjection.IsTypeII1Factor (T.alg 0) D₀ ∧
      StarProjection.IsTypeII1Factor (T.alg 1) D₁ ∧
      (∀ i : ℕ, T.proj i ≠ 0) ∧
      subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal N := by
  obtain ⟨t, ht_pos, ht_half, ht_prod⟩ := exists_continuous_weight hN
  have ⟨ht_lt_one, ht'_pos⟩ : t < 1 ∧ 0 < 1 - t := ⟨by linarith, by linarith⟩
  obtain ⟨p, hp, hDp⟩ := StarProjection.mem_dimensionRange_iff.mp
    (show ENNReal.ofReal t ∈ StarProjection.dimensionRange R D by
      rw [hR_II1.2.2.2, StarProjection.mem_typeII1Range_iff]
      exact ENNReal.ofReal_le_one.mpr ht_lt_one.le)
  let p' : R := 1 - p
  have hp' : IsStarProjection p' := isStarProjection_one_sub hp
  have hadd : p + p' = 1 := by dsimp only [p']; abel
  have hpp' : p * p' = 0 := by change p * (1 - p) = 0; rw [mul_sub, mul_one, hp.1.eq, sub_self]
  have hp'p : p' * p = 0 := by change (1 - p) * p = 0; rw [sub_mul, one_mul, hp.1.eq, sub_self]
  have hDp' : D p' = ENNReal.ofReal (1 - t) := by
    have hDadd : D p + D p' = 1 := by
      rw [← hR_II1.2.2.1.map_add_of_mul_eq_zero hp hp' hpp', hadd, hR_II1.apply_one_eq_one]
    have hsum : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by
      rw [← ENNReal.ofReal_add ht_pos.le ht'_pos.le, add_sub_cancel, ENNReal.ofReal_one]
    exact (ENNReal.add_right_inj (hDp ▸ ENNReal.ofReal_ne_top)).mp (hDadd.trans (hDp ▸ hsum).symm)
  have hp0 : p ≠ 0 := fun h0 ↦ by
    rw [h0, hR_II1.2.2.1.apply_zero] at hDp; exact (ENNReal.ofReal_pos.mpr ht_pos).ne' hDp.symm
  have hp'0 : p' ≠ 0 := fun h0 ↦ by
    rw [h0, hR_II1.2.2.1.apply_zero] at hDp'; exact (ENNReal.ofReal_pos.mpr ht'_pos).ne' hDp'.symm
  have hcorners := (corner_starAlgEquiv_and_fundamentalGroup_of_isInjective_typeII1 hR_inj hR_II1).1
  obtain ⟨θ₁⟩ := hcorners p hp hp0; obtain ⟨θ₂⟩ := hcorners p' hp' hp'0
  obtain ⟨τ, hτ_tr, hτ_faith, hτ_proj, hτ_approx⟩ :=
    exists_normal_faithful_tracialState_of_isTypeII1Factor hR_II1
  obtain ⟨hτ_ι, hτ_ι_mul⟩ := diagCondExp_trace hR_II1 hτ_tr hτ_proj ht_pos ht_lt_one
    hp hp' hpp' hp'p hadd hDp hDp' θ₁ θ₂
  obtain ⟨hER_p, hER_p'⟩ := diagCondExp_proj_eval hp hp' hpp' hp'p θ₁ θ₂
  let ι := diagEmbed hp hp' hpp' hp'p hadd θ₁.symm θ₂.symm; let E_R := diagCondExp hp hp' t θ₁ θ₂
  have hι_norm := norm_diagEmbed hp hp' hpp' hp'p hadd θ₁.symm θ₂.symm
  have hidx_t := subfactorIndex_gnsDiagVNA hR_II1 hτ_tr hτ_faith hτ_proj hτ_approx
    ht_pos ht_half hp hp' hpp' hadd hDp hDp' ι E_R hι_norm hτ_ι hτ_ι_mul
    (diagEmbed_mul_p_comm hp hp' hpp' hp'p hadd θ₁.symm θ₂.symm) hER_p hER_p'
    (diagCondExp_mul_corner_left hp hp' hpp' hp'p hadd θ₁ θ₂)
    (diagCondExp_mul_corner_right hp hp' hpp' hp'p hadd θ₁ θ₂)
  let _ : TopologicalSpace.SeparableSpace τ.GNS := separableSpace_gns hτ_approx
  exact exists_afd_tower_lp_nat_of_subfactor
    (gnsDiagVNA_le hτ_tr hτ_faith hτ_approx ι E_R hι_norm hτ_ι_mul)
    (PaperLib.VonNeumannAlgebra.IsInjective.of_starAlgEquiv hR_inj
      (gnsStarAlgEquiv hτ_faith hτ_approx))
    (isTypeII1Factor_of_starAlgEquiv
      (gnsDiagStarAlgEquiv hτ_tr hτ_faith hτ_approx ι E_R hι_norm hτ_ι_mul) hR_II1)
    (isTypeII1Factor_of_starAlgEquiv (gnsStarAlgEquiv hτ_faith hτ_approx) hR_II1)
    (by linarith) (by rw [hidx_t, ht_prod, inv_inv])

/-- **Continuous-series AFD Type $\mathrm{II}_1$ subfactor tower realization ($N \ge 4$)**:
for every real $N \ge 4$, there exists a concrete `JonesSubfactorTower` of index $N$ on
$\ell^2(\mathbb{N})$ whose level-$0$ and level-$1$ algebras are hyperfinite Type $\mathrm{II}_1$
factors, with non-vanishing Jones projections and genuine subfactor index $[T_1 : T_0] = N$. -/
theorem exists_afd_jonesSubfactorTower_of_four_le {N : ℝ} (hN : 4 ≤ N) :
    ∃ (T : JonesSubfactorTower (lp (fun _ : ℕ ↦ ℂ) 2) N)
      (D₀ : T.alg 0 → ℝ≥0∞) (D₁ : T.alg 1 → ℝ≥0∞),
      (T.alg 1).IsAFD ∧
      StarProjection.IsTypeII1Factor (T.alg 0) D₀ ∧
      StarProjection.IsTypeII1Factor (T.alg 1) D₁ ∧
      (∀ i : ℕ, T.proj i ≠ 0) ∧
      subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal N := by
  let _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  obtain ⟨R, D, hR_inj, -, hR_II1⟩ := exists_afd_isTypeII1Factor_lp_nat
  exact exists_afd_jonesSubfactorTower_of_four_le_of_factor hR_inj hR_II1 hN

end ContinuousSeries

/-! ### Section 2: Full Unconditional Jones–Popa Subfactor Planar Reconstruction -/

section FullReconstruction

/-- **Unconditional Jones–Popa subfactor planar reconstruction theorem**: for every Jones index
value $N \in \{4\cos^2(\pi/m) : m \ge 3\} \cup [4, \infty)$, there exists a hyperfinite (AFD)
Type $\mathrm{II}_1$ `JonesSubfactorTower` on $\ell^2(\mathbb{N})$ with non-vanishing Jones
projections and genuine subfactor index $[T_1 : T_0] = N$, together with the contrasting non-AFD
Type $\mathrm{II}_1$ free group factor $L(\mathbb{F}_\infty)$, under standard Lean axioms. -/
theorem jones_popa_subfactor_planar_reconstruction_proved :
    (∀ {N : ℝ}, N ∈ TauCeti.TemperleyLieb.jonesIndexValues →
      ∃ (T : JonesSubfactorTower (lp (fun _ : ℕ ↦ ℂ) 2) N)
        (D₀ : T.alg 0 → ℝ≥0∞) (D₁ : T.alg 1 → ℝ≥0∞),
        (T.alg 1).IsAFD ∧
        StarProjection.IsTypeII1Factor (T.alg 0) D₀ ∧
        StarProjection.IsTypeII1Factor (T.alg 1) D₁ ∧
        (∀ i : ℕ, T.proj i ≠ 0) ∧
        subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal N) ∧
    ((∃ D : groupVonNeumannAlgebra (FreeGroup ℕ) → ℝ≥0∞,
        StarProjection.IsTypeII1Factor (groupVonNeumannAlgebra (FreeGroup ℕ)) D) ∧
      ¬ (groupVonNeumannAlgebra (FreeGroup ℕ)).IsAFD) := by
  refine ⟨fun hN ↦ ?_, isTypeII1Factor_and_not_isAFD_groupVonNeumannAlgebra_freeGroup_nat⟩
  rcases TauCeti.TemperleyLieb.mem_jonesIndexValues_iff.mp hN with ⟨m, hm, rfl⟩ | h4
  · exact exists_afd_jonesSubfactorTower_discrete hm
  · exact exists_afd_jonesSubfactorTower_of_four_le h4

/-- **Combined planar algebra tower realization**: for every Jones index value
$N \in \{4\cos^2(\pi/m) : m \ge 3\} \cup [4, \infty)$, exhibits an AFD Type $\mathrm{II}_1$
`JonesSubfactorTower` on $\ell^2(\mathbb{N})$ with non-vanishing Jones projections and genuine
subfactor index $[T_1 : T_0] = N$, together with the compatible family of Temperley–Lieb
$*$-algebra homomorphisms $\mathrm{TL}_k(\sqrt{N}) \to A_0' \cap A_k$ intertwining the strand
inclusions. -/
theorem exists_afd_jonesSubfactorTower_with_tlHom {N : ℝ}
    (hN : N ∈ TauCeti.TemperleyLieb.jonesIndexValues) :
    ∃ (T : JonesSubfactorTower (lp (fun _ : ℕ ↦ ℂ) 2) N)
      (D₀ : T.alg 0 → ℝ≥0∞) (D₁ : T.alg 1 → ℝ≥0∞),
      (T.alg 1).IsAFD ∧
      StarProjection.IsTypeII1Factor (T.alg 0) D₀ ∧
      StarProjection.IsTypeII1Factor (T.alg 1) D₁ ∧
      (∀ i : ℕ, T.proj i ≠ 0) ∧
      subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal N ∧
      ∃ Φ : ∀ k : ℕ,
          TauCeti.TemperleyLieb ℂ (Real.sqrt N : ℂ) k →⋆ₐ[ℂ] higherRelCommutant T k,
        (∀ (k : ℕ) (i : Fin (k - 1)),
          Φ k (TauCeti.TemperleyLieb.e (Real.sqrt N : ℂ) i) =
            (Real.sqrt N : ℂ) •
              (⟨T.proj i.1, jonesProj_mem_higherRelCommutant T (by omega)⟩ :
                higherRelCommutant T k)) ∧
        (∀ (k : ℕ) (x : TauCeti.TemperleyLieb ℂ (Real.sqrt N : ℂ) (k + 1)),
          Φ (k + 2) (TauCeti.TemperleyLieb.strandIncl x) =
            inclusion (higherRelCommutant_mono T (Nat.le_succ (k + 1))) (Φ (k + 1) x)) := by
  obtain ⟨T, D₀, D₁, hAFD, hD₀, hD₁, hproj, hidx⟩ :=
    jones_popa_subfactor_planar_reconstruction_proved.1 hN
  exact ⟨T, D₀, D₁, hAFD, hD₀, hD₁, hproj, hidx, jonesTowerTLHom T,
    fun k i ↦ jonesTowerTLHom_e T k i, fun k x ↦ jonesTowerTLHom_strandIncl T k x⟩

end FullReconstruction

end PaperLib.VonNeumannAlgebra
