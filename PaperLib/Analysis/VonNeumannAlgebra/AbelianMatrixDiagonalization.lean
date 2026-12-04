module

public import PaperLib.Analysis.VonNeumannAlgebra.TypeInMatrix
public import PaperLib.Analysis.OperatorAlgebraClassification.AbelianCorner

import PaperLib.Analysis.VonNeumannAlgebra.CentralTypeDecomposition
import PaperLib.Analysis.OperatorAlgebraClassification.NormalTrace
import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import Mathlib.Order.Zorn

/-!
# Unitary Diagonalization Over Abelian Von Neumann Algebras

Proves (under standard Lean axioms) Kadison's maximal abelian subalgebra projection theorem for
Type $\mathrm{I}_n$ von Neumann algebras and Kadison's unitary diagonalization theorem for normal
matrices over an abelian concrete von Neumann algebra:

* `PaperLib.VonNeumannAlgebra.exists_abelian_proj_in_masa_of_isTypeIn`: every maximal abelian von
  Neumann subalgebra of a Type $\mathrm{I}_n$ concrete von Neumann algebra contains an abelian
  projection of central support $1$.
* `PaperLib.VonNeumannAlgebra.exists_unitary_diagonalization_cstarMatrix_of_isAbelian`: every
  normal $n \times n$ $C^*$-matrix over an abelian concrete von Neumann algebra is unitarily
  equivalent to a diagonal $C^*$-matrix.

## References

* R. V. Kadison, *Diagonalizing Matrices*, Amer. J. Math. 106 (1984), Lemma 3.7 and Theorem 3.19.
-/

open scoped ComplexOrder InnerProductSpace Matrix
open TauCeti StarProjection

namespace PaperLib.VonNeumannAlgebra

open _root_.VonNeumannAlgebra

public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Section 1: Corner, MASA, and Projection-Generation Helpers -/

section CornerHelpers

private lemma isCentral_one_sub {M : VonNeumannAlgebra H} {z : M}
    (hz : IsCentralStarProjection z) : IsCentralStarProjection (1 - z) := by
  have hz1 : ProjLe z (1 : M) := projLe_iff.mpr (mul_one z)
  refine ⟨hz1.isStarProjection_sub hz.1 (.one M), fun x ↦ ?_⟩
  rw [mul_sub, sub_mul, mul_one, one_mul, hz.2 x]

private lemma isCentral_mul {M : VonNeumannAlgebra H} {z w : M}
    (hz : IsCentralStarProjection z) (hw : IsCentralStarProjection w) :
    IsCentralStarProjection (z * w) := by
  refine ⟨hz.isStarProjection_mul hw.1, fun x ↦ ?_⟩
  calc x * (z * w) = (x * z) * w := (mul_assoc _ _ _).symm
    _ = z * (x * w) := by rw [hz.2 x, mul_assoc]
    _ = z * w * x := by rw [hw.2 x, mul_assoc]

private lemma projLe_mul_central {M : VonNeumannAlgebra H} {z p : M}
    (hp : IsStarProjection p) : ProjLe (z * p) p :=
  projLe_iff.mpr <| by rw [mul_assoc, hp.1.eq]

private lemma projLe_mul_central_left {M : VonNeumannAlgebra H} {z p : M}
    (hz : IsCentralStarProjection z) : ProjLe (z * p) z :=
  projLe_iff.mpr <| by rw [mul_assoc, hz.2 p, ← mul_assoc, hz.1.1.eq]

private lemma projLe_one {M : VonNeumannAlgebra H} (p : M) : ProjLe p (1 : M) :=
  projLe_iff.mpr (mul_one p)

private lemma mul_eq_zero_of_projLe {M : VonNeumannAlgebra H} {p q r s : M}
    (hq : IsStarProjection q) (hs : IsStarProjection s)
    (hpr : ProjLe p r) (hqs : ProjLe q s) (hrs : r * s = 0) : p * q = 0 := by
  rw [← hpr.mul_eq, ← hqs.mul_eq_right hq hs, mul_assoc p r, ← mul_assoc r, hrs]
  simp

private lemma mem_masa_of_isCentral {M A : VonNeumannAlgebra H}
    (hA : IsMaximalAbelianSubalgebra M A) {z : M} (hz : IsCentralStarProjection z) :
    (z : H →L[ℂ] H) ∈ A := by
  rw [← (isMaximalAbelianSubalgebra_iff.mp hA).2, mem_relCommutant_iff]
  refine ⟨z.2, mem_commutant_iff.mpr fun a ha ↦ ?_⟩
  exact congrArg Subtype.val (hz.2 ⟨a, hA.le ha⟩)

private lemma cornerEmbed_mul {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p)
    (x y : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) :
    cornerEmbed M p.2 (isStarProjection_coe hp) (x * y) =
      cornerEmbed M p.2 (isStarProjection_coe hp) x *
        cornerEmbed M p.2 (isStarProjection_coe hp) y :=
  Subtype.ext (liftCornerOp_mul p.1 x.1 y.1)

private lemma cornerEmbed_star {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p)
    (x : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) :
    cornerEmbed M p.2 (isStarProjection_coe hp) (star x) =
      star (cornerEmbed M p.2 (isStarProjection_coe hp) x) :=
  Subtype.ext (liftCornerOp_star p.1 x.1)

private lemma cornerEmbed_zero {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p) :
    cornerEmbed M p.2 (isStarProjection_coe hp) 0 = 0 :=
  Subtype.ext (liftCornerOp_zero p.1)

private lemma cornerEmbed_add {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p)
    (x y : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) :
    cornerEmbed M p.2 (isStarProjection_coe hp) (x + y) =
      cornerEmbed M p.2 (isStarProjection_coe hp) x +
        cornerEmbed M p.2 (isStarProjection_coe hp) y :=
  Subtype.ext (liftCornerOp_add p.1 x.1 y.1)

private lemma cornerEmbed_sum {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p)
    {ι : Type*} (s : Finset ι)
    (f : ι → cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) :
    cornerEmbed M p.2 (isStarProjection_coe hp) (∑ i ∈ s, f i) =
      ∑ i ∈ s, cornerEmbed M p.2 (isStarProjection_coe hp) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, cornerEmbed_add hp, ih]

private lemma isStarProjection_cornerEmbed {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) {q : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)}
    (hq : IsStarProjection q) :
    IsStarProjection (cornerEmbed M p.2 (isStarProjection_coe hp) q) :=
  ⟨show _ * _ = _ by rw [← cornerEmbed_mul hp, hq.1.eq],
   show star _ = _ by rw [← cornerEmbed_star hp, hq.2.star_eq]⟩

private lemma projLe_cornerEmbed_self {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (q : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) :
    ProjLe (cornerEmbed M p.2 (isStarProjection_coe hp) q) p :=
  projLe_iff.mpr <| Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe hp) q.1).2

private lemma cornerEmbed_one {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p) :
    cornerEmbed M p.2 (isStarProjection_coe hp) 1 = p :=
  Subtype.ext (liftCornerOp_one (isStarProjection_coe hp))

private lemma cornerEmbed_compress {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (x : M) :
    cornerEmbed M p.2 (isStarProjection_coe hp)
      ⟨compressOp p.1 x.1, compressOp_mem_cornerVonNeumannAlgebra p.2
        (isStarProjection_coe hp) x.2⟩ = p * x * p :=
  Subtype.ext (liftCornerOp_compressOp (isStarProjection_coe hp) x.1)

private lemma isAbelianProjection_cornerEmbed {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) {q : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)}
    (hq : IsAbelianProjection q) :
    IsAbelianProjection (cornerEmbed M p.2 (isStarProjection_coe hp) q) := by
  have hp' := isStarProjection_coe hp
  refine ⟨isStarProjection_cornerEmbed hp hq.1, fun x y ↦ Subtype.ext ?_⟩
  let xc : cornerVonNeumannAlgebra M p.2 hp' :=
    ⟨compressOp p.1 x.1, compressOp_mem_cornerVonNeumannAlgebra p.2 hp' x.2⟩
  let yc : cornerVonNeumannAlgebra M p.2 hp' :=
    ⟨compressOp p.1 y.1, compressOp_mem_cornerVonNeumannAlgebra p.2 hp' y.2⟩
  have hL : p.1 * liftCornerOp p.1 q.1 = liftCornerOp p.1 q.1 := (mul_liftCornerOp_eq hp' q.1).1
  have hR : liftCornerOp p.1 q.1 * p.1 = liftCornerOp p.1 q.1 := (mul_liftCornerOp_eq hp' q.1).2
  have hcut : ∀ (u : M), liftCornerOp p.1 q.1 * u.1 * liftCornerOp p.1 q.1 =
      liftCornerOp p.1 (q.1 * compressOp p.1 u.1 * q.1) := fun u ↦ by
    rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hp']
    calc liftCornerOp p.1 q.1 * u.1 * liftCornerOp p.1 q.1
        = (liftCornerOp p.1 q.1 * p.1) * u.1 * (p.1 * liftCornerOp p.1 q.1) := by rw [hR, hL]
      _ = liftCornerOp p.1 q.1 * (p.1 * u.1 * p.1) * liftCornerOp p.1 q.1 := by
        simp only [mul_assoc]
  have hcomm : (q * xc * q) * (q * yc * q) = (q * yc * q) * (q * xc * q) :=
    hq.corner_mul_comm xc yc
  change (liftCornerOp p.1 q.1 * x.1 * liftCornerOp p.1 q.1) *
      (liftCornerOp p.1 q.1 * y.1 * liftCornerOp p.1 q.1) =
    (liftCornerOp p.1 q.1 * y.1 * liftCornerOp p.1 q.1) *
      (liftCornerOp p.1 q.1 * x.1 * liftCornerOp p.1 q.1)
  rw [hcut x, hcut y, ← liftCornerOp_mul, ← liftCornerOp_mul]
  exact congrArg (liftCornerOp p.1) (congrArg Subtype.val hcomm)

private lemma isAbelianProjection_of_cornerEmbed {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) {q : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)}
    (hq : IsAbelianProjection (cornerEmbed M p.2 (isStarProjection_coe hp) q)) :
    IsAbelianProjection q := by
  have hinj := cornerEmbed_injective M p.2 (isStarProjection_coe hp)
  refine ⟨⟨hinj (by rw [cornerEmbed_mul hp]; exact hq.1.1.eq),
    hinj (by rw [cornerEmbed_star hp]; exact hq.1.2.star_eq)⟩, fun x y ↦ hinj ?_⟩
  simp only [cornerEmbed_mul hp]
  exact hq.corner_mul_comm (cornerEmbed M p.2 (isStarProjection_coe hp) x)
    (cornerEmbed M p.2 (isStarProjection_coe hp) y)

private lemma exists_compress_eq_of_projLe {M : VonNeumannAlgebra H} {p r : M}
    (hp : IsStarProjection p) (hr : IsStarProjection r) (hrp : ProjLe r p) :
    ∃ q : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp),
      cornerEmbed M p.2 (isStarProjection_coe hp) q = r ∧ IsStarProjection q := by
  let q : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp) :=
    ⟨compressOp p.1 r.1, compressOp_mem_cornerVonNeumannAlgebra p.2 (isStarProjection_coe hp) r.2⟩
  have hq_eq : cornerEmbed M p.2 (isStarProjection_coe hp) q = r := by
    rw [cornerEmbed_compress hp r, hrp.mul_eq_right hr hp, hrp.mul_eq]
  have hinj := cornerEmbed_injective M p.2 (isStarProjection_coe hp)
  refine ⟨q, hq_eq, ⟨hinj (by rw [cornerEmbed_mul hp, hq_eq]; exact hr.1.eq),
    hinj (by rw [cornerEmbed_star hp, hq_eq]; exact hr.2.star_eq)⟩⟩

private lemma isMaximalAbelianSubalgebra_corner {M A : VonNeumannAlgebra H}
    (hA : IsMaximalAbelianSubalgebra M A) {p : M} (hp : IsStarProjection p) (hpA : p.1 ∈ A) :
    IsMaximalAbelianSubalgebra
      (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp))
      (cornerVonNeumannAlgebra A hpA (isStarProjection_coe hp)) := by
  have hp' := isStarProjection_coe hp
  rw [isMaximalAbelianSubalgebra_iff]
  have hle : cornerVonNeumannAlgebra A hpA hp' ≤ cornerVonNeumannAlgebra M p.2 hp' :=
    fun _ hS ↦ hA.le hS
  refine ⟨hle, le_antisymm ?_ ?_⟩
  · intro S hS
    rw [mem_relCommutant_iff] at hS
    rw [mem_cornerVonNeumannAlgebra_iff]
    rw [← (isMaximalAbelianSubalgebra_iff.mp hA).2, mem_relCommutant_iff]
    refine ⟨hS.1, mem_commutant_iff.mpr fun a ha ↦ ?_⟩
    have ha_c : compressOp p.1 a ∈ cornerVonNeumannAlgebra A hpA hp' :=
      compressOp_mem_cornerVonNeumannAlgebra hpA hp' ha
    have hcomm := congrArg (liftCornerOp p.1) (mem_commutant_iff.mp hS.2 _ ha_c)
    rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hp'] at hcomm
    have hpa : p.1 * a = a * p.1 := hA.isAbelian.comm hpA ha
    have hpS := mul_liftCornerOp_eq hp' S
    have h1 : liftCornerOp p.1 S * (p.1 * a * p.1) = liftCornerOp p.1 S * a := by
      calc liftCornerOp p.1 S * (p.1 * a * p.1)
          = (liftCornerOp p.1 S * p.1) * (a * p.1) := by simp only [mul_assoc]
        _ = liftCornerOp p.1 S * (p.1 * a) := by rw [hpS.2, ← hpa]
        _ = (liftCornerOp p.1 S * p.1) * a := by simp only [mul_assoc]
        _ = liftCornerOp p.1 S * a := by rw [hpS.2]
    have h2 : p.1 * a * p.1 * liftCornerOp p.1 S = a * liftCornerOp p.1 S := by
      calc p.1 * a * p.1 * liftCornerOp p.1 S
          = (p.1 * a) * (p.1 * liftCornerOp p.1 S) := by simp only [mul_assoc]
        _ = (a * p.1) * liftCornerOp p.1 S := by rw [hpS.1, hpa]
        _ = a * (p.1 * liftCornerOp p.1 S) := by simp only [mul_assoc]
        _ = a * liftCornerOp p.1 S := by rw [hpS.1]
    rw [h1, h2] at hcomm
    exact hcomm
  · intro S hS
    rw [mem_relCommutant_iff]
    refine ⟨hle hS, mem_commutant_iff.mpr fun T hT ↦ ?_⟩
    apply Function.LeftInverse.injective (compressOp_liftCornerOp p.1)
    rw [liftCornerOp_mul, liftCornerOp_mul]
    exact hA.isAbelian.comm hT hS

private lemma isTypeIn_centralCorner {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n)
    {z : M} (hz : IsCentralStarProjection z) (hz0 : z ≠ 0) :
    IsTypeIn (cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)) n := by
  have hz' := isStarProjection_coe hz.1
  let N := cornerVonNeumannAlgebra M z.2 hz'
  have hinj := cornerEmbed_injective M z.2 hz'
  obtain ⟨hn, _, e, he_ab, he_orth, he_eq, he_sum⟩ := isTypeIn_iff.mp hM
  have hnt : Nontrivial N := ⟨⟨1, 0, fun h ↦ hz0 (by
    have := congrArg (cornerEmbed M z.2 hz') h
    rw [cornerEmbed_one hz.1, cornerEmbed_zero hz.1] at this
    exact this)⟩⟩
  let f : Fin n → N := fun i ↦
    ⟨compressOp z.1 (z * e i).1,
      compressOp_mem_cornerVonNeumannAlgebra z.2 hz' (z * e i).2⟩
  have hf_emb : ∀ i, cornerEmbed M z.2 hz' (f i) = z * e i := fun i ↦ by
    rw [cornerEmbed_compress hz.1 (z * e i), ← mul_assoc, hz.1.1.eq,
      mul_assoc, hz.2 (e i), ← mul_assoc, hz.1.1.eq]
  rw [isTypeIn_iff]
  refine ⟨hn, hnt, f, ?_, ?_, ?_, ?_⟩
  · intro i
    apply isAbelianProjection_of_cornerEmbed hz.1
    rw [hf_emb i]
    exact isAbelianProjection_of_projLe (he_ab i) (hz.isStarProjection_mul (he_ab i).1)
      (projLe_mul_central (he_ab i).1)
  · intro i j hij
    apply hinj
    rw [cornerEmbed_mul hz.1, cornerEmbed_zero hz.1, hf_emb i, hf_emb j, mul_assoc z,
      ← mul_assoc (e i), hz.2 (e i), mul_assoc z, he_orth i j hij, mul_zero, mul_zero]
  · intro i j
    obtain ⟨v, hv1, hv2⟩ := he_eq i j
    let vc : N := ⟨compressOp z.1 (z * v).1,
      compressOp_mem_cornerVonNeumannAlgebra z.2 hz' (z * v).2⟩
    have hvc : cornerEmbed M z.2 hz' vc = z * v := by
      rw [cornerEmbed_compress hz.1 (z * v), ← mul_assoc, hz.1.1.eq,
        mul_assoc, hz.2 v, ← mul_assoc, hz.1.1.eq]
    refine ⟨vc, hinj ?_, hinj ?_⟩
    · rw [cornerEmbed_mul hz.1, cornerEmbed_star hz.1, hvc, hf_emb i, star_mul, hz.1.2.star_eq]
      calc star v * z * (z * v) = (star v * (z * z)) * v := by simp only [mul_assoc]
        _ = (star v * z) * v := by rw [hz.1.1.eq]
        _ = (z * star v) * v := by rw [hz.2 (star v)]
        _ = z * e i := by rw [mul_assoc, hv1]
    · rw [cornerEmbed_mul hz.1, cornerEmbed_star hz.1, hvc, hf_emb j, star_mul, hz.1.2.star_eq]
      calc z * v * (star v * z) = z * ((v * star v) * z) := by simp only [mul_assoc]
        _ = z * (z * (v * star v)) := by rw [hz.2 (v * star v)]
        _ = (z * z) * (v * star v) := (mul_assoc _ _ _).symm
        _ = z * e j := by rw [hz.1.1.eq, hv2]
  · apply hinj
    rw [cornerEmbed_sum hz.1, cornerEmbed_one hz.1]
    simp_rw [hf_emb]
    rw [← Finset.mul_sum, he_sum, mul_one]

private lemma centralSupport_eq_one_of_isTypeIn_basis {M : VonNeumannAlgebra H} {n : ℕ}
    {e : Fin n → M} (he_proj : ∀ i, IsStarProjection (e i))
    (he_eq : ∀ i j, MurrayVonNeumannEquiv (e i) (e j))
    (he_sum : ∑ i, e i = 1) (i₀ : Fin n) :
    centralSupport M (e i₀) = 1 := by
  have hcs : ∀ i, centralSupport M (e i₀) * e i = e i := fun i ↦ by
    rw [centralSupport_eq_of_murrayVonNeumannEquiv M (he_proj i₀) (he_proj i) (he_eq i₀ i)]
    exact mul_centralSupport_eq_self M (e i)
  calc centralSupport M (e i₀) = centralSupport M (e i₀) * 1 := (mul_one _).symm
    _ = centralSupport M (e i₀) * ∑ i, e i := by rw [he_sum]
    _ = ∑ i, centralSupport M (e i₀) * e i := Finset.mul_sum _ _ _
    _ = ∑ i, e i := Finset.sum_congr rfl fun i _ ↦ hcs i
    _ = 1 := he_sum

private lemma exists_nonzero_abelian_projLe_of_isTypeIn {M : VonNeumannAlgebra H} {n : ℕ}
    (hM : IsTypeIn M n) {r : M} (hr : IsStarProjection r) (hr0 : r ≠ 0) :
    ∃ a : M, IsAbelianProjection a ∧ ProjLe a r ∧ a ≠ 0 := by
  obtain ⟨hn, _, e, he_ab, _, he_eq, he_sum⟩ := isTypeIn_iff.mp hM
  let i₀ : Fin n := ⟨0, hn⟩
  have he₀_cs : centralSupport M (e i₀) = 1 :=
    centralSupport_eq_one_of_isTypeIn_basis (fun i ↦ (he_ab i).1) he_eq he_sum i₀
  obtain ⟨c, hc, h1, h2⟩ := generalized_projection_comparison M hr (he_ab i₀).1
  by_cases hcr : c * r = 0
  · have h1c := isCentral_one_sub hc
    have h1cr : (1 - c) * r = r := by rw [sub_mul, one_mul, hcr, sub_zero]
    have h1c0 : 1 - c ≠ 0 := fun h ↦ hr0 (by rw [← h1cr, h, zero_mul])
    have h1ce0 : (1 - c) * e i₀ ≠ 0 := fun h ↦ h1c0 <| by
      have := (centralSupport_eq_zero_iff M ((1 - c) * e i₀)).mpr h
      rwa [centralSupport_mul_central M h1c, he₀_cs, mul_one] at this
    obtain ⟨a, ha, ha_le, ha_eq⟩ := h2
    have h1ce_ab : IsAbelianProjection ((1 - c) * e i₀) :=
      isAbelianProjection_of_projLe (he_ab i₀) (h1c.isStarProjection_mul (he_ab i₀).1)
        (projLe_mul_central (he_ab i₀).1)
    refine ⟨a, isAbelianProjection_of_murrayVonNeumannEquiv h1ce_ab ha ha_eq.symm,
      ha_le.trans (by rw [h1cr]; exact projLe_refl hr), fun ha0 ↦ h1ce0 ?_⟩
    rw [ha0] at ha_eq
    exact (murrayVonNeumannEquiv_zero_right_iff h1ce_ab.1).mp ha_eq
  · have hce_ab : IsAbelianProjection (c * e i₀) :=
      isAbelianProjection_of_projLe (he_ab i₀) (hc.isStarProjection_mul (he_ab i₀).1)
        (projLe_mul_central (he_ab i₀).1)
    exact ⟨c * r, isAbelianProjection_of_murrayVonNeumannSubequiv hce_ab
      (hc.isStarProjection_mul hr) h1, projLe_mul_central hr, hcr⟩

private lemma murrayVonNeumannEquiv_finset_sum {M : VonNeumannAlgebra H} {ι : Type*}
    (s : Finset ι) (p q : ι → M)
    (hp : ∀ i ∈ s, IsStarProjection (p i)) (hq : ∀ i ∈ s, IsStarProjection (q i))
    (hp_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0)
    (hq_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q i * q j = 0)
    (heq : ∀ i ∈ s, MurrayVonNeumannEquiv (p i) (q i)) :
    MurrayVonNeumannEquiv (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [murrayVonNeumannEquiv_refl]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have ha_in : a ∈ insert a s := Finset.mem_insert_self a s
    have hs_sub : ∀ i ∈ s, i ∈ insert a s := fun _ hi ↦ Finset.mem_insert_of_mem hi
    have hps := isStarProjection_finset_sum s p (fun i hi ↦ hp i (hs_sub i hi))
      (fun i hi j hj hij ↦ hp_orth i (hs_sub i hi) j (hs_sub j hj) hij)
    have hqs := isStarProjection_finset_sum s q (fun i hi ↦ hq i (hs_sub i hi))
      (fun i hi j hj hij ↦ hq_orth i (hs_sub i hi) j (hs_sub j hj) hij)
    have hp_a : p a * ∑ i ∈ s, p i = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i hi ↦
        hp_orth a ha_in i (hs_sub i hi) (fun h ↦ has (h ▸ hi))
    have hq_a : q a * ∑ i ∈ s, q i = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i hi ↦
        hq_orth a ha_in i (hs_sub i hi) (fun h ↦ has (h ▸ hi))
    exact (heq a ha_in).add (hp a ha_in) hps (hq a ha_in) hqs hp_a hq_a
      (ih (fun i hi ↦ hp i (hs_sub i hi)) (fun i hi ↦ hq i (hs_sub i hi))
        (fun i hi j hj hij ↦ hp_orth i (hs_sub i hi) j (hs_sub j hj) hij)
        (fun i hi j hj hij ↦ hq_orth i (hs_sub i hi) j (hs_sub j hj) hij)
        (fun i hi ↦ heq i (hs_sub i hi)))

private lemma not_isAbelian_of_isTypeIn_ge_two {M : VonNeumannAlgebra H} {n : ℕ}
    (hM : IsTypeIn M n) (hn : 2 ≤ n) : ¬ M.IsAbelian := by
  intro hMab
  obtain ⟨_, hnt, e, he_ab, he_orth, he_eq, he_sum⟩ := isTypeIn_iff.mp hM
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  obtain ⟨v, hv1, hv2⟩ := he_eq i₀ i₁
  have h01 : e i₀ = e i₁ := by
    rw [← hv1, ← hv2]
    exact Subtype.ext (hMab.comm (star v).2 v.2)
  have h0 : e i₀ = 0 := by
    calc e i₀ = e i₀ * e i₀ := (he_ab i₀).1.1.eq.symm
      _ = e i₀ * e i₁ := by rw [← h01]
      _ = 0 := he_orth i₀ i₁ hne
  have hall : ∀ i, e i = 0 := fun i ↦ by
    have h := he_eq i i₀
    rw [h0] at h
    exact (murrayVonNeumannEquiv_zero_right_iff (he_ab i).1).mp h
  have h10 : (1 : M) = 0 := by rw [← he_sum]; exact Finset.sum_eq_zero fun i _ ↦ hall i
  exact one_ne_zero h10

private lemma norm_one_le_vna (A : VonNeumannAlgebra H) : ‖(1 : A)‖ ≤ 1 := by
  change ‖(1 : H →L[ℂ] H)‖ ≤ 1
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

private lemma commute_of_nonneg_of_forall_isStarProjection {A : VonNeumannAlgebra H}
    {T : H →L[ℂ] H} (hT : ∀ P : H →L[ℂ] H, P ∈ A → IsStarProjection P → Commute T P)
    {a : A} (ha : 0 ≤ a) : Commute T a.1 := by
  let C : ℝ := ‖a‖ + 1
  have hC : 0 < C := by positivity
  have hle : a ≤ (C : ℂ) • (1 : A) := by
    have hnorm : a ≤ (‖a‖ : ℂ) • (1 : A) := by
      have h := IsSelfAdjoint.le_algebraMap_norm_self a ha.isSelfAdjoint
      rw [Algebra.algebraMap_eq_smul_one] at h
      change a ≤ (algebraMap ℝ ℂ ‖a‖) • (1 : A)
      rwa [algebraMap_smul]
    have h1 : (0 : A) ≤ (1 : A) := by simp
    have hstep : (‖a‖ : ℂ) • (1 : A) ≤ (C : ℂ) • (1 : A) := by
      rw [← sub_nonneg, ← sub_smul]
      have hCsub : ((C : ℂ) - (‖a‖ : ℂ)) = (1 : ℂ) := by simp [C]
      rw [hCsub, one_smul]
      exact h1
    exact hnorm.trans hstep
  suffices hzero : ‖T * a.1 - a.1 * T‖ = 0 by
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((2 * ‖T‖ + 1) * C / ε)
  have hN_pos : 0 < N := by
    by_contra h
    have hN0 : N = 0 := by omega
    subst hN0
    have hpos : 0 < (2 * ‖T‖ + 1) * C / ε := by positivity
    linarith
  obtain ⟨hL, hU⟩ := spectral_sandwich ha hC hle hN_pos
  let S_N : A := (((C / N : ℝ) : ℂ) •
    ∑ k ∈ Finset.range N, spectralProjGt a ha ((k : ℝ) * C / N))
  let L_N : A := (((C / N : ℝ) : ℂ) •
    ∑ k ∈ Finset.Ico 1 N, spectralProjGt a ha ((k : ℝ) * C / N))
  have hS_comm : Commute T S_N.1 := by
    have hsum : S_N.1 = ((C / N : ℝ) : ℂ) •
        ∑ k ∈ Finset.range N, (spectralProjGt a ha ((k : ℝ) * C / N) : H →L[ℂ] H) := by
      change ((C / N : ℝ) : ℂ) • A.toStarSubalgebra.subtype
        (∑ k ∈ Finset.range N, spectralProjGt a ha ((k : ℝ) * C / N)) = _
      rw [map_sum]
      rfl
    rw [hsum]
    refine (Commute.sum_right _ _ _ fun k _ ↦ ?_).smul_right _
    exact hT _ (spectralProjGt a ha ((k : ℝ) * C / N)).2
      (isStarProjection_coe (isStarProjection_spectralProjGt a ha _))
  have hdiff_nonneg : 0 ≤ S_N - a := sub_nonneg.mpr hU
  have hUL : S_N - L_N = (((C / N : ℝ) : ℂ) • spectralProjGt a ha 0) := by
    have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
    simp only [S_N, L_N, ← smul_sub, hrange, Finset.sum_insert h0_not, add_sub_cancel_right]
    simp
  have hp0_le_one : spectralProjGt a ha 0 ≤ (1 : A) := by
    rw [← sub_nonneg]
    have hp := isStarProjection_spectralProjGt a ha 0
    have h1p : IsStarProjection (1 - spectralProjGt a ha 0) :=
      (projLe_one _).isStarProjection_sub hp (.one A)
    have hsq : star (1 - spectralProjGt a ha 0) * (1 - spectralProjGt a ha 0) =
        1 - spectralProjGt a ha 0 := by rw [h1p.2.star_eq, h1p.1.eq]
    rw [← hsq]
    exact star_mul_self_nonneg _
  have hdiff_le : S_N - a ≤ (((C / N : ℝ) : ℂ) • (1 : A)) := by
    have h1 : S_N - a ≤ S_N - L_N := sub_le_sub_left hL S_N
    rw [hUL] at h1
    refine h1.trans ?_
    rw [← sub_nonneg, ← smul_sub]
    have hCN : (0 : ℝ) ≤ C / N := by positivity
    change 0 ≤ (algebraMap ℝ ℂ (C / N)) • (1 - spectralProjGt a ha 0)
    rw [algebraMap_smul]
    exact smul_nonneg hCN (sub_nonneg.mpr hp0_le_one)
  have hnorm_diff : ‖S_N.1 - a.1‖ ≤ C / N := by
    have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg hdiff_le hdiff_nonneg
    have hCN : (0 : ℝ) ≤ C / N := by positivity
    have hnorm1 : ‖(((C / N : ℝ) : ℂ) • (1 : A))‖ ≤ C / N := by
      calc ‖(((C / N : ℝ) : ℂ) • (1 : A))‖ = ‖((C / N : ℝ) : ℂ)‖ * ‖(1 : A)‖ := norm_smul _ _
        _ ≤ (C / N) * 1 := by
          gcongr
          · rw [Complex.norm_real, Real.norm_of_nonneg hCN]
          · exact norm_one_le_vna A
        _ = C / N := mul_one _
    exact (show ‖S_N.1 - a.1‖ = ‖S_N - a‖ from rfl) ▸ h.trans hnorm1
  have hrew : T * a.1 - a.1 * T = T * (a.1 - S_N.1) - (a.1 - S_N.1) * T := by
    have hc : T * S_N.1 = S_N.1 * T := hS_comm.eq
    calc T * a.1 - a.1 * T = T * a.1 - T * S_N.1 + S_N.1 * T - a.1 * T := by
          rw [hc]; abel
      _ = T * (a.1 - S_N.1) - (a.1 - S_N.1) * T := by rw [mul_sub, sub_mul]; abel
  have hbound : ‖T * a.1 - a.1 * T‖ ≤ (2 * ‖T‖ + 1) * (C / N) := by
    rw [hrew]
    have hnorm_symm : ‖a.1 - S_N.1‖ ≤ C / N := by rwa [norm_sub_rev]
    calc ‖T * (a.1 - S_N.1) - (a.1 - S_N.1) * T‖
        ≤ ‖T * (a.1 - S_N.1)‖ + ‖(a.1 - S_N.1) * T‖ := norm_sub_le _ _
      _ ≤ ‖T‖ * ‖a.1 - S_N.1‖ + ‖a.1 - S_N.1‖ * ‖T‖ := by
          gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = 2 * ‖T‖ * ‖a.1 - S_N.1‖ := by ring
      _ ≤ (2 * ‖T‖ + 1) * (C / N) := by
          have hCN : 0 ≤ C / N := by positivity
          have hT0 : 0 ≤ ‖T‖ := norm_nonneg T
          nlinarith
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hlt : (2 * ‖T‖ + 1) * (C / N) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hN_real]
    have := (div_lt_iff₀ hε).mp hN_gt
    linarith
  exact hbound.trans hlt.le

private lemma mem_commutant_of_forall_isStarProjection {A : VonNeumannAlgebra H}
    {T : H →L[ℂ] H} (hT : ∀ P : H →L[ℂ] H, P ∈ A → IsStarProjection P → Commute T P) :
    T ∈ A.commutant := by
  have h_sa : ∀ S : A, IsSelfAdjoint S → Commute T S.1 := fun S hS ↦ by
    let r : ℝ := ‖S‖ + 1
    let P : A := S + ((r : ℝ) : ℂ) • (1 : A)
    have hP : 0 ≤ P := by
      have h := IsSelfAdjoint.neg_algebraMap_norm_le_self S hS
      rw [Algebra.algebraMap_eq_smul_one] at h
      have h' : -((‖S‖ : ℂ) • (1 : A)) ≤ S := by
        change -((algebraMap ℝ ℂ ‖S‖) • (1 : A)) ≤ S
        rwa [algebraMap_smul]
      have h1 : (0 : A) ≤ (1 : A) := by simp
      have hadd : (0 : A) ≤ S + (‖S‖ : ℂ) • (1 : A) := by
        simpa [sub_eq_add_neg] using sub_nonneg.mpr h'
      have hPeq : P = (S + (‖S‖ : ℂ) • (1 : A)) + (1 : A) := by
        simp [P, r, add_smul, add_assoc]
      rw [hPeq]
      exact add_nonneg hadd h1
    have hcommP : Commute T P.1 := commute_of_nonneg_of_forall_isStarProjection hT hP
    have hcomm1 : Commute T (((r : ℝ) : ℂ) • (1 : H →L[ℂ] H)) :=
      (Commute.one_right T).smul_right _
    have hS_eq : S.1 = P.1 - ((r : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by simp [P]
    rw [hS_eq]
    exact hcommP.sub_right hcomm1
  rw [mem_commutant_iff]
  intro X hX
  let a : A := ⟨X, hX⟩
  let S₁ : A := (2⁻¹ : ℂ) • (a + star a)
  let S₂ : A := (-(2⁻¹ : ℂ) * Complex.I) • (a - star a)
  have hS₁ : IsSelfAdjoint S₁ := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]; simp [S₁]
  have hS₂ : IsSelfAdjoint S₂ := by
    calc star S₂ = star (-(2⁻¹ : ℂ) * Complex.I) • star (a - star a) := star_smul _ _
      _ = ((2⁻¹ : ℂ) * Complex.I) • (star a - a) := by simp [Complex.conj_I]
      _ = (-(2⁻¹ : ℂ) * Complex.I) • (a - star a) := by
          rw [← neg_sub a (star a), smul_neg, ← neg_smul]; ring_nf
  have ha_eq : a = S₁ + Complex.I • S₂ := by
    dsimp [S₁, S₂]
    have hc : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = 2⁻¹ := by
      rw [mul_comm Complex.I, mul_assoc, Complex.I_mul_I]; ring
    rw [smul_smul, hc, ← smul_add,
      show (a + star a) + (a - star a) = (2 : ℂ) • a by rw [two_smul]; abel,
      smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hcomm : Commute T a.1 := by
    rw [ha_eq]
    exact (h_sa S₁ hS₁).add_right ((h_sa S₂ hS₂).smul_right Complex.I)
  exact hcomm.eq.symm

private lemma exists_noncentral_proj_in_masa_of_not_isAbelian {M A : VonNeumannAlgebra H}
    (hA : IsMaximalAbelianSubalgebra M A) (hMab : ¬ M.IsAbelian) :
    ∃ q : M, (q : H →L[ℂ] H) ∈ A ∧ IsStarProjection q ∧ ¬ IsCentralStarProjection q := by
  by_contra h
  push Not at h
  have hMA : M ≤ A := by
    intro x hx
    rw [← (isMaximalAbelianSubalgebra_iff.mp hA).2, mem_relCommutant_iff]
    refine ⟨hx, mem_commutant_of_forall_isStarProjection fun P hPA hPproj ↦ ?_⟩
    have hq_proj : IsStarProjection (⟨P, hA.le hPA⟩ : M) :=
      ⟨Subtype.ext hPproj.1.eq, Subtype.ext hPproj.2.star_eq⟩
    have hcent := h ⟨P, hA.le hPA⟩ hPA hq_proj
    exact congrArg Subtype.val (hcent.2 ⟨x, hx⟩)
  exact hMab (fun x hx ↦ mem_commutant_iff.mpr fun y hy ↦ hA.isAbelian.comm (hMA hy) (hMA hx))

private lemma not_isTypeII1_corner_of_exists_abelian {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N : VonNeumannAlgebra K} {w : N} (hw : IsStarProjection w)
    (hII1 : (cornerVonNeumannAlgebra N w.2 (isStarProjection_coe hw)).IsTypeII1)
    {a : N} (ha : IsAbelianProjection a) (hale : ProjLe a w) (ha0 : a ≠ 0) : False := by
  obtain ⟨aII, haII_eq, _⟩ := exists_compress_eq_of_projLe hw ha.1 hale
  have haII_ab : IsAbelianProjection aII :=
    isAbelianProjection_of_cornerEmbed hw (haII_eq ▸ ha)
  have haII0 : aII = 0 := hII1.eq_zero_of_isAbelianProjection haII_ab
  exact ha0 (by rw [← haII_eq, haII0, cornerEmbed_zero hw])

private lemma exists_orthog_abelian_family_of_corner_isTypeIn {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N : VonNeumannAlgebra K} {w : N} (hw : IsStarProjection w) {m : ℕ}
    (hNw : IsTypeIn (cornerVonNeumannAlgebra N w.2 (isStarProjection_coe hw)) m) :
    ∃ g : Fin m → N, (∀ j, IsAbelianProjection (g j)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → g j₁ * g j₂ = 0) ∧
      (∀ j₁ j₂, MurrayVonNeumannEquiv (g j₁) (g j₂)) ∧
      ∑ j, g j = w := by
  obtain ⟨_, _, g₀, hg_ab, hg_orth, hg_eq, hg_sum⟩ := isTypeIn_iff.mp hNw
  refine ⟨fun j ↦ cornerEmbed N w.2 (isStarProjection_coe hw) (g₀ j),
    fun j ↦ isAbelianProjection_cornerEmbed hw (hg_ab j),
    fun j₁ j₂ hne ↦ by
      rw [← cornerEmbed_mul hw, hg_orth j₁ j₂ hne, cornerEmbed_zero hw],
    fun j₁ j₂ ↦ (hg_eq j₁ j₂).map (cornerEmbed N w.2 (isStarProjection_coe hw)),
    by rw [← cornerEmbed_sum hw, hg_sum, cornerEmbed_one hw]⟩

private lemma lt_of_orthogonal_abelian_projLe {M : VonNeumannAlgebra H} {n k : ℕ}
    (hM : IsTypeIn M n) {q z : M} (hq_proj : IsStarProjection q)
    (hz : IsCentralStarProjection z) (hz_le_c1q : ProjLe z (centralSupport M (1 - q)))
    {f : Fin (k + 1) → M} (hf_ab : ∀ j, IsAbelianProjection (f j))
    (hf_orth : ∀ j₁ j₂, j₁ ≠ j₂ → f j₁ * f j₂ = 0)
    (hf_eq : ∀ j₁ j₂, MurrayVonNeumannEquiv (f j₁) (f j₂))
    (hf_le_zq : ∀ j, ProjLe (f j) (z * q)) (hf_sum_ne : ∑ j, f j ≠ 0) :
    k + 1 < n := by
  obtain ⟨_, _, e, he_ab, he_orth, he_eq, he_sum⟩ := isTypeIn_iff.mp hM
  by_contra hle
  have hnk : n ≤ k + 1 := by omega
  let d := centralSupport M (f 0)
  have hd : IsCentralStarProjection d := isCentralStarProjection_centralSupport M (f 0)
  have hd_eq : ∀ j, centralSupport M (f j) = d := fun j ↦
    centralSupport_eq_of_murrayVonNeumannEquiv M (hf_ab j).1 (hf_ab 0).1 (hf_eq j 0)
  have hd0 : d ≠ 0 := by
    intro hd_zero
    have hfj0 : ∀ j, f j = 0 := fun j ↦
      (centralSupport_eq_zero_iff M (f j)).mp (by rw [hd_eq j, hd_zero])
    exact hf_sum_ne (Finset.sum_eq_zero fun j _ ↦ hfj0 j)
  have hd_le_z : ProjLe d z := by
    apply projLe_central_of_mul_eq_self M hz
    have h0 : ProjLe (f 0) z := (hf_le_zq 0).trans (projLe_mul_central_left hz)
    exact h0.mul_eq_right (hf_ab 0).1 hz.1
  let e' : Fin n → M := fun i ↦ d * e i
  let f' : Fin n → M := fun i ↦ f ⟨i.1, by omega⟩
  have he'_ab : ∀ i, IsAbelianProjection (e' i) := fun i ↦
    isAbelianProjection_of_projLe (he_ab i) (hd.isStarProjection_mul (he_ab i).1)
      (projLe_mul_central (he_ab i).1)
  have hf'_ab : ∀ i, IsAbelianProjection (f' i) := fun i ↦ hf_ab ⟨i.1, by omega⟩
  have he'_cs : ∀ i, centralSupport M (e' i) = d := fun i ↦ by
    rw [centralSupport_mul_central M hd,
      centralSupport_eq_one_of_isTypeIn_basis (fun j ↦ (he_ab j).1) he_eq he_sum i, mul_one]
  have hef_eq : ∀ i, MurrayVonNeumannEquiv (e' i) (f' i) := fun i ↦ by
    have h := murrayVonNeumannEquiv_of_abelian_centralSupport M (hf'_ab i) (he'_ab i)
      (by rw [he'_cs i, hd_eq ⟨i.1, by omega⟩]; exact projLe_refl hd.1)
    rw [he'_cs i] at h
    have hdf : d * f' i = f' i := by
      rw [← hd_eq ⟨i.1, by omega⟩]; exact mul_centralSupport_eq_self M (f' i)
    rwa [hdf] at h
  have he'_orth : ∀ i j, i ≠ j → e' i * e' j = 0 := fun i j hij ↦ by
    change (d * e i) * (d * e j) = 0
    rw [mul_assoc d, ← mul_assoc (e i), hd.2 (e i), mul_assoc d, he_orth i j hij,
      mul_zero, mul_zero]
  have hf'_orth : ∀ i j, i ≠ j → f' i * f' j = 0 := fun i j hij ↦
    hf_orth ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))
  have hsum_eq : MurrayVonNeumannEquiv (∑ i : Fin n, e' i) (∑ i : Fin n, f' i) :=
    murrayVonNeumannEquiv_finset_sum Finset.univ e' f'
      (fun i _ ↦ (he'_ab i).1) (fun i _ ↦ (hf'_ab i).1)
      (fun i _ j _ hij ↦ he'_orth i j hij) (fun i _ j _ hij ↦ hf'_orth i j hij)
      (fun i _ ↦ hef_eq i)
  have hsum_e' : ∑ i : Fin n, e' i = d := by
    change ∑ i : Fin n, d * e i = d
    rw [← Finset.mul_sum, he_sum, mul_one]
  rw [hsum_e'] at hsum_eq
  let w := ∑ i : Fin n, f' i
  have hw_proj : IsStarProjection w :=
    isStarProjection_finset_sum Finset.univ f' (fun i _ ↦ (hf'_ab i).1)
      (fun i _ j _ hij ↦ hf'_orth i j hij)
  have hf'_le_dq : ∀ i, ProjLe (f' i) (d * q) := fun i ↦ by
    have h1 : f' i * d = f' i := by
      rw [hd.2 (f' i), ← hd_eq ⟨i.1, by omega⟩]; exact mul_centralSupport_eq_self M (f' i)
    have h2 : f' i * q = f' i := by
      have hle_zq := (hf_le_zq ⟨i.1, by omega⟩).mul_eq
      calc f' i * q = (f' i * (z * q)) * q := by rw [hle_zq]
        _ = f' i * (z * (q * q)) := by simp only [mul_assoc]
        _ = f' i * (z * q) := by rw [hq_proj.1.eq]
        _ = f' i := hle_zq
    exact projLe_iff.mpr <| by rw [← mul_assoc, h1, h2]
  have hw_le_dq : ProjLe w (d * q) := projLe_iff.mpr <| by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (hf'_le_dq i).mul_eq
  have hw_le_d : ProjLe w d := hw_le_dq.trans (projLe_mul_central_left hd)
  have hw_eq_d : w = d :=
    (hM.isFinite.isFiniteProjection hd.1).eq_of_projLe_of_equiv hw_proj hw_le_d hsum_eq
  have hdq_eq : d * q = d := by
    have h := hw_le_dq.mul_eq
    rw [hw_eq_d, ← mul_assoc, hd.1.1.eq] at h
    exact h
  have hd1q : d * (1 - q) = 0 := by rw [mul_sub, mul_one, hdq_eq, sub_self]
  have hdc1q : d * centralSupport M (1 - q) = 0 := by
    have := (centralSupport_eq_zero_iff M (d * (1 - q))).mpr hd1q
    rwa [centralSupport_mul_central M hd] at this
  exact hd0 (by rw [← (hd_le_z.trans hz_le_c1q).mul_eq, hdc1q])

private lemma lift_abelian_proj_from_corner_masa {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N A_N : VonNeumannAlgebra K} {w : N} (hw : IsStarProjection w) (hwA : w.1 ∈ A_N)
    {p₀ : cornerVonNeumannAlgebra N w.2 (isStarProjection_coe hw)}
    (hp₀A : (p₀ : cornerSubspace w.1 →L[ℂ] cornerSubspace w.1) ∈
      cornerVonNeumannAlgebra A_N hwA (isStarProjection_coe hw))
    (hp₀_ab : IsAbelianProjection p₀) (hp₀0 : p₀ ≠ 0) :
    ∃ p₁ : N, (p₁ : K →L[ℂ] K) ∈ A_N ∧ IsAbelianProjection p₁ ∧ p₁ ≠ 0 := by
  let p₁ : N := cornerEmbed N w.2 (isStarProjection_coe hw) p₀
  refine ⟨p₁, (mem_cornerVonNeumannAlgebra_iff (M := A_N)).mp hp₀A,
    isAbelianProjection_cornerEmbed hw hp₀_ab, fun h ↦ hp₀0 ?_⟩
  exact cornerEmbed_injective N w.2 (isStarProjection_coe hw)
    (h.trans (cornerEmbed_zero hw).symm)

private lemma exists_nonzero_typeI_of_fin_no_typeII1 {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N : VonNeumannAlgebra K} [Nontrivial N] (hN_fin : N.IsFinite)
    (hnoII1 : ∀ (w : {z : N // IsCentralStarProjection z}), (w : N) ≠ 0 →
      ¬ (cornerVonNeumannAlgebra N w.1.2 (isStarProjection_coe w.2.1)).IsTypeII1) :
    ∃ (k : ℕ) (w : {z : N // IsCentralStarProjection z}), (w : N) ≠ 0 ∧
      IsTypeIn (cornerVonNeumannAlgebra N w.1.2 (isStarProjection_coe w.2.1)) (k + 1) := by
  obtain ⟨zI, zII1, zInf, _, hdecomp, hzI_type, hzII1_type, hzInf_type⟩ :=
    exists_central_type_decomposition N
  have hzInf0 : (zInf : N) = 0 := by
    by_contra hne
    exact (hzInf_type hne).not_isFinite (hN_fin.cornerVonNeumannAlgebra zInf.2.1)
  have hzII10 : (zII1 : N) = 0 := by
    by_contra hne
    exact hnoII1 zII1 hne (hzII1_type hne)
  have hsup1 : projSupFamily (fun k ↦ (zI k : N)) = 1 := by
    rw [hzII10, hzInf0, add_zero, add_zero] at hdecomp
    exact hdecomp
  have hex_k : ∃ k : ℕ, (zI k : N) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hle0 : ProjLe (projSupFamily (fun k ↦ (zI k : N))) (0 : N) :=
      projSupFamily_projLe (fun k ↦ (zI k).2.1) (.zero (R := N))
        (fun k ↦ by rw [hall k]; exact projLe_refl (.zero (R := N)))
    rw [hsup1] at hle0
    exact one_ne_zero (hle0.mul_eq.symm.trans (mul_zero (1 : N)))
  obtain ⟨k, hk0⟩ := hex_k
  exact ⟨k, zI k, hk0, hzI_type k hk0⟩

private lemma exists_nonzero_abelian_proj_in_masa_of_isTypeIn.{u} (n : ℕ) :
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {M A : VonNeumannAlgebra H},
      IsTypeIn M n → IsMaximalAbelianSubalgebra M A →
      ∃ p : M, (p : H →L[ℂ] H) ∈ A ∧ IsAbelianProjection p ∧ p ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H _ _ _ M A hM hA
    by_cases hn0 : n = 0
    · subst hn0; exact absurd hM (not_isTypeIn_zero M)
    by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨_, hnt, e, he_ab, _, _, he_sum⟩ := isTypeIn_iff.mp hM
      have he0 : e 0 = 1 := by simpa using he_sum
      refine ⟨1, A.one_mem, he0 ▸ he_ab 0, one_ne_zero⟩
    have hn2 : 2 ≤ n := by omega
    obtain ⟨q, hqA, hq_proj, hq_nc⟩ := exists_noncentral_proj_in_masa_of_not_isAbelian hA
      (not_isAbelian_of_isTypeIn_ge_two hM hn2)
    let cq := centralSupport M q
    let c1q := centralSupport M (1 - q)
    have hcq : IsCentralStarProjection cq := isCentralStarProjection_centralSupport M q
    have hc1q : IsCentralStarProjection c1q := isCentralStarProjection_centralSupport M (1 - q)
    let z := cq * c1q
    have hz : IsCentralStarProjection z := isCentral_mul hcq hc1q
    have hz0 : z ≠ 0 := by
      intro hz_eq
      have hcq1q : cq * (1 - q) = 0 := by
        calc cq * (1 - q) = cq * (c1q * (1 - q)) := by rw [mul_centralSupport_eq_self]
          _ = (cq * c1q) * (1 - q) := (mul_assoc _ _ _).symm
          _ = 0 := by rw [show cq * c1q = z from rfl, hz_eq, zero_mul]
      have hcq_eq : cq = q := by
        calc cq = cq * 1 := (mul_one _).symm
          _ = cq * (q + (1 - q)) := by rw [add_sub_cancel]
          _ = cq * q + cq * (1 - q) := mul_add _ _ _
          _ = q := by rw [mul_centralSupport_eq_self, hcq1q, add_zero]
      exact hq_nc (hcq_eq ▸ hcq)
    have hzq_proj : IsStarProjection (z * q) := hz.isStarProjection_mul hq_proj
    have hzq0 : z * q ≠ 0 := fun h ↦ hz0 <| by
      have hcs := (centralSupport_eq_zero_iff M (z * q)).mpr h
      rw [centralSupport_mul_central M hz] at hcs
      have hzcq : z * cq = z := by
        calc (cq * c1q) * cq = cq * (c1q * cq) := mul_assoc _ _ _
          _ = cq * (cq * c1q) := by rw [hcq.2 c1q]
          _ = (cq * cq) * c1q := (mul_assoc _ _ _).symm
          _ = cq * c1q := by rw [hcq.1.1.eq]
      rwa [hzcq] at hcs
    have hzqA : (z * q).1 ∈ A := mul_mem (mem_masa_of_isCentral hA hz) hqA
    let N := cornerVonNeumannAlgebra M (z * q).2 (isStarProjection_coe hzq_proj)
    let A_N := cornerVonNeumannAlgebra A hzqA (isStarProjection_coe hzq_proj)
    have hA_N : IsMaximalAbelianSubalgebra N A_N :=
      isMaximalAbelianSubalgebra_corner hA hzq_proj hzqA
    have hN_fin : N.IsFinite := hM.isFinite.cornerVonNeumannAlgebra hzq_proj
    have hN_nt : Nontrivial N := ⟨⟨1, 0, fun h ↦ hzq0 (by
      have := congrArg (cornerEmbed M (z * q).2 (isStarProjection_coe hzq_proj)) h
      rw [cornerEmbed_one hzq_proj, cornerEmbed_zero hzq_proj] at this
      exact this)⟩⟩
    have hnoII1 : ∀ (w : {u : N // IsCentralStarProjection u}), (w : N) ≠ 0 →
        ¬ (cornerVonNeumannAlgebra N w.1.2 (isStarProjection_coe w.2.1)).IsTypeII1 := by
      intro w hw0 hII1
      let r : M := cornerEmbed M (z * q).2 (isStarProjection_coe hzq_proj) (w : N)
      have hr : IsStarProjection r := isStarProjection_cornerEmbed hzq_proj w.2.1
      have hr0 : r ≠ 0 := fun h ↦ hw0 <|
        cornerEmbed_injective M (z * q).2 (isStarProjection_coe hzq_proj)
          (h.trans (cornerEmbed_zero hzq_proj).symm)
      obtain ⟨a, ha_ab, ha_le, ha0⟩ := exists_nonzero_abelian_projLe_of_isTypeIn hM hr hr0
      have ha_le_zq : ProjLe a (z * q) := ha_le.trans (projLe_cornerEmbed_self hzq_proj (w : N))
      obtain ⟨aN, haN_eq, _⟩ := exists_compress_eq_of_projLe hzq_proj ha_ab.1 ha_le_zq
      have haN_le : ProjLe aN (w : N) := projLe_iff.mpr <|
        cornerEmbed_injective M (z * q).2 (isStarProjection_coe hzq_proj) <|
          Subtype.ext <| by
            have hm : (cornerEmbed M (z * q).2 (isStarProjection_coe hzq_proj) (aN * w.1)).1 =
                (cornerEmbed M (z * q).2 (isStarProjection_coe hzq_proj) aN * r).1 :=
              liftCornerOp_mul (z * q).1 aN.1 w.1.1
            rw [hm, haN_eq]
            exact congrArg Subtype.val ha_le.mul_eq
      have haN_ab : IsAbelianProjection aN :=
        isAbelianProjection_of_cornerEmbed hzq_proj (haN_eq ▸ ha_ab)
      have haN0 : aN ≠ 0 := fun h ↦ ha0 (by rw [← haN_eq, h, cornerEmbed_zero hzq_proj])
      exact not_isTypeII1_corner_of_exists_abelian w.2.1 hII1 haN_ab haN_le haN0
    obtain ⟨k, w, hw0, hNk_type⟩ := exists_nonzero_typeI_of_fin_no_typeII1 hN_fin hnoII1
    let N_k := cornerVonNeumannAlgebra N w.1.2 (isStarProjection_coe w.2.1)
    obtain ⟨gN, hgN_ab, hgN_orth, hgN_eq, hgN_sum⟩ :=
      exists_orthog_abelian_family_of_corner_isTypeIn w.2.1 hNk_type
    let f : Fin (k + 1) → M := fun j ↦
      cornerEmbed M (z * q).2 (isStarProjection_coe hzq_proj) (gN j)
    have hf_ab : ∀ j, IsAbelianProjection (f j) := fun j ↦
      isAbelianProjection_cornerEmbed hzq_proj (hgN_ab j)
    have hf_orth : ∀ j₁ j₂, j₁ ≠ j₂ → f j₁ * f j₂ = 0 := fun j₁ j₂ hne ↦
      ((cornerEmbed_mul hzq_proj (gN j₁) (gN j₂)).symm.trans
        (congrArg (cornerEmbed M (z * q).2 (isStarProjection_coe hzq_proj))
          (hgN_orth j₁ j₂ hne))).trans (cornerEmbed_zero hzq_proj)
    have hf_eq : ∀ j₁ j₂, MurrayVonNeumannEquiv (f j₁) (f j₂) := fun j₁ j₂ ↦
      (hgN_eq j₁ j₂).map (cornerEmbed M (z * q).2 (isStarProjection_coe hzq_proj))
    have hf_le : ∀ j, ProjLe (f j) (z * q) := fun j ↦
      projLe_cornerEmbed_self hzq_proj (gN j)
    have hf_sum_ne : ∑ j, f j ≠ 0 := by
      have hsum : ∑ j, f j =
          cornerEmbed M (z * q).2 (isStarProjection_coe hzq_proj) (w : N) :=
        (cornerEmbed_sum hzq_proj Finset.univ gN).symm.trans
          (congrArg (cornerEmbed M (z * q).2 (isStarProjection_coe hzq_proj)) hgN_sum)
      rw [hsum]
      exact fun h ↦ hw0 <| cornerEmbed_injective M (z * q).2 (isStarProjection_coe hzq_proj)
        (h.trans (cornerEmbed_zero hzq_proj).symm)
    have hk_lt : k + 1 < n :=
      lt_of_orthogonal_abelian_projLe hM hq_proj hz (projLe_mul_central hc1q.1)
        hf_ab hf_orth hf_eq hf_le hf_sum_ne
    have hw_A : w.1.1 ∈ A_N := mem_masa_of_isCentral hA_N w.2
    let A_Nk := cornerVonNeumannAlgebra A_N hw_A (isStarProjection_coe w.2.1)
    have hA_Nk : IsMaximalAbelianSubalgebra N_k A_Nk :=
      isMaximalAbelianSubalgebra_corner hA_N w.2.1 hw_A
    obtain ⟨p₀, hp₀A, hp₀_ab, hp₀0⟩ := ih (k + 1) hk_lt hNk_type hA_Nk
    obtain ⟨p₁, hp₁A, hp₁_ab, hp₁0⟩ :=
      lift_abelian_proj_from_corner_masa w.2.1 hw_A hp₀A hp₀_ab hp₀0
    exact lift_abelian_proj_from_corner_masa hzq_proj hzqA hp₁A hp₁_ab hp₁0

end CornerHelpers

/-! ### Section 2: Kadison's Lemma 3.7 (Abelian Projection of Central Support $1$ in a MASA) -/

section KadisonLemma37

private lemma projSupFamily_mem_of_forall_mem {M A : VonNeumannAlgebra H} {ι : Type*}
    (p : ι → M) (hp : ∀ i, IsStarProjection (p i)) (hpA : ∀ i, (p i : H →L[ℂ] H) ∈ A)
    (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    (projSupFamily p : H →L[ℂ] H) ∈ A := by
  rw [← A.commutant_commutant, mem_commutant_iff]
  intro B hB
  ext ξ
  have h1 : HasSum (fun i ↦ (B * (p i : H →L[ℂ] H)) ξ)
      ((B * (projSupFamily p : H →L[ℂ] H)) ξ) :=
    (projSupFamily_hasSum_of_pairwise_mul_eq_zero p hp horth ξ).mapL B
  have h2 : HasSum (fun i ↦ ((p i : H →L[ℂ] H) * B) ξ)
      (((projSupFamily p : H →L[ℂ] H) * B) ξ) :=
    projSupFamily_hasSum_of_pairwise_mul_eq_zero p hp horth (B ξ)
  have heq : (fun i ↦ (B * (p i : H →L[ℂ] H)) ξ) =
      (fun i ↦ ((p i : H →L[ℂ] H) * B) ξ) := by
    funext i
    rw [mem_commutant_iff.mp hB (p i).1 (hpA i)]
  rw [heq] at h1
  exact h1.unique h2

private lemma isCentral_projSupFamily_of_isCentral {M : VonNeumannAlgebra H} {ι : Type*}
    (z : ι → M) (hz : ∀ i, IsCentralStarProjection (z i))
    (horth : ∀ i j, i ≠ j → z i * z j = 0) :
    IsCentralStarProjection (projSupFamily z) := by
  refine ⟨isStarProjection_projSupFamily z, fun x ↦ Subtype.ext ?_⟩
  ext ξ
  have h1 : HasSum (fun i ↦ ((x : H →L[ℂ] H) * (z i : H →L[ℂ] H)) ξ)
      (((x : H →L[ℂ] H) * (projSupFamily z : H →L[ℂ] H)) ξ) :=
    (projSupFamily_hasSum_of_pairwise_mul_eq_zero z (fun i ↦ (hz i).1) horth ξ).mapL x.1
  have h2 : HasSum (fun i ↦ ((z i : H →L[ℂ] H) * (x : H →L[ℂ] H)) ξ)
      (((projSupFamily z : H →L[ℂ] H) * (x : H →L[ℂ] H)) ξ) :=
    projSupFamily_hasSum_of_pairwise_mul_eq_zero z (fun i ↦ (hz i).1) horth (x.1 ξ)
  have heq : (fun i ↦ ((x : H →L[ℂ] H) * (z i : H →L[ℂ] H)) ξ) =
      (fun i ↦ ((z i : H →L[ℂ] H) * (x : H →L[ℂ] H)) ξ) := by
    funext i
    exact congrArg (fun T : H →L[ℂ] H ↦ T ξ) (congrArg Subtype.val ((hz i).2 x))
  rw [heq] at h1
  exact h1.unique h2

/-- **Kadison's MASA projection theorem** (Kadison 1984, Lemma 3.7): in any Type $\mathrm{I}_n$
concrete von Neumann algebra `M`, every maximal abelian von Neumann subalgebra `A` contains an
abelian projection `p` of `M` whose central support in `M` is `1`. -/
theorem exists_abelian_proj_in_masa_of_isTypeIn
    {M A : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n)
    (hA : IsMaximalAbelianSubalgebra M A) :
    ∃ p : M, (p : H →L[ℂ] H) ∈ A ∧ StarProjection.IsAbelianProjection p ∧
      centralSupport M p = 1 := by
  let Good : Set M → Prop := fun S ↦
    (∀ p ∈ S, (p : H →L[ℂ] H) ∈ A ∧ IsAbelianProjection p ∧ p ≠ 0) ∧
    S.Pairwise fun p q ↦ centralSupport M p * centralSupport M q = 0
  have hchain : ∀ C ⊆ {S : Set M | Good S}, IsChain (· ⊆ ·) C →
      ∃ ub ∈ {S : Set M | Good S}, ∀ S ∈ C, S ⊆ ub := by
    intro C hC hCh
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun S hS ↦ Set.subset_sUnion_of_mem hS⟩
    · rintro p ⟨S, hSC, hpS⟩
      exact (hC hSC).1 p hpS
    · rintro p ⟨S₁, hS₁, hp₁⟩ q ⟨S₂, hS₂, hq₂⟩ hpq
      rcases hCh.total hS₁ hS₂ with h12 | h21
      · exact (hC hS₂).2 (h12 hp₁) hq₂ hpq
      · exact (hC hS₁).2 hp₁ (h21 hq₂) hpq
  obtain ⟨S, hS_good, hS_max⟩ := zorn_subset {S : Set M | Good S} hchain
  have hS_orth_cs : ∀ x y : S, x ≠ y → centralSupport M x.1 * centralSupport M y.1 = 0 :=
    fun x y hxy ↦ hS_good.2 x.2 y.2 (fun h ↦ hxy (Subtype.ext h))
  have hS_orth : ∀ x y : S, x ≠ y → x.1 * y.1 = 0 := fun x y hxy ↦
    mul_eq_zero_of_projLe (hS_good.1 y.1 y.2).2.1.1
      (isCentralStarProjection_centralSupport M y.1).1
      (projLe_centralSupport M (hS_good.1 x.1 x.2).2.1.1)
      (projLe_centralSupport M (hS_good.1 y.1 y.2).2.1.1)
      (hS_orth_cs x y hxy)
  let p₀ : M := projSupFamily (fun x : S ↦ x.1)
  let c₀ : M := projSupFamily (fun x : S ↦ centralSupport M x.1)
  have hp₀_proj : IsStarProjection p₀ := isStarProjection_projSupFamily _
  have hp₀_A : (p₀ : H →L[ℂ] H) ∈ A :=
    projSupFamily_mem_of_forall_mem (fun x : S ↦ x.1)
      (fun x ↦ (hS_good.1 x.1 x.2).2.1.1) (fun x ↦ (hS_good.1 x.1 x.2).1) hS_orth
  have hc₀_cent : IsCentralStarProjection c₀ :=
    isCentral_projSupFamily_of_isCentral (fun x : S ↦ centralSupport M x.1)
      (fun x ↦ isCentralStarProjection_centralSupport M x.1) hS_orth_cs
  have hp₀_le_c₀ : ProjLe p₀ c₀ :=
    projSupFamily_projLe (fun x : S ↦ (hS_good.1 x.1 x.2).2.1.1) hc₀_cent.1 fun x ↦
      (projLe_centralSupport M (hS_good.1 x.1 x.2).2.1.1).trans
        (projLe_projSupFamily (fun y : S ↦ centralSupport M y.1)
          (fun y ↦ (isCentralStarProjection_centralSupport M y.1).1) x)
  have hp₀_mul_cs : ∀ a : S, p₀ * centralSupport M a.1 = a.1 := fun a ↦ by
    refine Subtype.ext ?_
    ext ξ
    have hsum := projSupFamily_hasSum_of_pairwise_mul_eq_zero (fun x : S ↦ x.1)
      (fun x ↦ (hS_good.1 x.1 x.2).2.1.1) hS_orth ((centralSupport M a.1 : H →L[ℂ] H) ξ)
    have hsingle : ∀ x : S, x ≠ a →
        (x.1 : H →L[ℂ] H) ((centralSupport M a.1 : H →L[ℂ] H) ξ) = 0 := fun x hxa ↦ by
      have hmul : x.1 * centralSupport M a.1 = 0 := by
        rw [← (projLe_centralSupport M (hS_good.1 x.1 x.2).2.1.1).mul_eq, mul_assoc,
          hS_orth_cs x a hxa, mul_zero]
      exact congrArg (fun T : H →L[ℂ] H ↦ T ξ) (congrArg Subtype.val hmul)
    have hsum' : HasSum (fun x : S ↦ (x.1 : H →L[ℂ] H) ((centralSupport M a.1 : H →L[ℂ] H) ξ))
        ((a.1 : H →L[ℂ] H) ((centralSupport M a.1 : H →L[ℂ] H) ξ)) :=
      hasSum_single a hsingle
    have heq := hsum.unique hsum'
    change (p₀ * centralSupport M a.1 : M).1 ξ = a.1.1 ξ
    rw [show (p₀ * centralSupport M a.1 : M).1 ξ =
        p₀.1 ((centralSupport M a.1 : H →L[ℂ] H) ξ) from rfl, heq]
    have hmul_a : a.1 * centralSupport M a.1 = a.1 :=
      (projLe_centralSupport M (hS_good.1 a.1 a.2).2.1.1).mul_eq
    exact congrArg (fun T : H →L[ℂ] H ↦ T ξ) (congrArg Subtype.val hmul_a)
  have hp₀_ab : IsAbelianProjection p₀ := by
    refine ⟨hp₀_proj, fun x y ↦ ?_⟩
    let T : M := (p₀ * x * p₀) * (p₀ * y * p₀) - (p₀ * y * p₀) * (p₀ * x * p₀)
    suffices hT : T = 0 from sub_eq_zero.mp hT
    refine Subtype.ext ?_
    ext ξ
    have hTc₀ : T * c₀ = T := by
      simp only [T, sub_mul, mul_assoc, hp₀_le_c₀.mul_eq]
    have hsum : HasSum (fun a : S ↦ (T * centralSupport M a.1 : M).1 ξ)
        ((T * c₀ : M).1 ξ) :=
      (projSupFamily_hasSum_of_pairwise_mul_eq_zero (fun a : S ↦ centralSupport M a.1)
        (fun a ↦ (isCentralStarProjection_centralSupport M a.1).1) hS_orth_cs ξ).mapL T.1
    have hzero : ∀ a : S, (T * centralSupport M a.1 : M) = 0 := fun a ↦ by
      let za := centralSupport M a.1
      have hza : IsCentralStarProjection za := isCentralStarProjection_centralSupport M a.1
      have hcut : ∀ u : M, (p₀ * u * p₀) * za = a.1 * u * a.1 := fun u ↦ by
        calc (p₀ * u * p₀) * za = (p₀ * u) * (p₀ * (za * za)) := by rw [hza.1.1.eq, mul_assoc]
          _ = (p₀ * u) * ((p₀ * za) * za) := by rw [mul_assoc p₀ za za]
          _ = (p₀ * u) * (za * (p₀ * za)) := by rw [hza.2 (p₀ * za)]
          _ = ((p₀ * u) * za) * (p₀ * za) := by simp only [mul_assoc]
          _ = (p₀ * (u * za)) * (p₀ * za) := by rw [mul_assoc p₀ u za]
          _ = (p₀ * (za * u)) * (p₀ * za) := by rw [hza.2 u]
          _ = (p₀ * za) * u * (p₀ * za) := by simp only [mul_assoc]
          _ = a.1 * u * a.1 := by rw [hp₀_mul_cs a]
      have hprod : ∀ u v : M, ((p₀ * u * p₀) * (p₀ * v * p₀)) * za =
          (a.1 * u * a.1) * (a.1 * v * a.1) := fun u v ↦ by
        calc ((p₀ * u * p₀) * (p₀ * v * p₀)) * za
            = (p₀ * u * p₀) * ((p₀ * v * p₀) * (za * za)) := by rw [hza.1.1.eq, mul_assoc]
          _ = (p₀ * u * p₀) * (((p₀ * v * p₀) * za) * za) := by rw [mul_assoc (p₀ * v * p₀) za za]
          _ = (p₀ * u * p₀) * (za * ((p₀ * v * p₀) * za)) := by rw [hza.2 ((p₀ * v * p₀) * za)]
          _ = ((p₀ * u * p₀) * za) * ((p₀ * v * p₀) * za) := by simp only [mul_assoc]
          _ = (a.1 * u * a.1) * (a.1 * v * a.1) := by rw [hcut u, hcut v]
      rw [show T * za = ((p₀ * x * p₀) * (p₀ * y * p₀)) * za -
          ((p₀ * y * p₀) * (p₀ * x * p₀)) * za from sub_mul _ _ _,
        hprod x y, hprod y x, (hS_good.1 a.1 a.2).2.1.corner_mul_comm x y, sub_self]
    rw [hTc₀] at hsum
    have hsum0 : HasSum (fun a : S ↦ (T * centralSupport M a.1 : M).1 ξ) 0 := by
      simp_rw [hzero]
      exact hasSum_zero
    exact hsum.unique hsum0
  have hcs_eq : centralSupport M p₀ = c₀ := by
    apply ProjLe.antisymm (isCentralStarProjection_centralSupport M p₀).1 hc₀_cent.1
    · exact projLe_central_of_mul_eq_self M hc₀_cent (hp₀_le_c₀.mul_eq_right hp₀_proj hc₀_cent.1)
    · exact projSupFamily_projLe (fun x : S ↦ (isCentralStarProjection_centralSupport M x.1).1)
        (isCentralStarProjection_centralSupport M p₀).1 fun x ↦
          centralSupport_mono_projLe M (hS_good.1 x.1 x.2).2.1.1 hp₀_proj
            (projLe_projSupFamily (fun y : S ↦ y.1) (fun y ↦ (hS_good.1 y.1 y.2).2.1.1) x)
  have hc₀_one : c₀ = 1 := by
    by_contra hne
    have h1c := isCentral_one_sub hc₀_cent
    have h1c0 : 1 - c₀ ≠ 0 := fun h ↦ hne (sub_eq_zero.mp h).symm
    have h1cA : (1 - c₀).1 ∈ A := mem_masa_of_isCentral hA h1c
    let M' := cornerVonNeumannAlgebra M (1 - c₀).2 (isStarProjection_coe h1c.1)
    let A' := cornerVonNeumannAlgebra A h1cA (isStarProjection_coe h1c.1)
    have hM'_type : IsTypeIn M' n := isTypeIn_centralCorner hM h1c h1c0
    have hA'_masa : IsMaximalAbelianSubalgebra M' A' :=
      isMaximalAbelianSubalgebra_corner hA h1c.1 h1cA
    obtain ⟨r', hr'A, hr'_ab, hr'0⟩ :=
      exists_nonzero_abelian_proj_in_masa_of_isTypeIn n hM'_type hA'_masa
    let r : M := cornerEmbed M (1 - c₀).2 (isStarProjection_coe h1c.1) r'
    have hrA : r.1 ∈ A := (mem_cornerVonNeumannAlgebra_iff (M := A)).mp hr'A
    have hr_ab : IsAbelianProjection r := isAbelianProjection_cornerEmbed h1c.1 hr'_ab
    have hr0 : r ≠ 0 := fun h ↦ hr'0 <|
      cornerEmbed_injective M (1 - c₀).2 (isStarProjection_coe h1c.1)
        (h.trans (cornerEmbed_zero h1c.1).symm)
    have hr_le : ProjLe r (1 - c₀) := projLe_cornerEmbed_self h1c.1 r'
    have hcsr_le : ProjLe (centralSupport M r) (1 - c₀) :=
      projLe_central_of_mul_eq_self M h1c (hr_le.mul_eq_right hr_ab.1 h1c.1)
    have hcsr_orth : ∀ q ∈ S, centralSupport M r * centralSupport M q = 0 := fun q hqS ↦
      mul_eq_zero_of_projLe (isCentralStarProjection_centralSupport M q).1 hc₀_cent.1
        hcsr_le (projLe_projSupFamily (fun y : S ↦ centralSupport M y.1)
          (fun y ↦ (isCentralStarProjection_centralSupport M y.1).1) ⟨q, hqS⟩)
        ((projLe_one c₀).sub_mul hc₀_cent.1 (.one M))
    have hgood_ins : Good (insert r S) := by
      refine ⟨?_, ?_⟩
      · rintro q (rfl | hqS)
        · exact ⟨hrA, hr_ab, hr0⟩
        · exact hS_good.1 q hqS
      · rintro q₁ (rfl | hq₁) q₂ (rfl | hq₂) hne
        · exact absurd rfl hne
        · exact hcsr_orth q₂ hq₂
        · exact mul_eq_zero_symm_of_isStarProjection
            (isCentralStarProjection_centralSupport M r).1
            (isCentralStarProjection_centralSupport M q₁).1 (hcsr_orth q₁ hq₁)
        · exact hS_good.2 hq₁ hq₂ hne
    have hr_mem : r ∈ S := hS_max hgood_ins (Set.subset_insert r S) (Set.mem_insert r S)
    have hcsr0 : centralSupport M r = 0 := by
      have := hcsr_orth r hr_mem
      rwa [(isCentralStarProjection_centralSupport M r).1.1.eq] at this
    exact hr0 ((centralSupport_eq_zero_iff M r).mp hcsr0)
  exact ⟨p₀, hp₀_A, hp₀_ab, hcs_eq.trans hc₀_one⟩

end KadisonLemma37

/-! ### Section 3: Kadison's Unitary Diagonalization Theorem (Theorem 3.19) -/

section MatrixDiagonalization

private lemma isAbelian_adjoin_singleton_of_isStarNormal {T : H →L[ℂ] H} [IsStarNormal T] :
    (adjoin ({T} : Set (H →L[ℂ] H))).IsAbelian := by
  rw [isAbelian_iff, adjoin_le_iff, Set.singleton_subset_iff]
  rw [coe_commutant_adjoin]
  rintro S (rfl | hS)
  · rfl
  · rw [Set.mem_star, Set.mem_singleton_iff] at hS
    have hS' : S = star T := by rw [← star_star S, hS]
    rw [hS']
    exact star_comm_self' T

private noncomputable def stdMatrixUnit (C : VonNeumannAlgebra H) (n : ℕ) (i j : Fin n) :
    CStarMatrix (Fin n) (Fin n) C :=
  CStarMatrix.ofMatrix (Matrix.single i j (1 : C))

private lemma stdMatrixUnit_apply (C : VonNeumannAlgebra H) (n : ℕ) (i j a b : Fin n) :
    stdMatrixUnit C n i j a b = if a = i ∧ b = j then 1 else 0 := by
  simp only [stdMatrixUnit, CStarMatrix.ofMatrix_apply, Matrix.single]
  by_cases ha : a = i <;> by_cases hb : b = j
  · subst ha; subst hb; simp
  · subst ha; simp [hb, Ne.symm hb]
  · subst hb; simp [ha, Ne.symm ha]
  · simp [ha, Ne.symm ha]

private lemma stdMatrixUnit_mul (C : VonNeumannAlgebra H) (n : ℕ) (i j k l : Fin n) :
    stdMatrixUnit C n i j * stdMatrixUnit C n k l =
      if j = k then stdMatrixUnit C n i l else 0 := by
  refine CStarMatrix.ext fun a b ↦ ?_
  rw [CStarMatrix.mul_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, stdMatrixUnit_apply]
    rw [Finset.sum_eq_single j]
    · by_cases ha : a = i <;> by_cases hb : b = l <;> simp [ha, hb]
    · intro c _ hcj; simp [hcj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · simp only [hjk, ↓reduceIte, CStarMatrix.zero_apply, stdMatrixUnit_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hcj : c = j
    · subst hcj; simp [hjk]
    · simp [hcj]

private lemma stdMatrixUnit_star (C : VonNeumannAlgebra H) (n : ℕ) (i j : Fin n) :
    star (stdMatrixUnit C n i j) = stdMatrixUnit C n j i := by
  refine CStarMatrix.ext fun a b ↦ ?_
  rw [CStarMatrix.star_apply, stdMatrixUnit_apply, stdMatrixUnit_apply]
  by_cases ha : a = j <;> by_cases hb : b = i <;> simp [ha, hb]

private lemma stdMatrixUnit_sum_diag (C : VonNeumannAlgebra H) (n : ℕ) :
    ∑ i : Fin n, stdMatrixUnit C n i i = 1 := by
  refine CStarMatrix.ext fun a b ↦ ?_
  rw [CStarMatrix.sum_apply, CStarMatrix.one_apply]
  simp only [stdMatrixUnit_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b <;> simp [hab, eq_comm]
  · intro c _ hca; simp [Ne.symm hca]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma isStarProjection_stdMatrixUnit (C : VonNeumannAlgebra H) (n : ℕ) (i : Fin n) :
    IsStarProjection (stdMatrixUnit C n i i) :=
  ⟨show stdMatrixUnit C n i i * stdMatrixUnit C n i i = stdMatrixUnit C n i i by
    rw [stdMatrixUnit_mul]; simp,
   stdMatrixUnit_star C n i i⟩

private lemma isAbelianProjection_stdMatrixUnit {C : VonNeumannAlgebra H} (hC : C.IsAbelian)
    (n : ℕ) (i : Fin n) :
    IsAbelianProjection (stdMatrixUnit C n i i) := by
  refine ⟨isStarProjection_stdMatrixUnit C n i, fun X Y ↦ CStarMatrix.ext fun a b ↦ ?_⟩
  have hcorner : ∀ (Z : CStarMatrix (Fin n) (Fin n) C) (r s : Fin n),
      (stdMatrixUnit C n i i * Z * stdMatrixUnit C n i i) r s =
        if r = i ∧ s = i then Z i i else 0 := fun Z r s ↦ by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
    · rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
      · simp only [stdMatrixUnit_apply]
        by_cases hr : r = i <;> by_cases hs : s = i <;> simp [hr, hs]
      · intro c _ hci; simp [stdMatrixUnit_apply, hci]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro c _ hci; simp [stdMatrixUnit_apply, hci]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, Finset.sum_eq_single i,
    Finset.sum_eq_single i]
  · rw [hcorner X a i, hcorner Y i b, hcorner Y a i, hcorner X i b]
    by_cases ha : a = i <;> by_cases hb : b = i
    · simp only [ha, hb, and_self, ↓reduceIte]
      exact Subtype.ext (hC.comm (X i i).2 (Y i i).2)
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  · intro c _ hci; rw [hcorner Y a c]; simp [hci]
  · intro h; exact absurd (Finset.mem_univ i) h
  · intro c _ hci; rw [hcorner X a c]; simp [hci]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma cstarMatrixEquiv_mul (C : VonNeumannAlgebra H) (n : ℕ)
    (X Y : CStarMatrix (Fin n) (Fin n) C) :
    cstarMatrixEquivMatrixVNA C n (X * Y) =
      cstarMatrixEquivMatrixVNA C n X * cstarMatrixEquivMatrixVNA C n Y :=
  (cstarMatrixEquivMatrixVNA C n).map_mul' X Y

private lemma cstarMatrixEquiv_star (C : VonNeumannAlgebra H) (n : ℕ)
    (X : CStarMatrix (Fin n) (Fin n) C) :
    cstarMatrixEquivMatrixVNA C n (star X) = star (cstarMatrixEquivMatrixVNA C n X) :=
  (cstarMatrixEquivMatrixVNA C n).map_star' X

private lemma cstarMatrixEquiv_zero (C : VonNeumannAlgebra H) (n : ℕ) :
    cstarMatrixEquivMatrixVNA C n 0 = 0 :=
  (cstarMatrixEquivMatrixVNA C n).toRingEquiv.map_zero

private lemma cstarMatrixEquiv_one (C : VonNeumannAlgebra H) (n : ℕ) :
    cstarMatrixEquivMatrixVNA C n 1 = 1 :=
  (cstarMatrixEquivMatrixVNA C n).toRingEquiv.map_one

private lemma isAbelianProjection_cstarMatrixEquiv_stdMatrixUnit {C : VonNeumannAlgebra H}
    (hC : C.IsAbelian) (n : ℕ) (i : Fin n) :
    IsAbelianProjection (cstarMatrixEquivMatrixVNA C n (stdMatrixUnit C n i i)) := by
  let eMat := cstarMatrixEquivMatrixVNA C n
  have hab := isAbelianProjection_stdMatrixUnit hC n i
  refine ⟨⟨show eMat (stdMatrixUnit C n i i) * eMat (stdMatrixUnit C n i i) =
        eMat (stdMatrixUnit C n i i) by
      rw [← cstarMatrixEquiv_mul, hab.1.1.eq],
    show star (eMat (stdMatrixUnit C n i i)) = eMat (stdMatrixUnit C n i i) by
      rw [← cstarMatrixEquiv_star, hab.1.2.star_eq]⟩, fun x y ↦ ?_⟩
  have hx : x = cstarMatrixEquivMatrixVNA C n (eMat.symm x) := (eMat.apply_symm_apply x).symm
  have hy : y = cstarMatrixEquivMatrixVNA C n (eMat.symm y) := (eMat.apply_symm_apply y).symm
  rw [hx, hy]
  simp only [← cstarMatrixEquiv_mul]
  exact congrArg (cstarMatrixEquivMatrixVNA C n)
    (hab.corner_mul_comm (eMat.symm x) (eMat.symm y))

private lemma murrayVonNeumannEquiv_cstarMatrixEquiv_stdMatrixUnit (C : VonNeumannAlgebra H)
    (n : ℕ) (i j : Fin n) :
    MurrayVonNeumannEquiv (cstarMatrixEquivMatrixVNA C n (stdMatrixUnit C n i i))
      (cstarMatrixEquivMatrixVNA C n (stdMatrixUnit C n j j)) :=
  ⟨cstarMatrixEquivMatrixVNA C n (stdMatrixUnit C n j i),
    by rw [← cstarMatrixEquiv_star, ← cstarMatrixEquiv_mul, stdMatrixUnit_star,
        stdMatrixUnit_mul]; simp,
    by rw [← cstarMatrixEquiv_star, ← cstarMatrixEquiv_mul, stdMatrixUnit_star,
        stdMatrixUnit_mul]; simp⟩

private lemma isTypeIn_matrixVNA_of_isAbelian {C : VonNeumannAlgebra H} (hC : C.IsAbelian)
    [Nontrivial C] (n : ℕ) : IsTypeIn (matrixVNA C (n + 1)) (n + 1) := by
  let eMat := cstarMatrixEquivMatrixVNA C (n + 1)
  let e : Fin (n + 1) → matrixVNA C (n + 1) :=
    fun i ↦ cstarMatrixEquivMatrixVNA C (n + 1) (stdMatrixUnit C (n + 1) i i)
  have hnt : Nontrivial (matrixVNA C (n + 1)) := by
    refine ⟨⟨e 0, 0, fun h ↦ ?_⟩⟩
    have h0 : stdMatrixUnit C (n + 1) 0 0 = 0 :=
      eMat.injective (h.trans (cstarMatrixEquiv_zero C (n + 1)).symm)
    have h10 : (1 : C) = 0 := by
      have := congrArg (fun M : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) C ↦ M 0 0) h0
      simp [stdMatrixUnit_apply] at this
    exact one_ne_zero h10
  rw [isTypeIn_iff]
  refine ⟨Nat.succ_le_succ (Nat.zero_le n), hnt, e,
    fun i ↦ isAbelianProjection_cstarMatrixEquiv_stdMatrixUnit hC (n + 1) i, ?_,
    fun i j ↦ murrayVonNeumannEquiv_cstarMatrixEquiv_stdMatrixUnit C (n + 1) i j, ?_⟩
  · intro i j hij
    change cstarMatrixEquivMatrixVNA C (n + 1) (stdMatrixUnit C (n + 1) i i) *
      cstarMatrixEquivMatrixVNA C (n + 1) (stdMatrixUnit C (n + 1) j j) = 0
    rw [← cstarMatrixEquiv_mul, stdMatrixUnit_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      cstarMatrixEquiv_zero]
  · change ∑ i : Fin (n + 1), eMat.toAddMonoidHom (stdMatrixUnit C (n + 1) i i) = 1
    rw [← map_sum, stdMatrixUnit_sum_diag]
    exact cstarMatrixEquiv_one C (n + 1)

private lemma exists_unitary_conj_eq_of_equiv_finite {M : VonNeumannAlgebra H}
    (hM : M.IsFinite) {p q : M} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : MurrayVonNeumannEquiv p q) :
    ∃ U : M, U ∈ unitary M ∧ U * p * star U = q := by
  have h1p : IsStarProjection (1 - p) := (projLe_one p).isStarProjection_sub hp (.one M)
  have h1q : IsStarProjection (1 - q) := (projLe_one q).isStarProjection_sub hq (.one M)
  have hsub : MurrayVonNeumannEquiv (1 - p) (1 - q) :=
    murrayVonNeumannEquiv_sub_of_isFiniteProjection_general (hM.isFiniteProjection (.one M))
      (.one M) hp hq (projLe_one p) (projLe_one q) (murrayVonNeumannEquiv_refl (.one M)) hpq
  let v₁ := hpq.normalizedWitness
  let v₂ := hsub.normalizedWitness
  have hv₁s : star v₁ * v₁ = p := hpq.star_normalizedWitness_mul_self hp hq
  have hv₁r : v₁ * star v₁ = q := hpq.normalizedWitness_mul_star_self hp hq
  have hv₁L : q * v₁ = v₁ := hpq.left_mul_normalizedWitness hq
  have hv₁R : v₁ * p = v₁ := hpq.normalizedWitness_mul_right hp
  have hv₂s : star v₂ * v₂ = 1 - p := hsub.star_normalizedWitness_mul_self h1p h1q
  have hv₂r : v₂ * star v₂ = 1 - q := hsub.normalizedWitness_mul_star_self h1p h1q
  have hv₂L : (1 - q) * v₂ = v₂ := hsub.left_mul_normalizedWitness h1q
  have hv₂R : v₂ * (1 - p) = v₂ := hsub.normalizedWitness_mul_right h1p
  have hq1q : q * (1 - q) = 0 := (projLe_one q).mul_sub hq
  have hp1p : p * (1 - p) = 0 := (projLe_one p).mul_sub hp
  have h1p_p : (1 - p) * p = 0 := (projLe_one p).sub_mul hp (.one M)
  have hv₁₂_s : star v₁ * v₂ = 0 := by
    calc star v₁ * v₂ = star (q * v₁) * ((1 - q) * v₂) := by rw [hv₁L, hv₂L]
      _ = star v₁ * (q * (1 - q)) * v₂ := by
        rw [star_mul, hq.2.star_eq]; simp only [mul_assoc]
      _ = 0 := by rw [hq1q, mul_zero, zero_mul]
  have hv₂₁_s : star v₂ * v₁ = 0 := by
    have := congrArg star hv₁₂_s
    simpa [star_mul] using this
  have hv₁₂_r : v₁ * star v₂ = 0 := by
    calc v₁ * star v₂ = (v₁ * p) * star (v₂ * (1 - p)) := by rw [hv₁R, hv₂R]
      _ = v₁ * (p * (1 - p)) * star v₂ := by
        rw [star_mul, h1p.2.star_eq]; simp only [mul_assoc]
      _ = 0 := by rw [hp1p, mul_zero, zero_mul]
  have hv₂₁_r : v₂ * star v₁ = 0 := by
    have := congrArg star hv₁₂_r
    simpa [star_mul] using this
  let U : M := v₁ + v₂
  refine ⟨U, ?_, ?_⟩
  · rw [Unitary.mem_iff]
    constructor
    · calc star U * U = star v₁ * v₁ + star v₁ * v₂ + (star v₂ * v₁ + star v₂ * v₂) := by
            simp only [U, star_add, add_mul, mul_add]; abel
        _ = p + 0 + (0 + (1 - p)) := by rw [hv₁s, hv₁₂_s, hv₂₁_s, hv₂s]
        _ = 1 := by simp
    · calc U * star U = v₁ * star v₁ + v₁ * star v₂ + (v₂ * star v₁ + v₂ * star v₂) := by
            simp only [U, star_add, add_mul, mul_add]; abel
        _ = q + 0 + (0 + (1 - q)) := by rw [hv₁r, hv₁₂_r, hv₂₁_r, hv₂r]
        _ = 1 := by simp
  · have hv₂p : v₂ * p = 0 := by rw [← hv₂R, mul_assoc, h1p_p, mul_zero]
    calc U * p * star U = (v₁ * p + v₂ * p) * (star v₁ + star v₂) := by
          simp only [U, add_mul, star_add]
      _ = v₁ * star v₁ + v₁ * star v₂ := by rw [hv₁R, hv₂p, add_zero, mul_add]
      _ = q := by rw [hv₁r, hv₁₂_r, add_zero]

private lemma isStarNormal_conj_unitary {A : Type*} [Ring A] [StarRing A] {U X : A}
    (hU : U ∈ unitary A) [IsStarNormal X] : IsStarNormal (U * X * star U) := by
  rw [isStarNormal_iff, Commute, SemiconjBy]
  have hUsU : star U * U = 1 := (Unitary.mem_iff.mp hU).1
  calc star (U * X * star U) * (U * X * star U)
      = U * star X * (star U * U) * X * star U := by
        simp only [star_mul, star_star, mul_assoc]
    _ = U * (star X * X) * star U := by rw [hUsU, mul_one]; simp only [mul_assoc]
    _ = U * (X * star X) * star U := by rw [star_comm_self' X]
    _ = (U * X * star U) * (U * star X * star U) := by
        calc U * (X * star X) * star U
            = U * X * (star U * U) * star X * star U := by
              rw [hUsU, mul_one]; simp only [mul_assoc]
          _ = (U * X * star U) * (U * star X * star U) := by simp only [mul_assoc]
    _ = (U * X * star U) * star (U * X * star U) := by
        simp only [star_mul, star_star, mul_assoc]

private lemma blockUnitary_mem {C : VonNeumannAlgebra H} {n : ℕ}
    {W₂ : CStarMatrix (Fin n) (Fin n) C} (hW₂ : W₂ ∈ unitary (CStarMatrix (Fin n) (Fin n) C)) :
    let Wblk : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) C :=
      CStarMatrix.ofMatrix fun i j ↦
        Fin.cases (Fin.cases (1 : C) (fun _ ↦ 0) j)
          (fun i' ↦ Fin.cases (0 : C) (fun j' ↦ W₂ i' j') j) i
    Wblk ∈ unitary (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) C) := by
  intro Wblk
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp hW₂
  have hW00 : Wblk 0 0 = 1 := rfl
  have hW0s : ∀ j : Fin n, Wblk 0 j.succ = 0 := fun _ ↦ rfl
  have hWs0 : ∀ i : Fin n, Wblk i.succ 0 = 0 := fun _ ↦ rfl
  have hWss : ∀ i j : Fin n, Wblk i.succ j.succ = W₂ i j := fun _ _ ↦ rfl
  rw [Unitary.mem_iff]
  constructor
  · refine CStarMatrix.ext fun i j ↦ ?_
    rw [CStarMatrix.mul_apply, Fin.sum_univ_succ, CStarMatrix.one_apply]
    simp only [CStarMatrix.star_apply]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [hW00, hWs0]
    · simp [hW00, hW0s, hWs0, (Fin.succ_ne_zero j').symm]
    · simp [hW00, hW0s, hWs0]
    · simp only [hW0s, hWss, star_zero, zero_mul, zero_add, Fin.succ_inj]
      have h := congrArg (fun M : CStarMatrix (Fin n) (Fin n) C ↦ M i' j') h1
      simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply] using h
  · refine CStarMatrix.ext fun i j ↦ ?_
    rw [CStarMatrix.mul_apply, Fin.sum_univ_succ, CStarMatrix.one_apply]
    simp only [CStarMatrix.star_apply]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [hW00, hW0s]
    · simp [hW00, hW0s, hWs0, (Fin.succ_ne_zero j').symm]
    · simp [hW00, hW0s, hWs0]
    · simp only [hWs0, hWss, star_zero, zero_mul, zero_add, Fin.succ_inj]
      have h := congrArg (fun M : CStarMatrix (Fin n) (Fin n) C ↦ M i' j') h2
      simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply] using h

/-- **Kadison's unitary diagonalization theorem** (Kadison 1984, Theorem 3.19): every normal
$n \times n$ $C^*$-matrix over an abelian concrete von Neumann algebra is unitarily equivalent
to a diagonal $C^*$-matrix. -/
theorem exists_unitary_diagonalization_cstarMatrix_of_isAbelian
    {C : VonNeumannAlgebra H} (hC : C.IsAbelian) {n : ℕ}
    (A : CStarMatrix (Fin n) (Fin n) C) [IsStarNormal A] :
    ∃ (W : CStarMatrix (Fin n) (Fin n) C) (d : Fin n → C),
      W ∈ unitary (CStarMatrix (Fin n) (Fin n) C) ∧
      W * A * star W = CStarMatrix.ofMatrix (Matrix.diagonal d) := by
  induction n with
  | zero =>
    exact ⟨1, Fin.elim0, one_mem _, CStarMatrix.ext fun i _ ↦ Fin.elim0 i⟩
  | succ n ih =>
    by_cases hnt : Nontrivial C
    · let M := matrixVNA C (n + 1)
      let eMat := cstarMatrixEquivMatrixVNA C (n + 1)
      have hM_type : IsTypeIn M (n + 1) := isTypeIn_matrixVNA_of_isAbelian hC n
      let A_M : M := cstarMatrixEquivMatrixVNA C (n + 1) A
      have hA_M_norm : IsStarNormal A_M.1 := by
        rw [isStarNormal_iff, Commute, SemiconjBy]
        have h : star A_M * A_M = A_M * star A_M := by
          change star (cstarMatrixEquivMatrixVNA C (n + 1) A) *
            cstarMatrixEquivMatrixVNA C (n + 1) A =
            cstarMatrixEquivMatrixVNA C (n + 1) A *
              star (cstarMatrixEquivMatrixVNA C (n + 1) A)
          rw [← cstarMatrixEquiv_star, ← cstarMatrixEquiv_mul, ← cstarMatrixEquiv_mul,
            star_comm_self' A]
        exact congrArg Subtype.val h
      let A₀ : VonNeumannAlgebra (Hn H (n + 1)) := adjoin ({A_M.1} : Set _)
      have hA₀M : A₀ ≤ M := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr A_M.2)
      have hA₀_ab : A₀.IsAbelian := isAbelian_adjoin_singleton_of_isStarNormal
      obtain ⟨𝒜, hA₀𝒜, h𝒜⟩ := exists_masa_ge_of_isAbelian hA₀M hA₀_ab
      obtain ⟨p, hp𝒜, hp_ab, hp_cs⟩ := exists_abelian_proj_in_masa_of_isTypeIn hM_type h𝒜
      have hA_M_𝒜 : A_M.1 ∈ 𝒜 := hA₀𝒜 (subset_adjoin _ (Set.mem_singleton _))
      have hp_comm : p * A_M = A_M * p := Subtype.ext (h𝒜.isAbelian.comm hp𝒜 hA_M_𝒜)
      let E₀ : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) C := stdMatrixUnit C (n + 1) 0 0
      let e₀ : M := cstarMatrixEquivMatrixVNA C (n + 1) E₀
      have he₀_ab : IsAbelianProjection e₀ :=
        isAbelianProjection_cstarMatrixEquiv_stdMatrixUnit hC (n + 1) 0
      have he₀_cs : centralSupport M e₀ = 1 := by
        let e : Fin (n + 1) → M :=
          fun i ↦ cstarMatrixEquivMatrixVNA C (n + 1) (stdMatrixUnit C (n + 1) i i)
        have hproj : ∀ i, IsStarProjection (e i) := fun i ↦
          (isAbelianProjection_cstarMatrixEquiv_stdMatrixUnit hC (n + 1) i).1
        have heq : ∀ i j, MurrayVonNeumannEquiv (e i) (e j) := fun i j ↦
          murrayVonNeumannEquiv_cstarMatrixEquiv_stdMatrixUnit C (n + 1) i j
        have hsum : ∑ i, e i = 1 := by
          change ∑ i, eMat.toAddMonoidHom (stdMatrixUnit C (n + 1) i i) = 1
          rw [← map_sum, stdMatrixUnit_sum_diag]
          exact cstarMatrixEquiv_one C (n + 1)
        exact centralSupport_eq_one_of_isTypeIn_basis hproj heq hsum 0
      have hp_eq_e₀ : MurrayVonNeumannEquiv p e₀ := by
        have h := murrayVonNeumannEquiv_of_abelian_centralSupport M he₀_ab hp_ab
          (by rw [hp_cs, he₀_cs]; exact projLe_refl (.one M))
        rwa [hp_cs, one_mul] at h
      obtain ⟨U₁, hU₁, hU₁_p⟩ := exists_unitary_conj_eq_of_equiv_finite hM_type.isFinite
        hp_ab.1 he₀_ab.1 hp_eq_e₀
      let W₁ : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) C := eMat.symm U₁
      have hU₁_eq : cstarMatrixEquivMatrixVNA C (n + 1) W₁ = U₁ := eMat.apply_symm_apply U₁
      have hW₁ : W₁ ∈ unitary (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) C) := by
        rw [Unitary.mem_iff] at hU₁ ⊢
        refine ⟨eMat.injective ?_, eMat.injective ?_⟩
        · change cstarMatrixEquivMatrixVNA C (n + 1) (star W₁ * W₁) =
            cstarMatrixEquivMatrixVNA C (n + 1) 1
          rw [cstarMatrixEquiv_mul, cstarMatrixEquiv_star, hU₁_eq, hU₁.1, cstarMatrixEquiv_one]
        · change cstarMatrixEquivMatrixVNA C (n + 1) (W₁ * star W₁) =
            cstarMatrixEquivMatrixVNA C (n + 1) 1
          rw [cstarMatrixEquiv_mul, cstarMatrixEquiv_star, hU₁_eq, hU₁.2, cstarMatrixEquiv_one]
      let A₁ : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) C := W₁ * A * star W₁
      have hA₁_norm : IsStarNormal A₁ := isStarNormal_conj_unitary hW₁
      have hA₁_comm : A₁ * E₀ = E₀ * A₁ := by
        apply eMat.injective
        have hA₁_eq : cstarMatrixEquivMatrixVNA C (n + 1) A₁ = U₁ * A_M * star U₁ := by
          change cstarMatrixEquivMatrixVNA C (n + 1) (W₁ * A * star W₁) = U₁ * A_M * star U₁
          rw [cstarMatrixEquiv_mul, cstarMatrixEquiv_mul, cstarMatrixEquiv_star, hU₁_eq]
        change cstarMatrixEquivMatrixVNA C (n + 1) (A₁ * E₀) =
          cstarMatrixEquivMatrixVNA C (n + 1) (E₀ * A₁)
        rw [cstarMatrixEquiv_mul C (n + 1) A₁ E₀, cstarMatrixEquiv_mul C (n + 1) E₀ A₁, hA₁_eq]
        change (U₁ * A_M * star U₁) * e₀ = e₀ * (U₁ * A_M * star U₁)
        rw [← hU₁_p]
        have hUsU : star U₁ * U₁ = 1 := (Unitary.mem_iff.mp hU₁).1
        calc (U₁ * A_M * star U₁) * (U₁ * p * star U₁)
            = U₁ * A_M * (star U₁ * U₁) * p * star U₁ := by simp only [mul_assoc]
          _ = U₁ * (A_M * p) * star U₁ := by rw [hUsU, mul_one]; simp only [mul_assoc]
          _ = U₁ * (p * A_M) * star U₁ := by rw [hp_comm]
          _ = U₁ * p * (star U₁ * U₁) * A_M * star U₁ := by
            rw [hUsU, mul_one]; simp only [mul_assoc]
          _ = (U₁ * p * star U₁) * (U₁ * A_M * star U₁) := by simp only [mul_assoc]
      have hA₁_0s : ∀ j : Fin n, A₁ 0 j.succ = 0 := fun j ↦ by
        have h := congrArg (fun X : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) C ↦ X 0 j.succ)
          hA₁_comm
        rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, Fin.sum_univ_succ,
          Fin.sum_univ_succ] at h
        simpa [E₀, stdMatrixUnit_apply, Fin.succ_ne_zero] using h.symm
      have hA₁_s0 : ∀ i : Fin n, A₁ i.succ 0 = 0 := fun i ↦ by
        have h := congrArg (fun X : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) C ↦ X i.succ 0)
          hA₁_comm
        rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, Fin.sum_univ_succ,
          Fin.sum_univ_succ] at h
        simpa [E₀, stdMatrixUnit_apply, Fin.succ_ne_zero] using h
      let B : CStarMatrix (Fin n) (Fin n) C := CStarMatrix.ofMatrix fun i j ↦ A₁ i.succ j.succ
      have hB_apply : ∀ i j : Fin n, B i j = A₁ i.succ j.succ := fun _ _ ↦ rfl
      have hB_norm : IsStarNormal B := by
        rw [isStarNormal_iff, Commute, SemiconjBy]
        refine CStarMatrix.ext fun i j ↦ ?_
        have h := congrArg (fun X : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) C ↦ X i.succ j.succ)
          (star_comm_self' A₁)
        rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, Fin.sum_univ_succ,
          Fin.sum_univ_succ] at h
        simp only [CStarMatrix.star_apply, hA₁_0s, hA₁_s0, star_zero, mul_zero,
          zero_add] at h
        simpa only [CStarMatrix.mul_apply, CStarMatrix.star_apply, hB_apply] using h
      obtain ⟨W₂, d', hW₂, hW₂_diag⟩ := ih B
      let Wblk : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) C :=
        CStarMatrix.ofMatrix fun i j ↦
          Fin.cases (Fin.cases (1 : C) (fun _ ↦ 0) j)
            (fun i' ↦ Fin.cases (0 : C) (fun j' ↦ W₂ i' j') j) i
      have hWblk : Wblk ∈ unitary (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) C) :=
        blockUnitary_mem hW₂
      have hW00 : Wblk 0 0 = 1 := rfl
      have hW0s : ∀ j : Fin n, Wblk 0 j.succ = 0 := fun _ ↦ rfl
      have hWs0 : ∀ i : Fin n, Wblk i.succ 0 = 0 := fun _ ↦ rfl
      have hWss : ∀ i j : Fin n, Wblk i.succ j.succ = W₂ i j := fun _ _ ↦ rfl
      refine ⟨Wblk * W₁, Fin.cons (A₁ 0 0) d', mul_mem hWblk hW₁, ?_⟩
      have hassoc : (Wblk * W₁) * A * star (Wblk * W₁) = Wblk * A₁ * star Wblk := by
        simp only [A₁, star_mul, mul_assoc]
      rw [hassoc]
      refine CStarMatrix.ext fun i j ↦ ?_
      rw [CStarMatrix.mul_apply, Fin.sum_univ_succ]
      simp only [CStarMatrix.mul_apply, Fin.sum_univ_succ, CStarMatrix.star_apply,
        CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [hW00, hW0s, hA₁_s0]
      · simp [hW00, hW0s, hWs0, hA₁_0s, (Fin.succ_ne_zero j').symm]
      · simp [hW00, hW0s, hWs0, hA₁_s0]
      · simp only [hWs0, hWss, hA₁_0s, hA₁_s0, zero_mul, mul_zero, star_zero, zero_add,
          Fin.succ_inj, Fin.cons_succ]
        have h := congrArg (fun X : CStarMatrix (Fin n) (Fin n) C ↦ X i' j') hW₂_diag
        simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
          Matrix.diagonal_apply, hB_apply] at h
        exact h
    · have : Subsingleton C := not_nontrivial_iff_subsingleton.mp hnt
      exact ⟨1, 0, one_mem _, CStarMatrix.ext fun _ _ ↦ Subsingleton.elim _ _⟩

end MatrixDiagonalization

end

end PaperLib.VonNeumannAlgebra
