module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.MeasureTheory.Measure.Real

import PaperLib.NumberTheory.GeometryOfNumbers.OrthantSimplexDensity
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.AdaptedBasis
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Blichfeldt's Affine-Rank Lattice-Point Bounds

Upper bounds on the cardinality of finite lattice point sets in convex sets via affine rank:

1. **Integer-lattice bound**: for any finite subset `S ⊆ ℤⁿ` containing `n + 1` affinely
   independent points, `|S| ≤ n! * vol(conv(S)) + n`.
2. **General lattice bound**: for any finite lattice subset `S ⊆ L ∩ V` of a convex set `V`
   with `μ V ≠ ⊤` containing `dim E + 1` affinely independent points,
   `|S| ≤ (dim E)! * μ.real V / covolume L μ + dim E`.
3. **Origin specialization (`0 ∈ V`)**: if `0 ∈ V` and `V` is bounded with `L ∩ V` spanning `E`,
   then `|(L : Set E) ∩ V| ≤ (dim E)! * μ.real V / covolume L μ + dim E`.
4. **Sharpness counterexample**: `0 ∈ V` cannot be omitted under linear-rank alone (`ℝ²` witness).

## Main declarations

- `ZLattice.card_le_factorial_mul_volumeReal_convexHull_add`
- `ZLattice.card_inter_le_factorial_mul_measureReal_div_covolume_add`
- `ZLattice.card_inter_le_factorial_mul_measureReal_div_covolume_add_of_zero_mem`
- `ZLattice.blichfeldt_not_zero_mem_counterexample`
-/

public section

open Filter MeasureTheory Metric Set Submodule
open scoped ENNReal Pointwise Topology

namespace ZLattice

private def intCastFin (n : ℕ) (z : Fin n → ℤ) : Fin n → ℝ := fun j ↦ (z j : ℝ)

private theorem intCastFin_injective (n : ℕ) : Function.Injective (intCastFin n) :=
  fun _ _ hab ↦ funext fun i ↦ Int.cast_injective (congrFun hab i)

private theorem convex_orthantSimplex_one (n : ℕ) : Convex ℝ (orthantSimplex n (1 : ℝ)) := by
  intro x hx y hy a b ha hb hab
  rw [mem_orthantSimplex_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  calc ∑ i : Fin n, (a • x + b • y) i
      = a * (∑ i : Fin n, x i) + b * (∑ i : Fin n, y i) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := by gcongr; exacts [hx.2, hy.2]
    _ = 1 := by linarith

private theorem volumeReal_convexHull_simplex_ge_inv_factorial {n : ℕ}
    {p : Fin (n + 1) → (Fin n → ℤ)} (hp : AffineIndependent ℝ (fun i ↦ intCastFin n (p i))) :
    (1 : ℝ) / (n.factorial : ℝ) ≤
      volume.real (convexHull ℝ (Set.range (fun i ↦ intCastFin n (p i)))) := by
  classical
  let q : Fin (n + 1) → (Fin n → ℝ) := fun i ↦ intCastFin n (p i)
  let M_int : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun j i ↦ p i.succ j - p 0 j
  let M : Matrix (Fin n) (Fin n) ℝ := M_int.map (Int.castRingHom ℝ)
  let f : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x ↦ q 0 + Matrix.toLin' M x
      linear := Matrix.toLin' M
      map_vadd' := fun x v ↦ by simp only [vadd_eq_add, map_add]; abel }
  have hf_img : convexHull ℝ (Set.range q) = f '' orthantSimplex n 1 := by
    refine le_antisymm (convexHull_min ?_ ((convex_orthantSimplex_one n).affine_image f)) ?_
    · rintro _ ⟨i, rfl⟩
      refine Fin.cases ⟨0, ?_, by simp [f]⟩ (fun k ↦ ⟨Pi.single k 1, ?_, ?_⟩) i
      · exact mem_orthantSimplex_iff.mpr ⟨fun _ ↦ le_rfl, by simp⟩
      · exact mem_orthantSimplex_iff.mpr
          ⟨fun j ↦ by by_cases hj : j = k <;> simp [hj], by simp⟩
      · ext j; simp [f, Matrix.toLin'_apply, M, M_int, q, intCastFin]
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_orthantSimplex_iff] at hx
      let w : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ i : Fin n, x i) x
      have hw1 : ∑ j : Fin (n + 1), w j = 1 := by simp [w, Fin.sum_univ_succ]
      refine mem_convexHull_of_exists_fintype w q
        (Fin.cases (sub_nonneg.mpr hx.2) hx.1) hw1 Set.mem_range_self ?_
      ext j
      have hcm : (∑ k : Fin (n + 1), w k • q k) j =
          (1 - ∑ i : Fin n, x i) * (p 0 j : ℝ) + ∑ i : Fin n, x i * (p i.succ j : ℝ) := by
        simp [w, q, intCastFin, Fin.sum_univ_succ]
      have hmul : (f x) j =
          (p 0 j : ℝ) + ∑ i : Fin n, ((p i.succ j : ℝ) - (p 0 j : ℝ)) * x i := by
        change q 0 j + (Matrix.toLin' M x) j = _
        simp [q, intCastFin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, M_int]
      have hsub : ∑ i : Fin n, ((p i.succ j : ℝ) - (p 0 j : ℝ)) * x i =
          (∑ i : Fin n, x i * (p i.succ j : ℝ)) - (∑ i : Fin n, x i) * (p 0 j : ℝ) := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
  have hcol_li : LinearIndependent ℝ M.col := by
    have hcomp : M.col = (fun j : {i : Fin (n + 1) // i ≠ 0} ↦ q j -ᵥ q 0) ∘
        (fun i : Fin n ↦ ⟨i.succ, Fin.succ_ne_zero i⟩) := by
      ext i j; simp [M, M_int, q, intCastFin]
    rw [hcomp]
    exact ((affineIndependent_iff_linearIndependent_vsub ℝ q 0).mp hp).comp _
      fun _ _ hab ↦ Fin.succ_inj.mp (congrArg Subtype.val hab)
  have hMint_ne : M_int.det ≠ 0 := fun h0 ↦ by
    have hM0 : M.det = 0 := by
      rw [show M.det = (M_int.det : ℝ) from ((Int.castRingHom ℝ).map_det M_int).symm,
        h0, Int.cast_zero]
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM0
    have hsum : ∑ i : Fin n, v i • M.col i = 0 := by
      ext j; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv j
    exact hv0 (funext fun i ↦ (Fintype.linearIndependent_iff.mp hcol_li) v hsum i)
  have hMint_abs : (1 : ℝ) ≤ |(M_int.det : ℝ)| := by exact_mod_cast Int.one_le_abs hMint_ne
  have hvol : volume (convexHull ℝ (Set.range q)) =
      ENNReal.ofReal |(M_int.det : ℝ)| * ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
    rw [hf_img, Measure.addHaar_image_affineMap volume f (orthantSimplex n 1),
      volume_orthantSimplex n zero_le_one, one_pow]
    have hdet : LinearMap.det f.linear = (M_int.det : ℝ) := by
      change LinearMap.det (Matrix.toLin' M) = _; rw [LinearMap.det_toLin']
      exact ((Int.castRingHom ℝ).map_det M_int).symm
    rw [hdet]
  rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (by positivity)]
  calc (1 : ℝ) / (n.factorial : ℝ) = 1 * (1 / (n.factorial : ℝ)) := (one_mul _).symm
    _ ≤ |(M_int.det : ℝ)| * (1 / (n.factorial : ℝ)) := by gcongr

private theorem abs_sum_range_mul_le_pow_sub_one {M : ℤ} (hM : 1 ≤ M) (d : ℕ → ℤ)
    {k : ℕ} (hd : ∀ i < k, |d i| ≤ M - 1) :
    |∑ i ∈ Finset.range k, M ^ i * d i| ≤ M ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hMk : 0 ≤ M ^ k := pow_nonneg (by omega) k
    calc |∑ i ∈ Finset.range k, M ^ i * d i + M ^ k * d k|
        ≤ |∑ i ∈ Finset.range k, M ^ i * d i| + |M ^ k * d k| := abs_add_le _ _
      _ = |∑ i ∈ Finset.range k, M ^ i * d i| + M ^ k * |d k| := by
          rw [abs_mul, abs_of_nonneg hMk]
      _ ≤ (M ^ k - 1) + M ^ k * (M - 1) :=
          add_le_add (ih fun i hi ↦ hd i (Nat.lt_succ_of_lt hi))
            (mul_le_mul_of_nonneg_left (hd k (Nat.lt_succ_self k)) hMk)
      _ = M ^ (k + 1) - 1 := by rw [pow_succ]; ring

private theorem exists_peel_mem_notMem_convexHull_erase {n : ℕ} (hn : 0 < n)
    {S : Finset (Fin n → ℤ)} (hS : S.Nonempty) :
    ∃ w ∈ S,
      intCastFin n w ∉ convexHull ℝ (intCastFin n '' ((S.erase w : Finset _) : Set _)) := by
  let B : ℤ := ∑ z ∈ S, ∑ i : Fin n, |z i|
  have hB_bound : ∀ z ∈ S, ∀ i : Fin n, |z i| ≤ B := fun z hz i ↦
    (Finset.single_le_sum (f := fun j : Fin n ↦ |z j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun u : Fin n → ℤ ↦ ∑ j : Fin n, |u j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hz)
  have hB_nonneg : 0 ≤ B :=
    let ⟨z₀, hz₀⟩ := hS; (abs_nonneg _).trans (hB_bound z₀ hz₀ ⟨0, hn⟩)
  let M : ℤ := 2 * B + 1
  have hM : 1 ≤ M := by omega
  let ℓ : (Fin n → ℤ) → ℤ := fun z ↦ ∑ i : Fin n, M ^ (i : ℕ) * z i
  have hinj : Set.InjOn ℓ (S : Set (Fin n → ℤ)) := fun a ha b hb hab ↦ by
    by_contra hne
    let d : Fin n → ℤ := fun i ↦ a i - b i
    let nz : Finset (Fin n) := Finset.univ.filter fun i ↦ d i ≠ 0
    have hnz_ne : nz.Nonempty := by
      by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      exact hne (funext fun i ↦ sub_eq_zero.mp <| by_contra fun h ↦
        Finset.notMem_empty i (h_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    let k : Fin n := nz.max' hnz_ne
    have hdk_nz : d k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nz hnz_ne)).2
    have hgt0 : ∀ i : Fin n, k < i → d i = 0 := fun i hi ↦ by_contra fun h ↦
      (Finset.le_max' nz i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)).not_gt hi
    have hdiff0 : ∑ i : Fin n, M ^ (i : ℕ) * d i = 0 := by
      rw [show ∑ i : Fin n, M ^ (i : ℕ) * d i = ℓ a - ℓ b by
        simp only [ℓ, d, mul_sub, Finset.sum_sub_distrib], hab, sub_self]
    have hsplit : ∑ i : Fin n, M ^ (i : ℕ) * d i =
        (∑ i ∈ Finset.univ.filter (· < k), M ^ (i : ℕ) * d i) + M ^ (k : ℕ) * d k := by
      rw [← Finset.sum_subset (Finset.filter_subset (· ≤ k) Finset.univ) fun i _ hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        rw [hgt0 i hi, mul_zero],
        show Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) from
          Finset.ext fun i ↦ by simp [le_iff_eq_or_lt],
        Finset.sum_insert (by simp), add_comm]
    have hlow : ∑ i ∈ Finset.univ.filter (· < k), M ^ (i : ℕ) * d i =
        ∑ j ∈ Finset.range (k : ℕ), M ^ j * (if hj : j < n then d ⟨j, hj⟩ else 0) :=
      Finset.sum_bij (fun i _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans k.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
        (fun i _ ↦ by simp)
    have hbound : |∑ i ∈ Finset.univ.filter (· < k), M ^ (i : ℕ) * d i| ≤ M ^ (k : ℕ) - 1 := by
      rw [hlow]; refine abs_sum_range_mul_le_pow_sub_one hM _ fun j _ ↦ ?_
      split_ifs with hj_lt
      · have habs : |d ⟨j, hj_lt⟩| ≤ 2 * B :=
          (abs_sub _ _).trans (by linarith [hB_bound a ha ⟨j, hj_lt⟩, hB_bound b hb ⟨j, hj_lt⟩])
        omega
      · simp [M]; omega
    have hterm : M ^ (k : ℕ) ≤ |M ^ (k : ℕ) * d k| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by omega) _)]
      exact le_mul_of_one_le_right (pow_nonneg (by omega) _) (Int.one_le_abs hdk_nz)
    have heq_neg : M ^ (k : ℕ) * d k = - ∑ i ∈ Finset.univ.filter (· < k), M ^ (i : ℕ) * d i :=
      by linarith [hdiff0, hsplit]
    linarith [show |M ^ (k : ℕ) * d k| = |∑ i ∈ Finset.univ.filter (· < k), M ^ (i : ℕ) * d i| by
      rw [heq_neg, abs_neg]]
  obtain ⟨w, hwS, hw_max⟩ := S.exists_max_image ℓ hS
  refine ⟨w, hwS, ?_⟩
  let fR : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : Fin n, (M : ℝ) ^ (i : ℕ) * x i
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hfR_cast : ∀ z : Fin n → ℤ, fR (intCastFin n z) = (ℓ z : ℝ) := fun z ↦ by
    simp [fR, ℓ, intCastFin]
  have hsub : convexHull ℝ (intCastFin n '' ((S.erase w : Finset _) : Set _)) ⊆
      {x : Fin n → ℝ | fR x ≤ (ℓ w : ℝ) - 1} := by
    refine convexHull_min ?_ ((convex_Iic _).linear_preimage fR)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hy_ne, hyS⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hy)
    have hlt : ℓ y < ℓ w := lt_of_le_of_ne (hw_max y hyS) fun heq ↦ hy_ne (hinj hyS hwS heq)
    rw [Set.mem_ofPred_eq, hfR_cast]; exact_mod_cast (show ℓ y ≤ ℓ w - 1 by omega)
  intro hw_mem; have hw_le := hsub hw_mem; rw [Set.mem_ofPred_eq, hfR_cast] at hw_le; linarith

private def snocLinEquiv (m : ℕ) : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin m → ℝ) :=
  { toFun := fun x ↦ (x (Fin.last m), Fin.init x)
    invFun := fun p ↦ Fin.snoc p.2 p.1
    map_add' := fun _ _ ↦ by ext <;> simp [Fin.init]
    map_smul' := fun _ _ ↦ by ext <;> simp [Fin.init]
    left_inv := Fin.snoc_init_self
    right_inv := fun _ ↦ by ext <;> simp [Fin.init] }

private theorem pyramid_volumeReal_le {m : ℕ} {K : Set (Fin m → ℝ)} (hK_meas : MeasurableSet K)
    (u : Fin m → ℝ) {c : ℝ} (hc : c ≠ 0) :
    let L_shear : ℝ × (Fin m → ℝ) →ₗ[ℝ] ℝ × (Fin m → ℝ) :=
      { toFun := fun p ↦ (c * p.1, p.2 + p.1 • u)
        map_add' := fun _ _ ↦ by ext <;> simp [mul_add, add_smul, add_assoc, add_left_comm]
        map_smul' := fun _ _ ↦ by ext <;> simp [smul_smul, mul_left_comm] }
    let pyr₀ : Set (ℝ × (Fin m → ℝ)) := {p | p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ (1 - p.1)⁻¹ • p.2 ∈ K}
    ENNReal.ofReal (|c| / (m + 1 : ℝ)) * volume K ≤
      volume ((snocLinEquiv m).symm '' (L_shear '' pyr₀)) ∧
      (snocLinEquiv m).symm '' (L_shear '' pyr₀) ⊆
        convexHull ℝ (((snocLinEquiv m).symm '' (({0} : Set ℝ) ×ˢ K)) ∪
          {(snocLinEquiv m).symm (c, u)}) := by
  intro L_shear pyr₀
  have hmeas_pyr : MeasurableSet pyr₀ := by
    rw [show pyr₀ = {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ico (0 : ℝ) 1} ∩
        ((fun p : ℝ × (Fin m → ℝ) ↦ (1 - p.1)⁻¹ • p.2) ⁻¹' K) by ext p; simp [pyr₀]]
    exact (measurableSet_Ico.preimage measurable_fst).inter
      (hK_meas.preimage (((measurable_const.sub measurable_fst).inv).smul measurable_snd))
  let eMeas := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  have he_mp : MeasurePreserving eMeas volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  have he_eq : ∀ x : Fin (m + 1) → ℝ, eMeas x = snocLinEquiv m x := fun x ↦ by
    ext i <;> [rfl; simp [eMeas, snocLinEquiv, Fin.init, MeasurableEquiv.piFinSuccAbove]]
  have hdet_shear : LinearMap.det L_shear = c := by
    let b := (Module.Basis.singleton Unit ℝ).prod (Pi.basisFun ℝ (Fin m))
    have hmat : LinearMap.toMatrix b b L_shear =
        Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) 0
          (Matrix.of fun (i : Fin m) (_ : Unit) ↦ u i) 1 := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [b, L_shear, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
          Module.Basis.singleton_repr, Pi.basisFun_apply, Pi.basisFun_repr,
          Matrix.one_apply, Pi.single_apply]
    rw [← LinearMap.det_toMatrix b L_shear, hmat, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one, Matrix.det_unique]
    simp
  have hvol_pyr : volume pyr₀ = ENNReal.ofReal ((m + 1 : ℝ)⁻¹) * volume K := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hmeas_pyr]
    have hsec : ∀ s : ℝ, volume (Prod.mk s ⁻¹' pyr₀) =
        (Set.Ico (0 : ℝ) 1).indicator (fun s ↦ ENNReal.ofReal ((1 - s) ^ m) * volume K) s := by
      intro s; by_cases hs : s ∈ Set.Ico (0 : ℝ) 1
      · rw [indicator_of_mem hs]
        have hs1 : 1 - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
        have hpre : Prod.mk s ⁻¹' pyr₀ = (1 - s) • K := by
          ext y
          simp only [Set.mem_preimage, pyr₀, Set.mem_ofPred_eq, hs, true_and, Set.mem_smul_set]
          exact ⟨fun hy ↦ ⟨(1 - s)⁻¹ • y, hy, by rw [smul_smul, mul_inv_cancel₀ hs1, one_smul]⟩,
            fun ⟨t, ht, hy⟩ ↦ by rwa [← hy, smul_smul, inv_mul_cancel₀ hs1, one_smul]⟩
        rw [hpre, Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr hs.2.le) K,
          Module.finrank_fin_fun]
      · rw [indicator_of_notMem hs, show Prod.mk s ⁻¹' pyr₀ = ∅ by
          ext y; simp only [Set.mem_preimage, pyr₀, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]; exact fun h _ ↦ hs h, measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Ico, MeasureTheory.lintegral_mul_const _
      (Measurable.ennreal_ofReal (by fun_prop)),
      Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal
        (by fun_prop : Continuous fun s : ℝ ↦ (1 - s) ^ m).integrableOn_Ioc (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact pow_nonneg (sub_nonneg.mpr hs.2) m),
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun t ↦ t ^ m) 1]
    simp [zero_pow (Nat.succ_ne_zero m), one_div]
  have hvol_img : ENNReal.ofReal (|c| / (m + 1 : ℝ)) * volume K ≤
      volume ((snocLinEquiv m).symm '' (L_shear '' pyr₀)) := by
    have hpre_eq : (snocLinEquiv m).symm '' (L_shear '' pyr₀) = eMeas ⁻¹' (L_shear '' pyr₀) := by
      ext x; simp only [Set.mem_image, Set.mem_preimage, he_eq]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simp [hy], fun hx ↦ ⟨snocLinEquiv m x, hx, by simp⟩⟩
    have hmeas_img : MeasurableSet (L_shear '' pyr₀) := by
      have hinj : Function.Injective L_shear := fun p q hpq ↦ by
        have hfst : p.1 = q.1 := mul_left_cancel₀ hc (congrArg Prod.fst hpq)
        have h2 : p.2 + p.1 • u = q.2 + q.1 • u := congrArg Prod.snd hpq
        exact Prod.ext hfst (add_right_cancel (hfst ▸ h2))
      let eShear := LinearEquiv.ofBijective L_shear
        ⟨hinj, fun q ↦ ⟨(c⁻¹ * q.1, q.2 - (c⁻¹ * q.1) • u), by
          ext <;> [dsimp [L_shear]; simp [L_shear]]
          rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]⟩⟩
      change MeasurableSet (eShear '' pyr₀); rw [LinearEquiv.image_eq_preimage_symm]
      exact hmeas_pyr.preimage eShear.symm.continuous_of_finiteDimensional.measurable
    rw [hpre_eq, he_mp.measure_preimage hmeas_img.nullMeasurableSet,
      Measure.addHaar_image_linearMap (volume.prod volume) L_shear pyr₀,
      ← Measure.volume_eq_prod, hdet_shear, hvol_pyr, ← mul_assoc,
      ← ENNReal.ofReal_mul (abs_nonneg _), div_eq_mul_inv]
  refine ⟨hvol_img, ?_⟩
  rintro _ ⟨_, ⟨p, ⟨⟨hs0, hs1⟩, ht⟩, rfl⟩, rfl⟩
  set t' : Fin m → ℝ := (1 - p.1)⁻¹ • p.2
  have hp2 : p.2 = (1 - p.1) • t' := by
    simp [t', smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hs1.ne')]
  rw [show L_shear p = (1 - p.1) • ((0 : ℝ), t') + p.1 • (c, u) by
    ext <;> simp [L_shear, hp2, mul_comm], map_add, map_smul, map_smul]
  exact (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (Or.inl ⟨((0 : ℝ), t'), ⟨rfl, ht⟩, rfl⟩))
    (subset_convexHull ℝ _ (Or.inr rfl)) (sub_nonneg.mpr hs1.le) hs0 (by ring)

private theorem intCastFin_mem_span_pi_basisFun (n : ℕ) (z : Fin n → ℤ) :
    intCastFin n z ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) := by
  rw [show intCastFin n z = ∑ k : Fin n, z k • Pi.basisFun ℝ (Fin n) k by
    ext j; simp [intCastFin, Pi.basisFun_apply, Pi.single_apply]]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ (z k) (Submodule.subset_span (Set.mem_range_self k))

private theorem covolume_pi_basisFun_eq_one (n : ℕ)
    [DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))))]
    [IsZLattice ℝ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))))] :
    covolume (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))) volume = 1 := by
  rw [covolume_eq_measure_fundamentalDomain _ volume
      (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin n)) volume),
    ZSpan.volume_real_fundamentalDomain,
    show Matrix.of (Pi.basisFun ℝ (Fin n)) = 1 by
      ext i j; simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm],
    Matrix.det_one, abs_one]

private theorem affineSpan_ne_top_of_ncard_le {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : s.Finite) (hle : s.ncard ≤ n) : affineSpan ℝ s ≠ ⊤ := by
  intro htop
  obtain ⟨t, hts, ht_span, ht_aff, -⟩ :=
    exists_affineIndependent_of_finiteDimensional ℝ (Fin n → ℝ) s
  let _ : Fintype t := (hs.subset hts).fintype
  have ht_top : affineSpan ℝ (Set.range ((↑) : t → Fin n → ℝ)) = ⊤ := by
    simpa [Subtype.range_coe] using ht_span.trans htop
  have hcard := (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one ht_aff).mp ht_top
  rw [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hcard
  have hnc : t.ncard ≤ s.ncard := Set.ncard_le_ncard hts hs
  omega

private theorem exists_affineIndependent_fin_of_affineSpan_eq_top
    {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : α → E) (S : Finset α) (hspan : affineSpan ℝ (f '' (S : Set α)) = ⊤) :
    ∃ p : Fin (Module.finrank ℝ E + 1) → α,
      (∀ i, p i ∈ S) ∧ AffineIndependent ℝ (f ∘ p) := by
  classical
  obtain ⟨t, hts, ht_span, ht_aff, -⟩ :=
    exists_affineIndependent_of_finiteDimensional ℝ E (f '' (S : Set α))
  let _ : Fintype t := ((S.finite_toSet.image f).subset hts).fintype
  have ht_top : affineSpan ℝ (Set.range ((↑) : t → E)) = ⊤ := by
    simpa [Subtype.range_coe] using ht_span.trans hspan
  let e : t ≃ Fin (Module.finrank ℝ E + 1) := Fintype.equivFinOfCardEq
    ((AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one ht_aff).mp ht_top)
  have hex : ∀ i : Fin (Module.finrank ℝ E + 1), ∃ a ∈ S, f a = (e.symm i : E) := fun i ↦ by
    simpa only [Set.mem_image, Finset.mem_coe] using hts (e.symm i).2
  choose p hpS hp_eq using hex
  refine ⟨p, hpS, ?_⟩
  rw [show f ∘ p = ((↑) : t → E) ∘ e.symm from funext hp_eq]
  exact AffineIndependent.comp_embedding e.symm.toEmbedding ht_aff

private theorem blichfeldt_hyperplane_step {m : ℕ}
    (ih_dim : ∀ S' : Finset (Fin m → ℤ),
      (∃ p' : Fin (m + 1) → (Fin m → ℤ),
        (∀ i, p' i ∈ S') ∧ AffineIndependent ℝ (fun i ↦ intCastFin m (p' i))) →
      (S'.card : ℝ) ≤
        (m.factorial : ℝ) *
          volume.real (convexHull ℝ (intCastFin m '' (S' : Set (Fin m → ℤ)))) + (m : ℝ))
    {S : Finset (Fin (m + 1) → ℤ)} {w : Fin (m + 1) → ℤ} (hwS : w ∈ S)
    {p : Fin (m + 2) → (Fin (m + 1) → ℤ)} (hp_mem : ∀ i, p i ∈ S)
    (hp_aff : AffineIndependent ℝ (fun i ↦ intCastFin (m + 1) (p i)))
    (hnot : affineSpan ℝ (intCastFin (m + 1) '' ((S.erase w : Finset _) : Set _)) ≠ ⊤) :
    (S.card : ℝ) ≤
      ((m + 1).factorial : ℝ) *
        volume.real (convexHull ℝ (intCastFin (m + 1) '' (S : Set (Fin (m + 1) → ℤ)))) +
          ((m + 1 : ℕ) : ℝ) := by
  classical
  have hi₀ : ∃ i₀ : Fin (m + 2), p i₀ = w := by
    by_contra! hne
    have hsub : Set.range (fun i ↦ intCastFin (m + 1) (p i)) ⊆
        intCastFin (m + 1) '' ((S.erase w : Finset _) : Set _) := by
      rintro _ ⟨i, rfl⟩; exact ⟨p i, Finset.mem_erase.mpr ⟨hne i, hp_mem i⟩, rfl⟩
    have htop := (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hp_aff).mpr
      (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    exact hnot (top_le_iff.mp (htop ▸ affineSpan_mono ℝ hsub))
  obtain ⟨i₀, hi₀_eq⟩ := hi₀
  have hp_inj : Function.Injective p :=
    Function.Injective.of_comp (f := intCastFin (m + 1)) hp_aff.injective
  let q : Fin (m + 1) → (Fin (m + 1) → ℤ) := fun j ↦ p (i₀.succAbove j)
  have hq_mem : ∀ j, q j ∈ S.erase w := fun j ↦
    Finset.mem_erase.mpr ⟨fun h ↦ Fin.succAbove_ne i₀ j (hp_inj (h.trans hi₀_eq.symm)), hp_mem _⟩
  let eFun : Fin (m + 1) → (Fin (m + 1) → ℝ) :=
    Fin.lastCases (intCastFin (m + 1) (w - q 0)) (fun j ↦ intCastFin (m + 1) (q j.succ - q 0))
  let idx : Fin (m + 1) → {i : Fin (m + 2) // i ≠ i₀.succAbove 0} :=
    Fin.lastCases ⟨i₀, (Fin.succAbove_ne i₀ 0).symm⟩
      (fun j ↦ ⟨i₀.succAbove j.succ, fun h ↦ Fin.succ_ne_zero j (i₀.succAbove_right_injective h)⟩)
  have hidx_inj : Function.Injective idx := fun k₁ k₂ hk ↦ by
    refine Fin.lastCases (motive := fun k₁ ↦ idx k₁ = idx k₂ → k₁ = k₂) ?_ (fun j₁ ↦ ?_) k₁ hk
    · refine Fin.lastCases (motive := fun k₂ ↦ idx (Fin.last m) = idx k₂ → Fin.last m = k₂)
        (fun _ ↦ rfl) (fun j₂ h ↦ ?_) k₂
      simp only [idx, Fin.lastCases_last, Fin.lastCases_castSucc, Subtype.mk.injEq] at h
      exact absurd h.symm (Fin.succAbove_ne i₀ j₂.succ)
    · refine Fin.lastCases (motive := fun k₂ ↦ idx j₁.castSucc = idx k₂ → j₁.castSucc = k₂)
        (fun h ↦ ?_) (fun j₂ h ↦ ?_) k₂
      · simp only [idx, Fin.lastCases_castSucc, Fin.lastCases_last, Subtype.mk.injEq] at h
        exact absurd h (Fin.succAbove_ne i₀ j₁.succ)
      · simp only [idx, Fin.lastCases_castSucc, Subtype.mk.injEq] at h
        have hj := Fin.succ_inj.mp (i₀.succAbove_right_injective h); subst hj; rfl
  have heFun_eq : eFun =
      (fun i : {i : Fin (m + 2) // i ≠ i₀.succAbove 0} ↦
        intCastFin (m + 1) (p i) -ᵥ intCastFin (m + 1) (p (i₀.succAbove 0))) ∘ idx := by
    funext k; refine Fin.lastCases (motive := fun k ↦ eFun k = _) ?_ (fun j ↦ ?_) k <;>
      ext s <;> simp [eFun, idx, q, intCastFin, hi₀_eq]
  have heFun_li : LinearIndependent ℝ eFun := by
    rw [heFun_eq]
    exact ((affineIndependent_iff_linearIndependent_vsub ℝ
      (fun i ↦ intCastFin (m + 1) (p i)) (i₀.succAbove 0)).mp hp_aff).comp idx hidx_inj
  let e : Module.Basis (Fin (m + 1)) ℝ (Fin (m + 1) → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank heFun_li
      (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  let L₀ : Submodule ℤ (Fin (m + 1) → ℝ) :=
    Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin (m + 1))))
  have he_mem : ∀ i, e i ∈ L₀ := fun i ↦ by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    refine Fin.lastCases (motive := fun i ↦ eFun i ∈ L₀) ?_ (fun j ↦ ?_) i <;>
      simp [eFun, L₀, intCastFin_mem_span_pi_basisFun]
  have : IsZLattice ℝ L₀ := ⟨eq_top_iff.mpr <| (Pi.basisFun ℝ (Fin (m + 1))).span_eq ▸
    Submodule.span_le.mpr fun _ h ↦ Submodule.subset_span (Submodule.subset_span h)⟩
  obtain ⟨b, hb_flag⟩ := exists_basis_span_image_eq_flag e he_mem
  have hspan_vsub : Submodule.span ℝ (e '' Set.Iio (Fin.last m)) =
      vectorSpan ℝ (intCastFin (m + 1) '' ((S.erase w : Finset _) : Set _)) := by
    have hle : Submodule.span ℝ (e '' Set.Iio (Fin.last m)) ≤
        vectorSpan ℝ (intCastFin (m + 1) '' ((S.erase w : Finset _) : Set _)) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨k, hk, rfl⟩
      let j : Fin m := ⟨k, hk⟩
      rw [show k = j.castSucc from Fin.ext rfl, coe_basisOfLinearIndependentOfCardEqFinrank]
      change eFun j.castSucc ∈ _; simp only [eFun, Fin.lastCases_castSucc]
      rw [show intCastFin (m + 1) (q j.succ - q 0) = intCastFin (m + 1) (q j.succ) -ᵥ
          intCastFin (m + 1) (q 0) from by ext r; simp [intCastFin]]
      exact vsub_mem_vectorSpan ℝ
        ⟨q j.succ, Finset.mem_coe.mpr (hq_mem j.succ), rfl⟩
        ⟨q 0, Finset.mem_coe.mpr (hq_mem 0), rfl⟩
    have himg : e '' Set.Iio (Fin.last m) = Set.range (fun j : Fin m ↦ e j.castSucc) :=
      Set.ext fun _ ↦ ⟨fun ⟨k, hk, hy⟩ ↦ ⟨⟨k, hk⟩, hy⟩, fun ⟨j, hj⟩ ↦ ⟨j.castSucc, j.isLt, hj⟩⟩
    have hli' : LinearIndependent ℝ (fun j : Fin m ↦ e j.castSucc) :=
      e.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective m)
    have hfin_lhs : Module.finrank ℝ (Submodule.span ℝ (e '' Set.Iio (Fin.last m))) = m := by
      rw [himg, finrank_span_eq_card hli', Fintype.card_fin]
    have hne_s : (intCastFin (m + 1) '' ((S.erase w : Finset _) : Set _)).Nonempty :=
      ⟨intCastFin (m + 1) (q 0), ⟨q 0, Finset.mem_coe.mpr (hq_mem 0), rfl⟩⟩
    have hne_top : vectorSpan ℝ (intCastFin (m + 1) '' ((S.erase w : Finset _) : Set _)) ≠ ⊤ :=
      (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hne_s).not.mp hnot
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
    rw [finrank_top, Module.finrank_fin_fun] at hlt
    exact Submodule.eq_of_le_of_finrank_le hle (by omega)
  let Φ : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) := (b.ofZLatticeBasis ℝ L₀).equivFun
  let coord : (Fin (m + 1) → ℤ) → (Fin (m + 1) → ℤ) := fun z ↦
    b.equivFun ⟨intCastFin (m + 1) (z - q 0), intCastFin_mem_span_pi_basisFun (m + 1) (z - q 0)⟩
  have hΦ_coord : ∀ z : Fin (m + 1) → ℤ,
      Φ (intCastFin (m + 1) z - intCastFin (m + 1) (q 0)) = intCastFin (m + 1) (coord z) := by
    intro z; ext i
    rw [show intCastFin (m + 1) z - intCastFin (m + 1) (q 0) = intCastFin (m + 1) (z - q 0) from
      by ext r; simp [intCastFin]]
    change (b.ofZLatticeBasis ℝ L₀).repr
      ((⟨intCastFin (m + 1) (z - q 0),
        intCastFin_mem_span_pi_basisFun (m + 1) (z - q 0)⟩ : L₀) : Fin (m + 1) → ℝ) i = _
    rw [Module.Basis.ofZLatticeBasis_repr_apply]; rfl
  have hcoord_inj : Function.Injective coord := fun z₁ z₂ h ↦ sub_left_inj.mp
    (intCastFin_injective (m + 1) (congrArg Subtype.val (b.equivFun.injective h)))
  have hzero_erase : ∀ z ∈ S.erase w, coord z (Fin.last m) = 0 := fun z hz ↦ by
    have hmem_vspan : intCastFin (m + 1) z - intCastFin (m + 1) (q 0) ∈
        Submodule.span ℝ (e '' Set.Iio (Fin.last m)) :=
      hspan_vsub ▸ vsub_mem_vectorSpan ℝ ⟨z, Finset.mem_coe.mpr hz, rfl⟩
        ⟨q 0, Finset.mem_coe.mpr (hq_mem 0), rfl⟩
    have hΦ0 := equivFun_ofZLatticeBasis_apply_eq_zero hb_flag (Fin.last m) hmem_vspan
    change Φ (intCastFin (m + 1) z - intCastFin (m + 1) (q 0)) (Fin.last m) = 0 at hΦ0
    rw [hΦ_coord z] at hΦ0; exact Int.cast_eq_zero.mp hΦ0
  have hw_nz : coord w (Fin.last m) ≠ 0 := fun h0 ↦ by
    have hΦ0 : (b.ofZLatticeBasis ℝ L₀).repr (e (Fin.last m)) (Fin.last m) = 0 := by
      rw [show e (Fin.last m) = intCastFin (m + 1) w - intCastFin (m + 1) (q 0) from by
        rw [coe_basisOfLinearIndependentOfCardEqFinrank]; ext r; simp [eFun, intCastFin]]
      change Φ (intCastFin (m + 1) w - intCastFin (m + 1) (q 0)) (Fin.last m) = 0
      rw [hΦ_coord w, intCastFin, h0, Int.cast_zero]
    have hmem_flag : e (Fin.last m) ∈ (b.ofZLatticeBasis ℝ L₀).flag (Fin.last m).castSucc := by
      rw [Module.Basis.mem_flag_iff_repr_eq_zero]
      intro k hk; rw [le_antisymm (Fin.le_last k) hk]; exact hΦ0
    have hflag_eq : (b.ofZLatticeBasis ℝ L₀).flag (Fin.last m).castSucc =
        e.flag (Fin.last m).castSucc := by
      simp only [Module.Basis.flag, Module.Basis.ofZLatticeBasis_apply]; exact hb_flag _
    rw [hflag_eq, e.mem_flag_iff_repr_eq_zero] at hmem_flag
    have h1 := hmem_flag (Fin.last m) le_rfl
    rw [Module.Basis.repr_self, Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  let S' : Finset (Fin m → ℤ) := (S.erase w).image (fun z ↦ Fin.init (coord z))
  have hS'_card : S'.card = (S.erase w).card := by
    refine Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ hinit ↦ hcoord_inj ?_
    have heq : Fin.snoc (Fin.init (coord z₁)) (coord z₁ (Fin.last m)) =
        Fin.snoc (Fin.init (coord z₂)) (coord z₂ (Fin.last m)) := by
      rw [hinit, hzero_erase z₁ hz₁, hzero_erase z₂ hz₂]
    rwa [Fin.snoc_init_self, Fin.snoc_init_self] at heq
  let ψ : (Fin (m + 1) → ℝ) ≃ᵃ[ℝ] (Fin (m + 1) → ℝ) :=
    (AffineEquiv.vaddConst ℝ (-intCastFin (m + 1) (q 0))).trans Φ.toAffineEquiv
  have hψ_apply : ∀ x, ψ x = Φ (x - intCastFin (m + 1) (q 0)) := fun x ↦ by
    simp [ψ, vadd_eq_add, sub_eq_add_neg]
  let q' : Fin (m + 1) → (Fin m → ℤ) := fun j ↦ Fin.init (coord (q j))
  let g0 : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun y ↦ Fin.snoc y 0
      map_add' := fun x y ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun r x ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }
  have hg0_inj : Function.Injective g0 := fun x y h ↦ by
    ext j; have := congrFun h j.castSucc; simpa [g0] using this
  have hq'_aff : AffineIndependent ℝ (fun j ↦ intCastFin m (q' j)) := by
    rw [← AffineMap.affineIndependent_iff g0.toAffineMap hg0_inj]
    have hcomp : g0.toAffineMap ∘ (fun j ↦ intCastFin m (q' j)) =
        ψ ∘ (fun j ↦ intCastFin (m + 1) (q j)) := by
      funext j
      have hsnoc : Fin.snoc (intCastFin m (q' j)) 0 = intCastFin (m + 1) (coord (q j)) := by
        ext k; refine Fin.lastCases ?_ (fun r ↦ ?_) k
        · simp [intCastFin, hzero_erase (q j) (hq_mem j)]
        · simp [q', intCastFin, Fin.init]
      change Fin.snoc (intCastFin m (q' j)) 0 = ψ (intCastFin (m + 1) (q j))
      rw [hsnoc, hψ_apply, hΦ_coord (q j)]
    rw [hcomp]
    exact ψ.affineIndependent_iff.mpr (AffineIndependent.comp_embedding i₀.succAboveEmb hp_aff)
  have hIH := ih_dim S' ⟨q', fun j ↦ Finset.mem_image_of_mem _ (hq_mem j), hq'_aff⟩
  let K' : Set (Fin m → ℝ) := convexHull ℝ (intCastFin m '' (S' : Set (Fin m → ℤ)))
  have hK'_comp : IsCompact K' :=
    (S'.finite_toSet.image (intCastFin m)).isCompact_convexHull (𝕜 := ℝ)
  let c : ℝ := (coord w (Fin.last m) : ℝ)
  have hc : c ≠ 0 := Int.cast_ne_zero.mpr hw_nz
  let u : Fin m → ℝ := Fin.init (intCastFin (m + 1) (coord w))
  obtain ⟨hpyr_vol, hpyr_sub⟩ := pyramid_volumeReal_le hK'_comp.measurableSet u hc
  have hpyr_in_C : ((snocLinEquiv m).symm '' (({0} : Set ℝ) ×ˢ K')) ∪
      {(snocLinEquiv m).symm (c, u)} ⊆
        ψ '' convexHull ℝ (intCastFin (m + 1) '' (S : Set (Fin (m + 1) → ℤ))) := by
    rw [Set.union_subset_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p0, ⟨hp0_fst, hp0_snd⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hp0_fst
      rw [show (snocLinEquiv m).symm p0 = g0 p0.2 from by
        ext i; simp [snocLinEquiv, g0, hp0_fst]]
      have hg0_sub : g0 '' (intCastFin m '' (S' : Set (Fin m → ℤ))) ⊆
          ψ '' (intCastFin (m + 1) '' (S : Set (Fin (m + 1) → ℤ))) := by
        rintro _ ⟨_, ⟨y, hyS', rfl⟩, rfl⟩
        rcases Finset.mem_image.mp hyS' with ⟨z, hz_er, hz_eq⟩
        refine ⟨intCastFin (m + 1) z,
          ⟨z, Finset.mem_coe.mpr (Finset.mem_of_mem_erase hz_er), rfl⟩, ?_⟩
        rw [hψ_apply, hΦ_coord z]
        ext k; refine Fin.lastCases ?_ (fun r ↦ ?_) k
        · simp [g0, intCastFin, hzero_erase z hz_er]
        · simp [g0, ← hz_eq, intCastFin, Fin.init]
      have hmem1 : g0 p0.2 ∈ g0 '' K' := Set.mem_image_of_mem g0 hp0_snd
      rw [g0.image_convexHull _] at hmem1
      exact convexHull_min (hg0_sub.trans (Set.image_mono (subset_convexHull ℝ _)))
        ((convex_convexHull ℝ _).affine_image ψ.toAffineMap) hmem1
    · rw [Set.singleton_subset_iff]
      refine ⟨intCastFin (m + 1) w, subset_convexHull ℝ _ ⟨w, Finset.mem_coe.mpr hwS, rfl⟩, ?_⟩
      rw [hψ_apply, hΦ_coord w]
      ext k; refine Fin.lastCases ?_ (fun r ↦ ?_) k <;>
        simp [snocLinEquiv, c, u, intCastFin, Fin.init]
  have hsub_C := hpyr_sub.trans
    (convexHull_min hpyr_in_C ((convex_convexHull ℝ _).affine_image ψ.toAffineMap))
  have hvol_ψ :
      volume (ψ '' convexHull ℝ (intCastFin (m + 1) '' (S : Set (Fin (m + 1) → ℤ)))) =
        volume (convexHull ℝ (intCastFin (m + 1) '' (S : Set (Fin (m + 1) → ℤ)))) := by
    rw [show (ψ '' convexHull ℝ (intCastFin (m + 1) '' (S : Set (Fin (m + 1) → ℤ)))) =
        (ψ.toAffineMap '' convexHull ℝ (intCastFin (m + 1) '' (S : Set (Fin (m + 1) → ℤ))))
        from rfl, Measure.addHaar_image_affineMap volume ψ.toAffineMap]
    have hcov := covolume_eq_det_inv L₀ b
    rw [covolume_pi_basisFun_eq_one (m + 1)] at hcov
    have hdet : |LinearMap.det (ψ.toAffineMap.linear : (Fin (m + 1) → ℝ) →ₗ[ℝ] _)| = 1 := by
      change |LinearMap.det Φ.toLinearMap| = 1
      simpa [Φ] using inv_eq_one.mp hcov.symm
    rw [hdet, ENNReal.ofReal_one, one_mul]
  have hC_fin : volume (convexHull ℝ (intCastFin (m + 1) '' (S : Set (Fin (m + 1) → ℤ)))) ≠ ⊤ :=
    (S.finite_toSet.image (intCastFin (m + 1))).isCompact_convexHull (𝕜 := ℝ) |>.measure_lt_top.ne
  have hvol_real : (|c| / (m + 1 : ℝ)) * volume.real K' ≤
      volume.real (convexHull ℝ (intCastFin (m + 1) '' (S : Set (Fin (m + 1) → ℤ)))) := by
    have hto :=
      ENNReal.toReal_mono hC_fin (hpyr_vol.trans ((measure_mono hsub_C).trans_eq hvol_ψ))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
  have hc_ge : (1 : ℝ) ≤ |c| := by dsimp [c]; exact_mod_cast Int.one_le_abs hw_nz
  have hK'_vol_ge : (1 / (m + 1 : ℝ)) * volume.real K' ≤
      volume.real (convexHull ℝ (intCastFin (m + 1) '' (S : Set (Fin (m + 1) → ℤ)))) :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc_ge (by positivity))
      MeasureTheory.measureReal_nonneg).trans hvol_real
  have hcard_eq : (S.card : ℝ) = (S'.card : ℝ) + 1 := by
    rw [hS'_card, Finset.card_erase_of_mem hwS,
      Nat.cast_sub (Finset.card_pos.mpr ⟨w, hwS⟩), Nat.cast_one]; ring
  have hfac : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc (S.card : ℝ) = (S'.card : ℝ) + 1 := hcard_eq
    _ ≤ ((m.factorial : ℝ) * volume.real K' + (m : ℝ)) + 1 := by linarith
    _ = ((m + 1).factorial : ℝ) * ((1 / (m + 1 : ℝ)) * volume.real K') +
          ((m + 1 : ℕ) : ℝ) := by
        rw [hfac, Nat.cast_add, Nat.cast_one]
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hm1]; ring
    _ ≤ ((m + 1).factorial : ℝ) *
          volume.real (convexHull ℝ (intCastFin (m + 1) '' (S : Set (Fin (m + 1) → ℤ)))) +
          ((m + 1 : ℕ) : ℝ) := by gcongr

private theorem blichfeldt_full_dim_step {n : ℕ} (hn : 0 < n)
    {S : Finset (Fin n → ℤ)} {w : Fin n → ℤ} (hwS : w ∈ S)
    (hw_not : intCastFin n w ∉ convexHull ℝ (intCastFin n '' ((S.erase w : Finset _) : Set _)))
    (hspan : affineSpan ℝ (intCastFin n '' ((S.erase w : Finset _) : Set _)) = ⊤) :
    (1 : ℝ) / (n.factorial : ℝ) +
      volume.real (convexHull ℝ (intCastFin n '' ((S.erase w : Finset _) : Set _))) ≤
        volume.real (convexHull ℝ (intCastFin n '' (S : Set (Fin n → ℤ)))) := by
  classical
  let C' : Set (Fin n → ℝ) := convexHull ℝ (intCastFin n '' ((S.erase w : Finset _) : Set _))
  let C : Set (Fin n → ℝ) := convexHull ℝ (intCastFin n '' (S : Set (Fin n → ℤ)))
  have hC'_comp : IsCompact C' :=
    ((S.erase w).finite_toSet.image (intCastFin n)).isCompact_convexHull (𝕜 := ℝ)
  have hC_comp : IsCompact C :=
    (S.finite_toSet.image (intCastFin n)).isCompact_convexHull (𝕜 := ℝ)
  have hInt_ne : (interior C').Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan
  let bad : Finset (Finset (Fin n → ℤ)) := (S.erase w).powerset.filter fun T ↦ T.card ≤ n - 1
  have hbad_null : volume (⋃ T ∈ (bad : Set (Finset (Fin n → ℤ))),
      (affineSpan ℝ (insert (intCastFin n w) (intCastFin n '' (T : Set (Fin n → ℤ)))) :
        Set (Fin n → ℝ))) = 0 := by
    rw [measure_biUnion_null_iff bad.finite_toSet.countable]
    intro T hT
    have hT_le : T.card ≤ n - 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hT)).2
    have hnc : (insert (intCastFin n w) (intCastFin n '' (T : Set (Fin n → ℤ)))).ncard ≤ n := by
      have h1 := Set.ncard_insert_le (intCastFin n w) (intCastFin n '' (T : Set (Fin n → ℤ)))
      have h2 :=
        Set.ncard_image_le (s := (T : Set (Fin n → ℤ))) (f := intCastFin n) T.finite_toSet
      rw [Set.ncard_coe_finset] at h2; omega
    exact Measure.addHaar_affineSubspace volume _
      (affineSpan_ne_top_of_ncard_le ((T.finite_toSet.image (intCastFin n)).insert _) hnc)
  have hu₀_ex : ∃ u₀ ∈ interior C',
      ∀ T ∈ bad, u₀ ∉ affineSpan ℝ
        (insert (intCastFin n w) (intCastFin n '' (T : Set (Fin n → ℤ)))) := by
    have hpos : 0 < volume (interior C') := isOpen_interior.measure_pos volume hInt_ne
    by_contra! hall
    refine hpos.ne' (measure_mono_null (fun u hu ↦ ?_) hbad_null)
    obtain ⟨T, hT, huT⟩ := hall u hu
    exact Set.mem_iUnion₂.mpr ⟨T, Finset.mem_coe.mpr hT, huT⟩
  obtain ⟨u₀, hu₀_int, hu₀_not⟩ := hu₀_ex
  let γ : ℝ → (Fin n → ℝ) := AffineMap.lineMap u₀ (intCastFin n w)
  let I : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ γ t ∈ C'}
  have hI_closed : IsClosed I := by
    rw [show I = Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' C' from by ext t; simp [I]]
    exact isClosed_Icc.inter (hC'_comp.isClosed.preimage AffineMap.lineMap_continuous)
  have hI_0 : (0 : ℝ) ∈ I := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using interior_subset hu₀_int⟩
  have hI_bdd : BddAbove I := ⟨1, fun t ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup I
  have ht₀_mem : t₀ ∈ I := hI_closed.csSup_mem ⟨0, hI_0⟩ hI_bdd
  have ht₀_lt_one : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun h1 ↦ hw_not <| by
    have hmem := ht₀_mem.2
    rwa [show γ t₀ = intCastFin n w by simp [γ, h1]] at hmem
  have ht₀_pos : 0 < t₀ := by
    have hnhds : γ ⁻¹' C' ∈ 𝓝 (0 : ℝ) :=
      AffineMap.lineMap_continuous.continuousAt.preimage_mem_nhds
        (by simpa [γ, AffineMap.lineMap_apply_zero] using mem_interior_iff_mem_nhds.mp hu₀_int)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
    let t₁ : ℝ := min δ (1 / 2)
    have ht₁_pos : 0 < t₁ := lt_min hδ (by norm_num)
    exact ht₁_pos.trans_le (le_csSup hI_bdd ⟨⟨ht₁_pos.le, (min_le_right _ _).trans (by norm_num)⟩,
      hδ_sub (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht₁_pos]
                 exact min_le_left _ _)⟩)
  let z₀ : Fin n → ℝ := γ t₀
  have hz₀_mem : z₀ ∈ C' := ht₀_mem.2
  have hz₀_not_int : z₀ ∉ interior C' := fun hz₀_int ↦ by
    have hnhds : γ ⁻¹' C' ∈ 𝓝 t₀ :=
      AffineMap.lineMap_continuous.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp hz₀_int)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
    let t₂ : ℝ := min (t₀ + δ / 2) 1
    have ht₂_gt : t₀ < t₂ := lt_min (by linarith) ht₀_lt_one
    exact ht₂_gt.not_ge (le_csSup hI_bdd ⟨⟨ht₀_pos.le.trans ht₂_gt.le, min_le_right _ _⟩,
      hδ_sub (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₂_gt.le)]
        linarith [min_le_left (t₀ + δ / 2) 1])⟩)
  obtain ⟨f, hf_ne, hf_le⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ _) hz₀_not_int hInt_ne
  have hfu₀_lt : f u₀ < f z₀ := lt_of_le_of_ne (hf_le u₀ (interior_subset hu₀_int)) fun heq ↦ by
    obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, f v ≠ 0 := by
      by_contra! hall; exact hf_ne (ContinuousLinearMap.ext hall)
    let v' : Fin n → ℝ := if 0 < f v then v else -v
    have hv'_pos : 0 < f v' := by
      dsimp [v']; split_ifs with h
      · exact h
      · rw [map_neg]; rcases lt_trichotomy (f v) 0 with hlt | h0 | hgt
        · linarith
        · exact absurd h0 hv
        · exact absurd hgt h
    have hnhds : (fun ε : ℝ ↦ u₀ + ε • v') ⁻¹' C' ∈ 𝓝 (0 : ℝ) :=
      (by fun_prop : Continuous fun ε : ℝ ↦ u₀ + ε • v').continuousAt.preimage_mem_nhds
        (by rw [show u₀ + (0 : ℝ) • v' = u₀ by simp]; exact mem_interior_iff_mem_nhds.mp hu₀_int)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
    have hle := hf_le _ (hδ_sub (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith))
    rw [map_add, map_smul, smul_eq_mul, heq] at hle
    linarith [mul_pos (half_pos hδ) hv'_pos]
  have hfz₀_lt_w : f z₀ < f (intCastFin n w) := by
    have hfline : f z₀ = (1 - t₀) * f u₀ + t₀ * f (intCastFin n w) := by
      rw [show z₀ = (1 - t₀) • u₀ + t₀ • intCastFin n w from
        AffineMap.lineMap_apply_module u₀ (intCastFin n w) t₀,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hpos_prod : 0 < t₀ * (f (intCastFin n w) - f z₀) := by
      rw [show t₀ * (f (intCastFin n w) - f z₀) = (1 - t₀) * (f z₀ - f u₀) from by linarith]
      exact mul_pos (sub_pos.mpr ht₀_lt_one) (sub_pos.mpr hfu₀_lt)
    by_contra! hle
    linarith [mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le (sub_nonpos.mpr hle)]
  let S_H : Finset (Fin n → ℤ) := (S.erase w).filter fun y ↦ f (intCastFin n y) = f z₀
  have hz₀_H : z₀ ∈ convexHull ℝ (intCastFin n '' (S_H : Set (Fin n → ℤ))) := by
    obtain ⟨ι, hFin, α, z, hα0, hα1, hz_mem, hz_sum⟩ :=
      mem_convexHull_iff_exists_fintype.mp hz₀_mem
    have hα_pos : ∀ i, α i ≠ 0 → z i ∈ intCastFin n '' (S_H : Set (Fin n → ℤ)) := by
      have hsum0 : ∑ i : ι, α i * (f z₀ - f (z i)) = 0 := by
        calc ∑ i : ι, α i * (f z₀ - f (z i))
            = (∑ i : ι, α i) * f z₀ - f (∑ i : ι, α i • z i) := by
                simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, map_sum, map_smul,
                  smul_eq_mul]
          _ = 0 := by rw [hα1, one_mul, hz_sum, sub_self]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hα0 i)
        (sub_nonneg.mpr (hf_le (z i) (subset_convexHull ℝ _ (hz_mem i))))).mp hsum0
      intro i hi
      have hfeq : f (z i) = f z₀ := by
        rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with h | h
        · exact absurd h hi
        · linarith
      rcases hz_mem i with ⟨y, hy, hyz⟩
      rw [← hyz] at hfeq ⊢
      exact ⟨y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hy, hfeq⟩), rfl⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, α i₀ ≠ 0 := by
      by_contra! hall; linarith [show (∑ i : ι, α i) = 0 from Finset.sum_eq_zero fun i _ ↦ hall i]
    let z' : ι → (Fin n → ℝ) := fun i ↦ if α i = 0 then z i₀ else z i
    refine mem_convexHull_iff_exists_fintype.mpr ⟨ι, hFin, α, z', hα0, hα1, fun i ↦ ?_, ?_⟩
    · dsimp [z']; split_ifs with h0 <;> [exact hα_pos i₀ hi₀; exact hα_pos i h0]
    · rw [← hz_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp [z']; split_ifs with h0 <;> [simp [h0]; rfl]
  have hcar := convexHull_eq_union.subset hz₀_H
  simp only [Set.mem_iUnion, exists_prop] at hcar
  obtain ⟨F, hF_sub, hF_aff, hz₀_F⟩ := hcar
  let T : Finset (Fin n → ℤ) := S_H.filter fun y ↦ intCastFin n y ∈ F
  have hT_img : intCastFin n '' (T : Set (Fin n → ℤ)) = (F : Set (Fin n → ℝ)) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    · intro hx; obtain ⟨y, hyH, hyx⟩ := hF_sub hx
      exact ⟨y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hyH, hyx ▸ hx⟩), hyx⟩
  have hT_card : T.card = F.card := by
    rw [← Finset.card_image_of_injOn (fun _ _ _ _ h ↦ intCastFin_injective n h) (s := T)]
    congr 1; exact Finset.coe_injective (by simpa [Finset.coe_image] using hT_img)
  let H : AffineSubspace ℝ (Fin n → ℝ) :=
    { carrier := {x : Fin n → ℝ | f x = f z₀}
      smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
          smul_eq_mul] at hp₁ hp₂ hp₃ ⊢
        rw [hp₁, hp₂, hp₃]; ring }
  have hspan_F_le_H : affineSpan ℝ (F : Set (Fin n → ℝ)) ≤ H := affineSpan_le.mpr fun x hx ↦ by
    obtain ⟨y, hyH, rfl⟩ := hF_sub hx; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hyH)).2
  have hw_not_H : intCastFin n w ∉ (H : Set (Fin n → ℝ)) := fun hwH ↦ by
    change f (intCastFin n w) = f z₀ at hwH; linarith
  have hF_le_n : F.card ≤ n := by
    have hle := AffineIndependent.card_le_finrank_succ hF_aff
    rw [Fintype.card_coe] at hle
    have hsub_fin : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : F → Fin n → ℝ))) ≤ n :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
    have hne : F.card ≠ n + 1 := fun heq ↦ by
      have htop := (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hF_aff).mpr
        (by rw [Fintype.card_coe, Module.finrank_fin_fun, heq])
      rw [Subtype.range_coe] at htop; exact hw_not_H (hspan_F_le_H (by rw [htop]; trivial))
    omega
  have hT_ge_n : n ≤ T.card := by
    by_contra! hlt
    have hu₀_out := hu₀_not T (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)),
        by omega⟩)
    have hz₀_span : z₀ ∈ affineSpan ℝ (insert (intCastFin n w) (intCastFin n '' (T : Set _))) :=
      affineSpan_mono ℝ (Set.subset_insert _ _)
        (hT_img ▸ convexHull_subset_affineSpan (𝕜 := ℝ) (F : Set (Fin n → ℝ)) hz₀_F)
    have hu₀_line : u₀ = AffineMap.lineMap z₀ (intCastFin n w) (-t₀ / (1 - t₀)) := by
      have ht1 : 1 - t₀ ≠ 0 := sub_ne_zero.mpr ht₀_lt_one.ne'
      rw [AffineMap.lineMap_apply_module,
        show z₀ = AffineMap.lineMap u₀ (intCastFin n w) t₀ from rfl,
        AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul,
        show (1 - -t₀ / (1 - t₀)) * (1 - t₀) = 1 by field_simp [ht1]; ring,
        show (1 - -t₀ / (1 - t₀)) * t₀ + -t₀ / (1 - t₀) = 0 by field_simp [ht1]; ring,
        one_smul, zero_smul, add_zero]
    rw [hu₀_line] at hu₀_out
    exact hu₀_out (AffineMap.lineMap_mem _ hz₀_span (subset_affineSpan ℝ _ (Set.mem_insert _ _)))
  have hT_eq : T.card = n := le_antisymm (hT_card.symm ▸ hF_le_n) hT_ge_n
  have hw_not_T : w ∉ T := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1 rfl
  let eT : ↥(insert w T) ≃ Fin (n + 1) :=
    (insert w T).equivFinOfCardEq (by rw [Finset.card_insert_of_notMem hw_not_T, hT_eq])
  let p_Δ : Fin (n + 1) → (Fin n → ℤ) := fun i ↦ (eT.symm i : Fin n → ℤ)
  have hp_Δ_aff : AffineIndependent ℝ (fun i ↦ intCastFin n (p_Δ i)) := by
    have hins_aff : AffineIndepOn ℝ id (insert (intCastFin n w) (F : Set (Fin n → ℝ))) :=
      AffineIndepOn.id_insert hF_aff fun h ↦ hw_not_H (hspan_F_le_H h)
    let φ : Fin (n + 1) → ↥(insert (intCastFin n w) (F : Set (Fin n → ℝ))) := fun i ↦
      ⟨intCastFin n (p_Δ i), by
        rw [← hT_img]
        rcases Finset.mem_insert.mp (eT.symm i).2 with heq | hmemT
        · rw [show p_Δ i = w from heq]; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨p_Δ i, Finset.mem_coe.mpr hmemT, rfl⟩⟩
    exact AffineIndependent.comp_embedding ⟨φ, fun i j hij ↦
        eT.symm.injective (Subtype.ext (intCastFin_injective n (congrArg Subtype.val hij)))⟩
      (show AffineIndependent ℝ ((↑) : _ → Fin n → ℝ) from hins_aff)
  let Δ : Set (Fin n → ℝ) := convexHull ℝ (Set.range (fun i ↦ intCastFin n (p_Δ i)))
  have hΔ_comp : IsCompact Δ := (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)
  have hΔ_sub_C : Δ ⊆ C := convexHull_min (by
    rintro _ ⟨i, rfl⟩; refine subset_convexHull ℝ _ ⟨p_Δ i, Finset.mem_coe.mpr ?_, rfl⟩
    rcases Finset.mem_insert.mp (eT.symm i).2 with heq | hmemT
    · rw [show p_Δ i = w from heq]; exact hwS
    · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hmemT).1).1)
    (convex_convexHull ℝ _)
  have hdisj : Disjoint C' (interior Δ) := Set.disjoint_iff.mpr fun y ⟨hyC', hy_int⟩ ↦ by
    obtain ⟨α, hα_pos, hα_sum, hα_comb⟩ := (hp_Δ_aff.mem_intrinsicInterior_convexHull_iff).mp
      (interior_subset_intrinsicInterior hy_int)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hα_sum] at hα_comb
    let iw : Fin (n + 1) := eT ⟨w, Finset.mem_insert_self w T⟩
    have hpiw : p_Δ iw = w := by simp [p_Δ, iw]
    have hother : ∀ i : Fin (n + 1), i ≠ iw → f (intCastFin n (p_Δ i)) = f z₀ := fun i hiw ↦ by
      have hne_w : p_Δ i ≠ w :=
        fun heq ↦ hiw (eT.symm.injective (Subtype.ext (heq.trans hpiw.symm)))
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp
        ((Finset.mem_insert.mp (eT.symm i).2).resolve_left hne_w)).1).2
    have hsum_eq : f y = (∑ i : Fin (n + 1), α i) * f z₀ +
        α iw * (f (intCastFin n w) - f z₀) := by
      rw [← hα_comb, map_sum]; simp_rw [map_smul, smul_eq_mul]
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ α i * f (intCastFin n (p_Δ i)))
        (Finset.mem_univ iw), hpiw,
        Finset.sum_congr rfl fun i hi ↦ by rw [hother i (Finset.ne_of_mem_erase hi)],
        ← Finset.sum_mul, ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ iw)]
      ring
    have hfy_gt : f z₀ < f y := by
      rw [hsum_eq, hα_sum, one_mul]; linarith [mul_pos (hα_pos iw) (sub_pos.mpr hfz₀_lt_w)]
    linarith [hf_le y hyC']
  have hvol_int_eq : volume (interior Δ) = volume Δ := by
    have hfront : volume (frontier Δ) = 0 :=
      (convex_convexHull ℝ _).addHaar_frontier (μ := volume)
    refine le_antisymm (measure_mono interior_subset) ?_
    calc volume Δ = volume (interior Δ ∪ frontier Δ) := by
          rw [hΔ_comp.isClosed.frontier_eq, Set.union_sdiff_cancel interior_subset]
      _ ≤ volume (interior Δ) + volume (frontier Δ) := measure_union_le _ _
      _ = volume (interior Δ) := by rw [hfront, add_zero]
  have hvol_union : volume C' + volume Δ ≤ volume C := by
    calc volume C' + volume Δ = volume C' + volume (interior Δ) := by rw [hvol_int_eq]
      _ = volume (C' ∪ interior Δ) := (measure_union hdisj isOpen_interior.measurableSet).symm
      _ ≤ volume C := measure_mono (Set.union_subset (convexHull_mono (Set.image_mono
          (Finset.coe_subset.mpr (Finset.erase_subset _ _)))) (interior_subset.trans hΔ_sub_C))
  have hreal_add : volume.real C' + volume.real Δ ≤ volume.real C := by
    rw [Measure.real, Measure.real, Measure.real,
      ← ENNReal.toReal_add hC'_comp.measure_lt_top.ne hΔ_comp.measure_lt_top.ne]
    exact ENNReal.toReal_mono hC_comp.measure_lt_top.ne hvol_union
  linarith [volumeReal_convexHull_simplex_ge_inv_factorial hp_Δ_aff]

/-- **Blichfeldt's affine-rank bound on `ℤⁿ`**: for any finite subset `S ⊆ ℤⁿ` containing
`n + 1` affinely independent points, `|S| ≤ n! * vol(conv(S)) + n`. -/
theorem card_le_factorial_mul_volumeReal_convexHull_add {n : ℕ}
    {S : Finset (Fin n → ℤ)}
    (haff : ∃ p : Fin (n + 1) → (Fin n → ℤ),
      (∀ i, p i ∈ S) ∧ AffineIndependent ℝ (fun i z ↦ (p i z : ℝ))) :
    (S.card : ℝ) ≤
      (n.factorial : ℝ) *
        volume.real (convexHull ℝ ((fun z j ↦ (z j : ℝ)) '' (S : Set (Fin n → ℤ)))) +
          (n : ℝ) := by
  change (∃ p : Fin (n + 1) → (Fin n → ℤ),
    (∀ i, p i ∈ S) ∧ AffineIndependent ℝ (fun i ↦ intCastFin n (p i))) at haff
  change (S.card : ℝ) ≤
    (n.factorial : ℝ) * volume.real (convexHull ℝ (intCastFin n '' (S : Set _))) + (n : ℝ)
  induction n with
  | zero =>
    obtain ⟨p, hp_mem, hp_aff⟩ := haff
    have hS_one : S.card = 1 := Finset.card_eq_one.mpr
      ⟨p 0, Finset.eq_singleton_iff_unique_mem.mpr ⟨hp_mem 0, fun x _ ↦ Subsingleton.elim _ _⟩⟩
    have hvol := volumeReal_convexHull_simplex_ge_inv_factorial hp_aff
    have hmono : volume.real (convexHull ℝ (Set.range (fun i ↦ intCastFin 0 (p i)))) ≤
        volume.real (convexHull ℝ (intCastFin 0 '' (S : Set (Fin 0 → ℤ)))) := by
      refine measureReal_mono (convexHull_mono ?_)
        ((S.finite_toSet.image (intCastFin 0)).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
      rintro _ ⟨i, rfl⟩; exact ⟨p i, Finset.mem_coe.mpr (hp_mem i), rfl⟩
    simp only [Nat.factorial_zero, Nat.cast_one, div_one] at hvol
    simpa [hS_one] using hvol.trans hmono
  | succ m ih_dim =>
    suffices h : ∀ k : ℕ, ∀ S : Finset (Fin (m + 1) → ℤ), S.card = k →
        (∃ p : Fin (m + 2) → (Fin (m + 1) → ℤ),
          (∀ i, p i ∈ S) ∧ AffineIndependent ℝ (fun i ↦ intCastFin (m + 1) (p i))) →
        (S.card : ℝ) ≤ ((m + 1).factorial : ℝ) *
          volume.real (convexHull ℝ (intCastFin (m + 1) '' (S : Set (Fin (m + 1) → ℤ)))) +
            ((m + 1 : ℕ) : ℝ) from h S.card S rfl haff
    intro k
    refine Nat.strongRecOn k fun k ih_card S hk haffS ↦ ?_
    obtain ⟨p, hp_mem, hp_aff⟩ := haffS
    by_cases hle : S.card ≤ m + 2
    · have hvol := volumeReal_convexHull_simplex_ge_inv_factorial hp_aff
      have hmono : volume.real (convexHull ℝ (Set.range (fun i ↦ intCastFin (m + 1) (p i)))) ≤
          volume.real (convexHull ℝ (intCastFin (m + 1) '' (S : Set (Fin (m + 1) → ℤ)))) := by
        refine measureReal_mono (convexHull_mono ?_)
          ((S.finite_toSet.image (intCastFin (m + 1))).isCompact_convexHull
            (𝕜 := ℝ)).measure_lt_top.ne
        rintro _ ⟨i, rfl⟩; exact ⟨p i, Finset.mem_coe.mpr (hp_mem i), rfl⟩
      have hmul : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) *
          volume.real (convexHull ℝ (intCastFin (m + 1) '' (S : Set (Fin (m + 1) → ℤ)))) := by
        have h1 := hvol.trans hmono
        rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (m + 1).factorial), mul_comm] at h1
      have hcard_le : (S.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
        have : (S.card : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast hle
        rw [Nat.cast_add, Nat.cast_one]; linarith
      linarith
    · obtain ⟨w, hwS, hw_not⟩ :=
        exists_peel_mem_notMem_convexHull_erase (Nat.succ_pos m) ⟨p 0, hp_mem 0⟩
      by_cases hspan :
          affineSpan ℝ (intCastFin (m + 1) '' ((S.erase w : Finset _) : Set _)) = ⊤
      · have hstep := blichfeldt_full_dim_step (Nat.succ_pos m) hwS hw_not hspan
        obtain ⟨p', hp'_mem, hp'_aff⟩ :=
          exists_affineIndependent_fin_of_affineSpan_eq_top (intCastFin (m + 1)) (S.erase w) hspan
        have hfin : Module.finrank ℝ (Fin (m + 1) → ℝ) + 1 = m + 2 := by
          rw [Module.finrank_fin_fun]
        let eFin : Fin (m + 2) ≃ Fin (Module.finrank ℝ (Fin (m + 1) → ℝ) + 1) :=
          Fin.castOrderIso hfin.symm |>.toEquiv
        have her_lt : (S.erase w).card < k := by
          rw [← hk, Finset.card_erase_of_mem hwS]
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨w, hwS⟩; omega
        have hIH := ih_card (S.erase w).card her_lt (S.erase w) rfl
          ⟨p' ∘ eFin, fun i ↦ hp'_mem (eFin i), by
            rw [show (fun i ↦ intCastFin (m + 1) ((p' ∘ eFin) i)) =
                (intCastFin (m + 1) ∘ p') ∘ eFin from rfl]
            exact hp'_aff.comp_embedding eFin.toEmbedding⟩
        have hcard_eq : (S.card : ℝ) = ((S.erase w).card : ℝ) + 1 := by
          rw [Finset.card_erase_of_mem hwS, Nat.cast_sub (Finset.card_pos.mpr ⟨w, hwS⟩),
            Nat.cast_one]; ring
        have hmul_step : ((m + 1).factorial : ℝ) *
            volume.real (convexHull ℝ (intCastFin (m + 1) '' ((S.erase w : Finset _) : Set _))) +
              1 ≤ ((m + 1).factorial : ℝ) *
                volume.real (convexHull ℝ (intCastFin (m + 1) '' (S : Set _))) := by
          have := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ (m + 1).factorial)
          rw [mul_add, mul_one_div_cancel (by positivity)] at this; linarith
        linarith
      · exact blichfeldt_hyperplane_step (fun S' ↦ ih_dim (S := S')) hwS hp_mem hp_aff hspan

/-- **Blichfeldt's affine-rank lattice-point bound**: if `S ⊆ L ∩ V` is a finite subset of a full
discrete lattice `L` inside a convex set `V` of finite Haar measure `μ V ≠ ⊤`, and `S` contains
`dim E + 1` affinely independent points, then `|S| ≤ (dim E)! * μ.real V / covolume L μ + dim E`.
-/
theorem card_inter_le_factorial_mul_measureReal_div_covolume_add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {V : Set E} (hVc : Convex ℝ V) (hVμ : μ V ≠ ⊤)
    {S : Finset E} (hSL : (S : Set E) ⊆ L) (hSV : (S : Set E) ⊆ V)
    (haff : ∃ p : Fin (Module.finrank ℝ E + 1) → E,
      (∀ i, p i ∈ S) ∧ AffineIndependent ℝ p) :
    (S.card : ℝ) ≤
      ((Module.finrank ℝ E).factorial : ℝ) * μ.real V / covolume L μ +
        (Module.finrank ℝ E : ℝ) := by
  classical
  set n := Module.finrank ℝ E
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  have hrank : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, Fintype.card_fin]
  let b : Module.Basis (Fin n) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq hrank)
  let Φ : E ≃ₗ[ℝ] (Fin n → ℝ) := (b.ofZLatticeBasis ℝ L).equivFun
  let toZ : E → Fin n → ℤ := fun x ↦ if hx : x ∈ L then b.equivFun ⟨x, hx⟩ else 0
  have htoZ_eq : ∀ {x : E} (hx : x ∈ L), intCastFin n (toZ x) = Φ x := fun {x} hx ↦ by
    have htoZ_def : toZ x = b.equivFun ⟨x, hx⟩ := by dsimp [toZ]; split_ifs; rfl
    ext i
    have hrep : (b.ofZLatticeBasis ℝ L).repr ((⟨x, hx⟩ : L) : E) i = (b.repr ⟨x, hx⟩ i : ℝ) := by
      rw [Module.Basis.ofZLatticeBasis_repr_apply]
    change ((toZ x i : ℤ) : ℝ) = (b.ofZLatticeBasis ℝ L).repr x i
    rw [htoZ_def, hrep]; simp [Module.Basis.equivFun_apply]
  have htoZ_inj : Set.InjOn toZ (S : Set E) := fun x hx y hy hxy ↦ by
    have hxyR := congrArg (intCastFin n) hxy
    rw [htoZ_eq (hSL hx), htoZ_eq (hSL hy)] at hxyR
    exact Φ.injective hxyR
  let S_int : Finset (Fin n → ℤ) := S.image toZ
  obtain ⟨p, hp_mem, hp_aff⟩ := haff
  let p_int : Fin (n + 1) → (Fin n → ℤ) := fun i ↦ toZ (p i)
  have hp_int_aff : AffineIndependent ℝ (fun i j ↦ (p_int i j : ℝ)) := by
    have hcomp : (fun i ↦ intCastFin n (p_int i)) = Φ.toAffineEquiv ∘ p := by
      ext i j; exact congrFun (htoZ_eq (hSL (hp_mem i))) j
    change AffineIndependent ℝ (fun i ↦ intCastFin n (p_int i))
    rw [hcomp]; exact Φ.toAffineEquiv.affineIndependent_iff.mpr hp_aff
  have hbound := card_le_factorial_mul_volumeReal_convexHull_add
    ⟨p_int, fun i ↦ Finset.mem_image_of_mem toZ (hp_mem i), hp_int_aff⟩
  rw [Finset.card_image_of_injOn htoZ_inj] at hbound
  have hsub_img :
      convexHull ℝ ((fun z j ↦ (z j : ℝ)) '' (S_int : Set (Fin n → ℤ))) ⊆ Φ '' V := by
    refine convexHull_min ?_ (hVc.linear_image Φ.toLinearMap)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    change intCastFin n (toZ x) ∈ Φ '' V
    rw [htoZ_eq (hSL hxS)]; exact Set.mem_image_of_mem Φ (hSV hxS)
  have hvol_img : volume (Φ '' V) = μ V / ENNReal.ofReal (covolume L μ) :=
    ZLattice.volume_image_eq_measure_div_covolume L b μ V
  have hcov_pos : 0 < covolume L μ := ZLattice.covolume_pos L μ
  have hfin_img : volume (Φ '' V) ≠ ⊤ := by
    rw [hvol_img]; exact (ENNReal.div_lt_top hVμ (ENNReal.ofReal_pos.mpr hcov_pos).ne').ne
  have hvol_mono :
      volume.real (convexHull ℝ ((fun z j ↦ (z j : ℝ)) '' (S_int : Set (Fin n → ℤ)))) ≤
        volume.real (Φ '' V) := measureReal_mono hsub_img hfin_img
  have hvol_real : volume.real (Φ '' V) = μ.real V / covolume L μ := by
    rw [Measure.real, hvol_img, ENNReal.toReal_div, ENNReal.toReal_ofReal hcov_pos.le,
      Measure.real]
  calc (S.card : ℝ)
      ≤ (n.factorial : ℝ) *
          volume.real (convexHull ℝ ((fun z j ↦ (z j : ℝ)) '' (S_int : Set (Fin n → ℤ)))) +
            (n : ℝ) := hbound
    _ ≤ (n.factorial : ℝ) * (μ.real V / covolume L μ) + (n : ℝ) := by
        gcongr; exact hvol_mono.trans_eq hvol_real
    _ = (n.factorial : ℝ) * μ.real V / covolume L μ + (n : ℝ) := by ring

/-- **Blichfeldt's bound for convex sets containing the origin**: if `V` is a bounded convex set
with `0 ∈ V` and `L ∩ V` linearly spans `E`, then `|(L : Set E) ∩ V| ≤ (dim E)! * μ.real V /
covolume L μ + dim E`. -/
theorem card_inter_le_factorial_mul_measureReal_div_covolume_add_of_zero_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {V : Set E} (hV0 : (0 : E) ∈ V) (hVc : Convex ℝ V) (hVb : Bornology.IsBounded V)
    (hrank : Module.finrank ℝ (span ℝ ((L : Set E) ∩ V)) = Module.finrank ℝ E) :
    (((L : Set E) ∩ V).ncard : ℝ) ≤
      ((Module.finrank ℝ E).factorial : ℝ) * μ.real V / covolume L μ +
        (Module.finrank ℝ E : ℝ) := by
  have hfin : ((L : Set E) ∩ V).Finite := by
    have := L.toAddSubgroup.finite_inter hVb; rwa [Set.inter_comm] at this
  let S : Finset E := hfin.toFinset
  have hS_coe : (S : Set E) = (L : Set E) ∩ V := hfin.coe_toFinset
  have h0S : (0 : E) ∈ (S : Set E) := by rw [hS_coe]; exact ⟨L.zero_mem, hV0⟩
  have hspan_top : span ℝ (S : Set E) = ⊤ := hS_coe ▸ Submodule.eq_top_of_finrank_eq hrank
  have hvspan_top : vectorSpan ℝ (S : Set E) = ⊤ := by
    rw [eq_top_iff, ← hspan_top, Submodule.span_le]
    intro x hx; simpa using vsub_mem_vectorSpan ℝ hx h0S
  have haspan_top : affineSpan ℝ (S : Set E) = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨0, h0S⟩).mpr
      hvspan_top
  have haff := exists_affineIndependent_fin_of_affineSpan_eq_top id S (by simpa using haspan_top)
  rw [← hS_coe, Set.ncard_coe_finset]
  exact card_inter_le_factorial_mul_measureReal_div_covolume_add L μ hVc hVb.measure_lt_top.ne
    (hS_coe ▸ Set.inter_subset_left) (hS_coe ▸ Set.inter_subset_right) (by simpa using haff)

/-- **Necessity of `0 ∈ V` in the linear-rank specialization**: in `ℝ²`, the rectangle
`V = [0, 10] × [99/100, 101/100]` has full linear lattice rank `finrank ℝ (span ℝ (ℤ² ∩ V)) = 2`,
yet `|ℤ² ∩ V| = 11 > 2! * vol(V) / covolume(ℤ²) + 2 = 12/5`. -/
theorem blichfeldt_not_zero_mem_counterexample :
    let L : Submodule ℤ (Fin 2 → ℝ) := span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))
    let V : Set (Fin 2 → ℝ) := Set.Icc ![0, 99 / 100] ![10, 101 / 100]
    Convex ℝ V ∧ Bornology.IsBounded V ∧
      Module.finrank ℝ (span ℝ ((L : Set (Fin 2 → ℝ)) ∩ V)) =
        Module.finrank ℝ (Fin 2 → ℝ) ∧
      ((Module.finrank ℝ (Fin 2 → ℝ)).factorial : ℝ) * volume.real V / covolume L volume +
          (Module.finrank ℝ (Fin 2 → ℝ) : ℝ) <
        (((L : Set (Fin 2 → ℝ)) ∩ V).ncard : ℝ) := by
  intro L V
  have : DiscreteTopology L := inferInstance
  have : IsZLattice ℝ L := ⟨eq_top_iff.mpr <| (Pi.basisFun ℝ (Fin 2)).span_eq ▸
    Submodule.span_le.mpr fun _ h ↦ Submodule.subset_span (Submodule.subset_span h)⟩
  have hVc : Convex ℝ V := convex_Icc _ _
  have hVb : Bornology.IsBounded V := isCompact_Icc.isBounded
  have hfin : ((L : Set (Fin 2 → ℝ)) ∩ V).Finite := by
    have := L.toAddSubgroup.finite_inter hVb; rwa [Set.inter_comm] at this
  let pt : Fin 11 → (Fin 2 → ℝ) := fun k ↦ ![(k : ℝ), 1]
  have hpt_inj : Function.Injective pt := fun a b hab ↦
    Fin.ext (Nat.cast_injective (by simpa [pt] using congrFun hab 0 : (a : ℝ) = b))
  have hpt_mem : ∀ k : Fin 11, pt k ∈ (L : Set (Fin 2 → ℝ)) ∩ V := fun k ↦ by
    refine ⟨?_, ?_⟩
    · have heq : pt k =
          (k : ℤ) • Pi.basisFun ℝ (Fin 2) 0 + (1 : ℤ) • Pi.basisFun ℝ (Fin 2) 1 := by
        ext i; fin_cases i <;> simp [pt, Pi.basisFun_apply]
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ (k : ℤ) (Submodule.subset_span (Set.mem_range_self 0)))
        (Submodule.smul_mem _ (1 : ℤ) (Submodule.subset_span (Set.mem_range_self 1)))
    · rw [Set.mem_Icc]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
      · simp [pt]
      · simp [pt]; norm_num
      · simpa [pt] using (by exact_mod_cast (show (k : ℕ) ≤ 10 by omega) : (k : ℝ) ≤ 10)
      · simp [pt]; norm_num
  have hrank : Module.finrank ℝ (span ℝ ((L : Set (Fin 2 → ℝ)) ∩ V)) =
      Module.finrank ℝ (Fin 2 → ℝ) := by
    refine le_antisymm (Submodule.finrank_le _) ?_
    have htop : span ℝ ((L : Set (Fin 2 → ℝ)) ∩ V) = ⊤ := by
      rw [eq_top_iff]; intro x _
      have hsub : Set.range (Pi.basisFun ℝ (Fin 2)) ⊆
          (span ℝ ((L : Set (Fin 2 → ℝ)) ∩ V) : Set (Fin 2 → ℝ)) := by
        rintro _ ⟨i, rfl⟩; fin_cases i
        · have h0 : Pi.basisFun ℝ (Fin 2) 0 = pt 1 - pt 0 := by
            ext j; fin_cases j <;> simp [pt, Pi.basisFun_apply]
          exact h0 ▸ Submodule.sub_mem _ (Submodule.subset_span (hpt_mem 1))
            (Submodule.subset_span (hpt_mem 0))
        · have h1 : Pi.basisFun ℝ (Fin 2) 1 = pt 0 := by
            ext j; fin_cases j <;> simp [pt, Pi.basisFun_apply]
          exact h1 ▸ Submodule.subset_span (hpt_mem 0)
      exact Submodule.span_le.mpr hsub (by rw [(Pi.basisFun ℝ (Fin 2)).span_eq]; trivial)
    rw [htop, finrank_top]
  have hvol : volume.real V = 1 / 5 := by
    rw [Measure.real, Real.volume_Icc_pi_toReal (fun i ↦ by fin_cases i <;> norm_num),
      Fin.prod_univ_two]
    norm_num
  have hncard : 11 ≤ ((L : Set (Fin 2 → ℝ)) ∩ V).ncard := by
    have h1 := Set.ncard_le_ncard (Set.range_subset_iff.mpr hpt_mem) hfin
    rwa [Set.ncard_range_of_injective hpt_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  refine ⟨hVc, hVb, hrank, ?_⟩
  rw [Module.finrank_fin_fun, hvol, covolume_pi_basisFun_eq_one 2]
  have hncardR : (11 : ℝ) ≤ (((L : Set (Fin 2 → ℝ)) ∩ V).ncard : ℝ) := by exact_mod_cast hncard
  norm_num; linarith

end ZLattice
