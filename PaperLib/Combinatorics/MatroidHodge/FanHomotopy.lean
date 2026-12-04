module

public import PaperLib.Combinatorics.MatroidHodge.KahlerPackage
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Signature Homotopy Invariance and Kähler Homotopy

Provides real-algebraic homotopy tools for proving the Kähler package:

1. **Signature semicontinuity and homotopy invariance** (`eventually_sigPos_le_of_tendsto`,
   `sigPos_le_of_tendsto_le`, `sigPos_const_of_nondegenerate_Icc`): for pointwise-continuous
   families of symmetric bilinear forms on a finite-dimensional real vector space, `sigPos` and
   `sigNeg` are lower semicontinuous and constant along nondegenerate paths over `[a, b]`.
2. **Signature criterion for Hodge–Riemann and Kähler homotopy**
   (`satisfiesHodgeRiemann_of_sig_eq`, `satisfiesKahlerPackage_of_segment_hl`): under Poincaré
   duality and Hard Lefschetz, `SatisfiesHodgeRiemann` is determined solely by the inertia
   `(sigPos, sigNeg)` of the Lefschetz bilinear forms `Q_{ℓ, k}`, so it transfers across any
   continuous nondegenerate homotopy of Lefschetz forms.
-/

@[expose] public section

open Filter Topology Metric

namespace GradedAlgebra

/-! ### 1. Signature Semicontinuity and Homotopy Invariance -/

section SignatureHomotopy

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private lemma pi_norm_le_one_of_mem_sphere {r : ℕ} {u : Fin r → ℝ}
    (hu : u ∈ Metric.sphere (0 : Fin r → ℝ) 1) (i : Fin r) : |u i| ≤ 1 := by
  have h1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖u‖ := norm_le_pi_norm u i
    _ = 1 := h1

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Lower semicontinuity of `sigPos` for pointwise-convergent bilinear forms on a
finite-dimensional real vector space. -/
theorem eventually_sigPos_le_of_tendsto {α : Type*} {F : Filter α}
    (B : α → LinearMap.BilinForm ℝ V) (B₀ : LinearMap.BilinForm ℝ V)
    (htend : ∀ x y : V, Tendsto (fun a ↦ B a x y) F (nhds (B₀ x y))) :
    ∀ᶠ a in F, sigPos B₀.toQuadraticMap ≤ sigPos (B a).toQuadraticMap := by
  obtain ⟨W, hWdim, hWpos⟩ :=
    QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef B₀.toQuadraticMap
  set r : ℕ := Module.finrank ℝ W
  by_cases hr : r = 0
  · exact Eventually.of_forall fun _ ↦ by rw [← hWdim, hr]; exact Nat.zero_le _
  let _ : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
  let _ : Nontrivial (Fin r → ℝ) := Function.nontrivial
  let b : Module.Basis (Fin r) ℝ W := Module.finBasis ℝ W
  let e : (Fin r → ℝ) ≃ₗ[ℝ] W := (b.equivFun).symm
  have he_apply : ∀ u : Fin r → ℝ, (e u : V) = ∑ i : Fin r, u i • (b i : V) := fun u ↦ by
    have h1 : e u = ∑ i : Fin r, u i • b i := by
      simp [e, Module.Basis.equivFun_symm_apply]
    rw [h1, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hq_expand : ∀ (C : LinearMap.BilinForm ℝ V) (u : Fin r → ℝ),
      C (e u) (e u) = ∑ i : Fin r, ∑ j : Fin r, u i * u j * C (b i) (b j) := fun C u ↦ by
    rw [he_apply u, map_sum]
    trans ∑ j : Fin r, ∑ i : Fin r, u i * u j * C (b i) (b j)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_sum, LinearMap.sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    · exact Finset.sum_comm
  let q₀ : (Fin r → ℝ) → ℝ := fun u ↦ B₀ (e u) (e u)
  have hq₀_cont : Continuous q₀ := by
    have hEq : q₀ = fun u ↦ ∑ i : Fin r, ∑ j : Fin r, u i * u j * B₀ (b i) (b j) :=
      funext (hq_expand B₀)
    rw [hEq]
    exact continuous_finset_sum' _ _ fun i _ ↦ continuous_finset_sum' _ _ fun j _ ↦
      ((continuous_apply i).mul (continuous_apply j)).mul continuous_const
  have hs_ne : (Metric.sphere (0 : Fin r → ℝ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : Fin r → ℝ) 1).exists_isMinOn hs_ne
    hq₀_cont.continuousOn
  have hu₀_ne : e u₀ ≠ 0 := fun h0 ↦ by
    have h1 : u₀ = 0 := e.injective (h0.trans (map_zero e).symm)
    rw [h1, Metric.mem_sphere, dist_self] at hu₀
    exact zero_ne_one hu₀
  have hm_pos : 0 < q₀ u₀ := hWpos (e u₀) hu₀_ne
  let δ : ℝ := q₀ u₀ / (r * r : ℝ)
  have hδ_pos : 0 < δ := by
    have hrpos : (0 : ℝ) < (r * r : ℝ) := by positivity
    exact div_pos hm_pos hrpos
  have hev_pair : ∀ i j : Fin r, ∀ᶠ a in F, |B a (b i) (b j) - B₀ (b i) (b j)| < δ :=
    fun i j ↦ by
      have h1 := (Metric.tendsto_nhds.mp (htend (b i) (b j))) δ hδ_pos
      simpa [Real.dist_eq] using h1
  have hev_all : ∀ᶠ a in F, ∀ i j : Fin r, |B a (b i) (b j) - B₀ (b i) (b j)| < δ := by
    rw [eventually_all]
    exact fun i ↦ eventually_all.mpr fun j ↦ hev_pair i j
  filter_upwards [hev_all] with a ha
  have hpos_a : ((B a).toQuadraticMap.comp W.subtype).PosDef := by
    intro w hw
    let u : Fin r → ℝ := e.symm w
    have hu_ne : u ≠ 0 := fun h0 ↦ hw (by
      have h1 := congrArg e h0; simpa [u] using h1)
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let v : Fin r → ℝ := (‖u‖⁻¹) • u
    have hv_mem : v ∈ Metric.sphere (0 : Fin r → ℝ) 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hdiff : |B a (e v) (e v) - B₀ (e v) (e v)| < q₀ u₀ := by
      rw [hq_expand (B a) v, hq_expand B₀ v, ← Finset.sum_sub_distrib]
      calc |∑ i : Fin r, (∑ j : Fin r, v i * v j * B a (b i) (b j) -
              ∑ j : Fin r, v i * v j * B₀ (b i) (b j))|
          ≤ ∑ i : Fin r, |∑ j : Fin r, v i * v j * B a (b i) (b j) -
              ∑ j : Fin r, v i * v j * B₀ (b i) (b j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin r, |∑ j : Fin r, (v i * v j * B a (b i) (b j) -
              v i * v j * B₀ (b i) (b j))| := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_sub_distrib]
        _ ≤ ∑ i : Fin r, ∑ j : Fin r, |v i * v j * (B a (b i) (b j) - B₀ (b i) (b j))| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 : ∀ j, v i * v j * B a (b i) (b j) - v i * v j * B₀ (b i) (b j) =
                v i * v j * (B a (b i) (b j) - B₀ (b i) (b j)) := fun _ ↦ by ring
            simp_rw [h1]
            exact Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _i : Fin r, ∑ _j : Fin r, δ := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            have hvi : |v i| ≤ 1 := pi_norm_le_one_of_mem_sphere hv_mem i
            have hvj : |v j| ≤ 1 := pi_norm_le_one_of_mem_sphere hv_mem j
            have hprod : |v i| * |v j| ≤ 1 := by
              calc |v i| * |v j| ≤ 1 * 1 := mul_le_mul hvi hvj (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            calc |v i| * |v j| * |B a (b i) (b j) - B₀ (b i) (b j)|
                ≤ 1 * |B a (b i) (b j) - B₀ (b i) (b j)| :=
                  mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
              _ = |B a (b i) (b j) - B₀ (b i) (b j)| := one_mul _
              _ < δ := ha i j
        _ = q₀ u₀ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
            have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
            field_simp [hrne]
    have hv_pos : 0 < B a (e v) (e v) := by
      have hge : q₀ u₀ ≤ B₀ (e v) (e v) := hmin hv_mem
      linarith [(abs_lt.mp hdiff).1]
    have hw_eq : (w : V) = ‖u‖ • (e v : V) := by
      have h1 : w = ‖u‖ • e v := by
        rw [← map_smul]; change w = e (‖u‖ • (‖u‖⁻¹ • u))
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        exact (e.apply_symm_apply w).symm
      rw [h1]; rfl
    change 0 < B a (w : V) (w : V)
    rw [hw_eq, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    have hsq : 0 < ‖u‖ * ‖u‖ := mul_pos hnorm_pos hnorm_pos
    calc 0 < (‖u‖ * ‖u‖) * B a (e v) (e v) := mul_pos hsq hv_pos
      _ = ‖u‖ * (‖u‖ * B a (e v) (e v)) := by ring
  rw [← hWdim]
  exact le_sigPos_of_posDef (B a).toQuadraticMap hpos_a

/-- Lower semicontinuity of `sigNeg` for pointwise-convergent bilinear forms. -/
theorem eventually_sigNeg_le_of_tendsto {α : Type*} {F : Filter α}
    (B : α → LinearMap.BilinForm ℝ V) (B₀ : LinearMap.BilinForm ℝ V)
    (htend : ∀ x y : V, Tendsto (fun a ↦ B a x y) F (nhds (B₀ x y))) :
    ∀ᶠ a in F, sigNeg B₀.toQuadraticMap ≤ sigNeg (B a).toQuadraticMap := by
  have hneg : ∀ C : LinearMap.BilinForm ℝ V, (-C).toQuadraticMap = -C.toQuadraticMap := fun C ↦ by
    ext x; simp
  have h1 := eventually_sigPos_le_of_tendsto (fun a ↦ -B a) (-B₀)
    fun x y ↦ (htend x y).neg
  filter_upwards [h1] with a ha
  rwa [hneg, hneg, sigPos_neg, sigPos_neg] at ha

/-- Upper bound preservation for `sigPos` under pointwise limits: if `sigPos (B a) ≤ k` eventually
along a nontrivial filter `F` and `B a → B₀` pointwise, then `sigPos B₀ ≤ k`. -/
theorem sigPos_le_of_tendsto_le {α : Type*} {F : Filter α} [F.NeBot]
    (B : α → LinearMap.BilinForm ℝ V) (B₀ : LinearMap.BilinForm ℝ V) {k : ℕ}
    (htend : ∀ x y : V, Tendsto (fun a ↦ B a x y) F (nhds (B₀ x y)))
    (hle : ∀ᶠ a in F, sigPos (B a).toQuadraticMap ≤ k) :
    sigPos B₀.toQuadraticMap ≤ k := by
  have hboth := (eventually_sigPos_le_of_tendsto B B₀ htend).and hle
  obtain ⟨a, h1, h2⟩ := hboth.exists
  exact h1.trans h2

/-- **Signature Homotopy Invariance**: along a pointwise-continuous family of nondegenerate
symmetric bilinear forms on `[a, b]`, both `sigPos` and `sigNeg` are constant. -/
theorem sigPos_const_of_nondegenerate_Icc {a b : ℝ}
    (B : ℝ → LinearMap.BilinForm ℝ V)
    (hcont : ∀ x y : V, ContinuousOn (fun t ↦ B t x y) (Set.Icc a b))
    (hnd : ∀ t ∈ Set.Icc a b, (B t).toQuadraticMap.Nondegenerate) :
    ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
      sigPos (B t).toQuadraticMap = sigPos (B s).toQuadraticMap ∧
      sigNeg (B t).toQuadraticMap = sigNeg (B s).toQuadraticMap := by
  let f : ℝ → ℕ := fun t ↦ sigPos (B t).toQuadraticMap
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    intro t₀ ht₀
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    have htend : ∀ x y : V,
        Tendsto (fun t ↦ B t x y) (nhdsWithin t₀ (Set.Icc a b)) (nhds (B t₀ x y)) :=
      fun x y ↦ hcont x y t₀ ht₀
    have hpos := eventually_sigPos_le_of_tendsto B (B t₀) htend
    have hneg := eventually_sigNeg_le_of_tendsto B (B t₀) htend
    have hmem : ∀ᶠ t in nhdsWithin t₀ (Set.Icc a b), t ∈ Set.Icc a b :=
      self_mem_nhdsWithin
    filter_upwards [hpos, hneg, hmem] with t hp hn ht
    have hsum0 :=
      QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (B t₀).toQuadraticMap (hnd t₀ ht₀)
    have hsumt :=
      QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (B t).toQuadraticMap (hnd t ht)
    change sigPos (B t).toQuadraticMap = sigPos (B t₀).toQuadraticMap
    omega
  intro t ht s hs
  have hpeq : sigPos (B t).toQuadraticMap = sigPos (B s).toQuadraticMap :=
    isPreconnected_Icc.constant hf_cont ht hs
  have hsumt := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (B t).toQuadraticMap (hnd t ht)
  have hsums := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (B s).toQuadraticMap (hnd s hs)
  exact ⟨hpeq, by omega⟩

end SignatureHomotopy

/-! ### 2. Signature Characterization of Hodge–Riemann and Kähler Homotopy -/

section KahlerHomotopy

variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable (𝒜 : ℕ → Submodule ℝ A) [SetLike.GradedMonoid 𝒜] (d : ℕ)

/-- Under Poincaré duality and Hard Lefschetz, every Lefschetz bilinear form `lefschetzBilin k`
is nondegenerate. -/
theorem nondegenerate_lefschetzBilin_of_pd_hl {deg : 𝒜 d →ₗ[ℝ] ℝ} {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hPD : SatisfiesPoincareDuality 𝒜 d deg) (hHL : SatisfiesHardLefschetz 𝒜 d hℓ)
    (k : ℕ) (hk : 2 * k ≤ d) :
    (lefschetzBilin 𝒜 d deg hℓ k hk).toQuadraticMap.Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hzero : ∀ y : 𝒜 k, lefschetzBilin 𝒜 d deg hℓ k hk x y = 0 := fun y ↦ by
    have h0 : lefschetzBilin 𝒜 d deg hℓ k hk x x = 0 := (QuadraticMap.mem_radical_iff'.mp hx).1
    have h1 : lefschetzBilin 𝒜 d deg hℓ k hk (x + y) (x + y) =
        lefschetzBilin 𝒜 d deg hℓ k hk y y := (QuadraticMap.mem_radical_iff'.mp hx).2 y
    have hsym := (isSymm_lefschetzBilin 𝒜 d deg hℓ k hk).eq y x
    simp only [map_add, LinearMap.add_apply] at h1
    linarith
  have hLx : lefschetzMap 𝒜 d hℓ k hk x = 0 := by
    have hpair : poincarePairing 𝒜 d deg (d - k) (Nat.sub_le d k)
        (lefschetzMap 𝒜 d hℓ k hk x) = 0 := by
      ext y
      have hy' : y.1 ∈ 𝒜 k := by convert y.2; omega
      have h0 := hzero ⟨y.1, hy'⟩
      rw [poincarePairing_apply, LinearMap.zero_apply]
      rw [lefschetzBilin_apply] at h0
      convert h0 using 2
      ext
      simp only [coe_lefschetzMap_apply]
      ring
    exact (hPD (d - k) (Nat.sub_le d k)).1 (hpair.trans (map_zero _).symm)
  exact (hHL k hk).1 (hLx.trans (map_zero _).symm)

/-- Under Hard Lefschetz, the Lefschetz quadratic form `Q_{ℓ, k}` splits orthogonally as
`Q_{ℓ, k - 1} ⊕ Q_{ℓ, k}|_{P_ℓ^k}` for `1 ≤ k` and `2 * k ≤ d`. -/
lemma sig_lefschetzBilin_split [∀ k, FiniteDimensional ℝ (𝒜 k)] {deg : 𝒜 d →ₗ[ℝ] ℝ}
    {ℓ : A} {hℓ : ℓ ∈ 𝒜 1} (hHL : SatisfiesHardLefschetz 𝒜 d hℓ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d) :
    sigPos (lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap =
      sigPos (lefschetzBilin 𝒜 d deg hℓ (k - 1) (by omega)).toQuadraticMap +
      sigPos ((lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap.comp
        (kahlerPrimitive 𝒜 d ℓ k).subtype) ∧
    sigNeg (lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap =
      sigNeg (lefschetzBilin 𝒜 d deg hℓ (k - 1) (by omega)).toQuadraticMap +
      sigNeg ((lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap.comp
        (kahlerPrimitive 𝒜 d ℓ k).subtype) := by
  have hk_pred : 2 * (k - 1) ≤ d := by omega
  have hcompl := isCompl_map_mul_kahlerPrimitive 𝒜 d hHL hk1 hk2
  have hinj_step : Function.Injective (lefschetzPredMap 𝒜 hℓ hk1) := by
    have hinj := injective_lefschetzStepMap 𝒜 d hHL (k := k - 1) (by omega)
    intro u v huv
    apply hinj
    apply Subtype.ext
    change ℓ * u.1 = ℓ * v.1
    exact congrArg (fun z : 𝒜 k ↦ z.1) huv
  let e_range : 𝒜 (k - 1) ≃ₗ[ℝ] LinearMap.range (lefschetzPredMap 𝒜 hℓ hk1) :=
    LinearEquiv.ofInjective (lefschetzPredMap 𝒜 hℓ hk1) hinj_step
  let e_split : (𝒜 (k - 1) × kahlerPrimitive 𝒜 d ℓ k) ≃ₗ[ℝ] 𝒜 k :=
    (e_range.prodCongr (LinearEquiv.refl ℝ _)).trans (Submodule.prodEquivOfIsCompl _ _ hcompl)
  let Qk := (lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap
  let Qpred := (lefschetzBilin 𝒜 d deg hℓ (k - 1) hk_pred).toQuadraticMap
  let Qprim := Qk.comp (kahlerPrimitive 𝒜 d ℓ k).subtype
  have hequiv : QuadraticMap.Equivalent (Qpred.prod Qprim) Qk := by
    refine ⟨e_split, fun ⟨u, v⟩ ↦ ?_⟩
    change Qk (lefschetzPredMap 𝒜 hℓ hk1 u + (v : 𝒜 k)) =
      Qpred u + Qprim v
    change lefschetzBilin 𝒜 d deg hℓ k hk2 (lefschetzPredMap 𝒜 hℓ hk1 u + v)
        (lefschetzPredMap 𝒜 hℓ hk1 u + v) =
      lefschetzBilin 𝒜 d deg hℓ (k - 1) hk_pred u u + lefschetzBilin 𝒜 d deg hℓ k hk2 v v
    have horth1 : lefschetzBilin 𝒜 d deg hℓ k hk2 (lefschetzPredMap 𝒜 hℓ hk1 u) v = 0 :=
      lefschetzBilin_mul_eq_zero_of_mem_kahlerPrimitive 𝒜 d deg hℓ hk1 hk2 u v.2
    have horth2 : lefschetzBilin 𝒜 d deg hℓ k hk2 v (lefschetzPredMap 𝒜 hℓ hk1 u) = 0 :=
      (isSymm_lefschetzBilin 𝒜 d deg hℓ k hk2).eq _ _ |>.trans horth1
    have hmul : lefschetzBilin 𝒜 d deg hℓ k hk2
        (lefschetzPredMap 𝒜 hℓ hk1 u) (lefschetzPredMap 𝒜 hℓ hk1 u) =
        lefschetzBilin 𝒜 d deg hℓ (k - 1) hk_pred u u := by
      simp only [lefschetzBilin_apply]
      congr 1; ext
      simp only [coe_lefschetzPredMap_apply]
      have hexp : d - 2 * (k - 1) = (d - 2 * k) + 2 := by omega
      rw [hexp, pow_add, sq]; ring
    simp only [map_add, LinearMap.add_apply, horth1, horth2, hmul, add_zero, zero_add]
  exact ⟨hequiv.sigPos_eq.symm.trans (QuadraticForm.sigPos_prod Qpred Qprim),
    hequiv.sigNeg_eq.symm.trans (QuadraticForm.sigNeg_prod Qpred Qprim)⟩

/-- Under `PD + HL` with `𝒜 (d + 1) = ⊥`, `SatisfiesHodgeRiemann` holds iff for every `2 * k ≤ d`
the Lefschetz quadratic form `Q_{ℓ, k}` has zero negative-index jump at even `k` and zero
positive-index jump at odd `k`. -/
theorem fan_satisfiesHodgeRiemann_sig [∀ k, FiniteDimensional ℝ (𝒜 k)] (hvan : 𝒜 (d + 1) = ⊥)
    {deg : 𝒜 d →ₗ[ℝ] ℝ} {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hPD : SatisfiesPoincareDuality 𝒜 d deg) (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) :
    SatisfiesHodgeRiemann 𝒜 d deg hℓ ↔
      (sigNeg (lefschetzBilin 𝒜 d deg hℓ 0 (Nat.zero_le d)).toQuadraticMap = 0) ∧
      (∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d),
        if Even k then
          sigNeg (lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap =
            sigNeg (lefschetzBilin 𝒜 d deg hℓ (k - 1) (by omega)).toQuadraticMap
        else
          sigPos (lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap =
            sigPos (lefschetzBilin 𝒜 d deg hℓ (k - 1) (by omega)).toQuadraticMap) := by
  have hprim_nd : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d),
      ((lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap.comp
        (kahlerPrimitive 𝒜 d ℓ k).subtype).Nondegenerate := fun k hk1 hk2 ↦ by
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hnd := QuadraticMap.nondegenerate_iff_radical_eq_bot.mp
      (nondegenerate_lefschetzBilin_of_pd_hl 𝒜 d hPD hHL k hk2)
    have hcompl := isCompl_map_mul_kahlerPrimitive 𝒜 d hHL hk1 hk2
    have hv_rad : (v : 𝒜 k) ∈ (lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap.radical := by
      rw [QuadraticMap.mem_radical_iff']
      have hv0 : lefschetzBilin 𝒜 d deg hℓ k hk2 v.1 v.1 = 0 :=
        (QuadraticMap.mem_radical_iff'.mp hv).1
      refine ⟨hv0, fun w ↦ ?_⟩
      have hw_mem : w ∈ LinearMap.range (lefschetzPredMap 𝒜 hℓ hk1) ⊔ kahlerPrimitive 𝒜 d ℓ k := by
        rw [hcompl.sup_eq_top]; trivial
      obtain ⟨_, ⟨u, rfl⟩, p, hp, rfl⟩ := Submodule.mem_sup.mp hw_mem
      have h1 : lefschetzBilin 𝒜 d deg hℓ k hk2 v.1 (lefschetzPredMap 𝒜 hℓ hk1 u) = 0 :=
        (isSymm_lefschetzBilin 𝒜 d deg hℓ k hk2).eq _ _ |>.trans
          (lefschetzBilin_mul_eq_zero_of_mem_kahlerPrimitive 𝒜 d deg hℓ hk1 hk2 u v.2)
      have h2' : lefschetzBilin 𝒜 d deg hℓ k hk2 (v.1 + p) (v.1 + p) =
          lefschetzBilin 𝒜 d deg hℓ k hk2 p p :=
        (QuadraticMap.mem_radical_iff'.mp hv).2 ⟨p, hp⟩
      have hsym_p := (isSymm_lefschetzBilin 𝒜 d deg hℓ k hk2).eq p v.1
      simp only [map_add, LinearMap.add_apply] at h2'
      have h2 : lefschetzBilin 𝒜 d deg hℓ k hk2 v.1 p = 0 := by linarith
      change lefschetzBilin 𝒜 d deg hℓ k hk2 (v.1 + (lefschetzPredMap 𝒜 hℓ hk1 u + p))
          (v.1 + (lefschetzPredMap 𝒜 hℓ hk1 u + p)) =
        lefschetzBilin 𝒜 d deg hℓ k hk2 (lefschetzPredMap 𝒜 hℓ hk1 u + p)
          (lefschetzPredMap 𝒜 hℓ hk1 u + p)
      have hsym_w := (isSymm_lefschetzBilin 𝒜 d deg hℓ k hk2).eq
        (lefschetzPredMap 𝒜 hℓ hk1 u + p) v.1
      simp only [map_add, LinearMap.add_apply] at hsym_w ⊢
      linarith
    rw [hnd, Submodule.mem_bot] at hv_rad
    exact Subtype.ext hv_rad
  constructor
  · intro hHR
    refine ⟨?_, fun k hk1 hk2 ↦ ?_⟩
    · have hpos0 : (lefschetzBilin 𝒜 d deg hℓ 0 (Nat.zero_le d)).toQuadraticMap.PosDef := by
        intro x hx
        have h1 := hHR 0 (Nat.zero_le d) x
          (by rw [kahlerPrimitive_zero_eq_top 𝒜 d hvan hℓ]; trivial) hx
        simpa using h1
      exact ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpos0).1
    · have ⟨hsp, hsn⟩ := sig_lefschetzBilin_split 𝒜 d (deg := deg) hHL hk1 hk2
      split_ifs with hev
      · have hpos : ((lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap.comp
            (kahlerPrimitive 𝒜 d ℓ k).subtype).PosDef := fun x hx ↦ by
          have h1 := hHR k hk2 x.1 x.2 (fun h0 ↦ hx (Subtype.ext h0))
          rw [hev.neg_one_pow, one_mul] at h1
          exact h1
        have h0 := ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpos).1
        omega
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
        have hpos : (-((lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap.comp
            (kahlerPrimitive 𝒜 d ℓ k).subtype)).PosDef := fun x hx ↦ by
          have h1 := hHR k hk2 x.1 x.2 (fun h0 ↦ hx (Subtype.ext h0))
          rw [hodd.neg_one_pow, neg_one_mul] at h1
          exact h1
        have h0 := ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpos).1
        rw [sigNeg_neg] at h0
        omega
  · rintro ⟨h0, hstep⟩ k hk x hxP hxne
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hnd0 := nondegenerate_lefschetzBilin_of_pd_hl 𝒜 d hPD hHL 0 (Nat.zero_le d)
      have hrad0 : (lefschetzBilin 𝒜 d deg hℓ 0 (Nat.zero_le d)).toQuadraticMap.radical = ⊥ :=
        QuadraticMap.nondegenerate_iff_radical_eq_bot.mp hnd0
      have hpos0 : (lefschetzBilin 𝒜 d deg hℓ 0 (Nat.zero_le d)).toQuadraticMap.PosDef :=
        (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mpr ⟨h0, hrad0⟩
      simpa using hpos0 x hxne
    · have ⟨hsp, hsn⟩ := sig_lefschetzBilin_split 𝒜 d (deg := deg) hHL hkpos hk
      have hstepk := hstep k hkpos hk
      have hrad : ((lefschetzBilin 𝒜 d deg hℓ k hk).toQuadraticMap.comp
          (kahlerPrimitive 𝒜 d ℓ k).subtype).radical = ⊥ :=
        QuadraticMap.nondegenerate_iff_radical_eq_bot.mp (hprim_nd k hkpos hk)
      by_cases hev : Even k
      · simp only [hev, ↓reduceIte] at hstepk
        have hsn0 : sigNeg ((lefschetzBilin 𝒜 d deg hℓ k hk).toQuadraticMap.comp
            (kahlerPrimitive 𝒜 d ℓ k).subtype) = 0 := by omega
        have hpos :=
          (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mpr ⟨hsn0, hrad⟩
        rw [hev.neg_one_pow, one_mul]
        exact hpos ⟨x, hxP⟩ (fun h ↦ hxne (congrArg Subtype.val h))
      · simp only [hev, ↓reduceIte] at hstepk
        have hodd : Odd k := Nat.not_even_iff_odd.mp hev
        have hsp0 : sigPos ((lefschetzBilin 𝒜 d deg hℓ k hk).toQuadraticMap.comp
            (kahlerPrimitive 𝒜 d ℓ k).subtype) = 0 := by omega
        have hneg_rad : (-((lefschetzBilin 𝒜 d deg hℓ k hk).toQuadraticMap.comp
            (kahlerPrimitive 𝒜 d ℓ k).subtype)).radical = ⊥ := by
          rw [QuadraticMap.radical_neg]; exact hrad
        have hsn_neg : sigNeg (-((lefschetzBilin 𝒜 d deg hℓ k hk).toQuadraticMap.comp
            (kahlerPrimitive 𝒜 d ℓ k).subtype)) = 0 := by
          rw [sigNeg_neg]; exact hsp0
        have hpos :=
          (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mpr ⟨hsn_neg, hneg_rad⟩
        rw [hodd.neg_one_pow, neg_one_mul]
        exact hpos ⟨x, hxP⟩ (fun h ↦ hxne (congrArg Subtype.val h))

/-- **Abstract Signature Transfer for Hodge–Riemann**: if two graded algebras of the same formal
dimension `d` both satisfy `PD` and `HL` with vanishing degree `d + 1`, and their Lefschetz
bilinear forms have identical positive and negative signatures in every degree `2 * k ≤ d`, then
`SatisfiesHodgeRiemann` transfers from the first to the second. -/
theorem satisfiesHodgeRiemann_of_sig_eq
    {A₀ A₁ : Type*} [CommRing A₀] [Algebra ℝ A₀] [CommRing A₁] [Algebra ℝ A₁]
    (𝒜₀ : ℕ → Submodule ℝ A₀) [SetLike.GradedMonoid 𝒜₀] [∀ k, FiniteDimensional ℝ (𝒜₀ k)]
    (𝒜₁ : ℕ → Submodule ℝ A₁) [SetLike.GradedMonoid 𝒜₁] [∀ k, FiniteDimensional ℝ (𝒜₁ k)]
    {d : ℕ} (hvan₀ : 𝒜₀ (d + 1) = ⊥) (hvan₁ : 𝒜₁ (d + 1) = ⊥)
    {deg₀ : 𝒜₀ d →ₗ[ℝ] ℝ} {ℓ₀ : A₀} {hℓ₀ : ℓ₀ ∈ 𝒜₀ 1}
    {deg₁ : 𝒜₁ d →ₗ[ℝ] ℝ} {ℓ₁ : A₁} {hℓ₁ : ℓ₁ ∈ 𝒜₁ 1}
    (hKP₀ : SatisfiesKahlerPackage 𝒜₀ d deg₀ hℓ₀)
    (hPD₁ : SatisfiesPoincareDuality 𝒜₁ d deg₁)
    (hHL₁ : SatisfiesHardLefschetz 𝒜₁ d hℓ₁)
    (hsig : ∀ (k : ℕ) (hk : 2 * k ≤ d),
      sigPos (lefschetzBilin 𝒜₁ d deg₁ hℓ₁ k hk).toQuadraticMap =
        sigPos (lefschetzBilin 𝒜₀ d deg₀ hℓ₀ k hk).toQuadraticMap ∧
      sigNeg (lefschetzBilin 𝒜₁ d deg₁ hℓ₁ k hk).toQuadraticMap =
        sigNeg (lefschetzBilin 𝒜₀ d deg₀ hℓ₀ k hk).toQuadraticMap) :
    SatisfiesHodgeRiemann 𝒜₁ d deg₁ hℓ₁ := by
  have h0 := (fan_satisfiesHodgeRiemann_sig 𝒜₀ d hvan₀ hKP₀.1 hKP₀.2.1).mp hKP₀.2.2
  rw [fan_satisfiesHodgeRiemann_sig 𝒜₁ d hvan₁ hPD₁ hHL₁]
  refine ⟨by rw [(hsig 0 (Nat.zero_le d)).2]; exact h0.1, fun k hk1 hk2 ↦ ?_⟩
  have hstep0 := h0.2 k hk1 hk2
  split_ifs with hev
  · simp only [hev, ↓reduceIte] at hstep0
    rw [(hsig k hk2).2, (hsig (k - 1) (by omega)).2]; exact hstep0
  · simp only [hev, ↓reduceIte] at hstep0
    rw [(hsig k hk2).1, (hsig (k - 1) (by omega)).1]; exact hstep0

/-- **Fixed-Algebra Kähler Homotopy Theorem**: on a fixed finite-dimensional graded algebra
satisfying `PD` and `𝒜 (d + 1) = ⊥`, if `ℓ₀` satisfies `SatisfiesKahlerPackage` and every point
on the affine segment `(1 - t) • ℓ₀ + t • ℓ₁` (`t ∈ [0, 1]`) satisfies `HL`, then `ℓ₁` satisfies
`SatisfiesKahlerPackage`. -/
theorem satisfiesKahlerPackage_of_segment_hl [∀ k, FiniteDimensional ℝ (𝒜 k)]
    (hvan : 𝒜 (d + 1) = ⊥) {deg : 𝒜 d →ₗ[ℝ] ℝ}
    {ℓ₀ ℓ₁ : A} {hℓ₀ : ℓ₀ ∈ 𝒜 1} {hℓ₁ : ℓ₁ ∈ 𝒜 1}
    (hKP₀ : SatisfiesKahlerPackage 𝒜 d deg hℓ₀)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      SatisfiesHardLefschetz 𝒜 d
        ((𝒜 1).add_mem ((𝒜 1).smul_mem (1 - t) hℓ₀) ((𝒜 1).smul_mem t hℓ₁))) :
    SatisfiesKahlerPackage 𝒜 d deg hℓ₁ := by
  have hmem : ∀ t : ℝ, (1 - t) • ℓ₀ + t • ℓ₁ ∈ 𝒜 1 := fun t ↦
    (𝒜 1).add_mem ((𝒜 1).smul_mem (1 - t) hℓ₀) ((𝒜 1).smul_mem t hℓ₁)
  have hHL₁ : SatisfiesHardLefschetz 𝒜 d hℓ₁ := by
    have h1 := hseg 1 ⟨zero_le_one, le_rfl⟩
    intro k hk
    have heq : lefschetzMap 𝒜 d hℓ₁ k hk = lefschetzMap 𝒜 d (hmem 1) k hk := by
      ext x; simp
    rw [heq]; exact h1 k hk
  refine ⟨hKP₀.1, hHL₁, ?_⟩
  refine satisfiesHodgeRiemann_of_sig_eq 𝒜 𝒜 hvan hvan hKP₀ hKP₀.1 hHL₁ fun k hk ↦ ?_
  let B : ℝ → LinearMap.BilinForm ℝ (𝒜 k) := fun t ↦ lefschetzBilin 𝒜 d deg (hmem t) k hk
  have hcont : ∀ x y : 𝒜 k, ContinuousOn (fun t ↦ B t x y) (Set.Icc 0 1) := fun x y ↦ by
    let term : Fin (d - 2 * k + 1) → 𝒜 d := fun j ↦
      ⟨ℓ₀ ^ (d - 2 * k - j.1) * ℓ₁ ^ j.1 * (x.1 * y.1), by
        have h1 := SetLike.GradedMul.mul_mem
          (SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ₀ (d - 2 * k - j.1))
            (pow_mem_of_mem_one 𝒜 hℓ₁ j.1))
          (SetLike.GradedMul.mul_mem x.2 y.2)
        have hj : j.1 ≤ d - 2 * k := Nat.lt_succ_iff.mp j.2
        rwa [show d - 2 * k - j.1 + j.1 + (k + k) = d by omega] at h1⟩
    have hpoly : ∀ t : ℝ, B t x y =
        ∑ j : Fin (d - 2 * k + 1),
          ((d - 2 * k).choose j.1 : ℝ) * (1 - t) ^ (d - 2 * k - j.1) * t ^ j.1 *
            deg (term j) := fun t ↦ by
      change deg ⟨((1 - t) • ℓ₀ + t • ℓ₁) ^ (d - 2 * k) * (x.1 * y.1), _⟩ = _
      have hbin : ((1 - t) • ℓ₀ + t • ℓ₁) ^ (d - 2 * k) * (x.1 * y.1) =
          ∑ j : Fin (d - 2 * k + 1),
            (((d - 2 * k).choose j.1 : ℝ) * (1 - t) ^ (d - 2 * k - j.1) * t ^ j.1) •
              (term j).1 := by
        rw [add_comm ((1 - t) • ℓ₀), add_pow, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_pow, smul_pow, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
        simp only [term, map_mul, map_natCast]
        ring
      have hsub : (⟨((1 - t) • ℓ₀ + t • ℓ₁) ^ (d - 2 * k) * (x.1 * y.1),
            pow_sub_two_mul_mul_mem_top 𝒜 d (hmem t) hk x.2 y.2⟩ : 𝒜 d) =
          ∑ j : Fin (d - 2 * k + 1),
            (((d - 2 * k).choose j.1 : ℝ) * (1 - t) ^ (d - 2 * k - j.1) * t ^ j.1) • term j := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        exact hbin
      rw [hsub, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    have hcont_all : Continuous (fun t ↦ B t x y) := by
      rw [show (fun t ↦ B t x y) = fun t ↦
          ∑ j : Fin (d - 2 * k + 1),
            ((d - 2 * k).choose j.1 : ℝ) * (1 - t) ^ (d - 2 * k - j.1) * t ^ j.1 *
              deg (term j) from funext hpoly]
      exact continuous_finset_sum' _ _ fun j _ ↦
        ((continuous_const.mul ((continuous_const.sub continuous_id).pow _)).mul
          (continuous_id.pow _)).mul continuous_const
    exact hcont_all.continuousOn
  have hnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (B t).toQuadraticMap.Nondegenerate := fun t ht ↦
    nondegenerate_lefschetzBilin_of_pd_hl 𝒜 d hKP₀.1 (hseg t ht) k hk
  have hconst := sigPos_const_of_nondegenerate_Icc B hcont hnd 1 ⟨zero_le_one, le_rfl⟩
    0 ⟨le_rfl, zero_le_one⟩
  have hB1 : B 1 = lefschetzBilin 𝒜 d deg hℓ₁ k hk := by
    ext x y; simp only [B, lefschetzBilin_apply]; congr 1; ext; simp
  have hB0 : B 0 = lefschetzBilin 𝒜 d deg hℓ₀ k hk := by
    ext x y; simp only [B, lefschetzBilin_apply]; congr 1; ext; simp
  rwa [hB1, hB0] at hconst

end KahlerHomotopy


end GradedAlgebra
