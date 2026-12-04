module

public import PaperLib.Geometry.StrebelDessinModuli.CriticalGraph

/-!
# Witness Independence, Biholomorphic Pullback, and Meromorphic Rigidity of Critical Graphs

Establishes three foundational invariance theorems for the critical metric ribbon graph
`CriticalAtlas.toRibbonGraph` of a Strebel quadratic differential `q.IsStrebelOn P L` (`3 ≤ P.card`)
on a compact connected Hausdorff Riemann surface `X`:

1. **Witness & atlas independence** (`isoOfCriticalAtlas`, `areMetricIso_of_criticalAtlas`):
   any two Strebel witnesses `W₁, W₂` and vertex atlases `A₁, A₂` on the same marked vertex set `V`
   yield canonically metric-isomorphic critical ribbon graphs.
2. **Meromorphic equality rigidity** (`eq_of_isStrebelOn_of_meromorphicEq`):
   two Strebel differentials satisfying `q₁.MeromorphicEq q₂` have identical pole sets,
   circumferences, and pointwise values (`q₁ = q₂`).
3. **Biholomorphic pullback invariance** (`StrebelWitness.pullback`, `CriticalAtlas.pullback`,
   `isoOfPullback`, `areMetricIso_pullback`):
   pulling back along any biholomorphism `e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X` induces a metric
   isomorphism of critical ribbon graphs.

## Main declarations

* `TauCeti.RiemannSurface.CriticalAtlas.dartMap`,
  `TauCeti.RiemannSurface.CriticalAtlas.isoOfCriticalAtlas`,
  `TauCeti.RiemannSurface.CriticalAtlas.areMetricIso_of_criticalAtlas`.
* `TauCeti.RiemannSurface.eq_of_isStrebelOn_of_meromorphicEq`.
* `TauCeti.RiemannSurface.StrebelWitness.congr`,
  `TauCeti.RiemannSurface.CriticalAtlas.areMetricIso_of_isStrebelOn`.
* `TauCeti.RiemannSurface.StrebelWitness.pullback`,
  `TauCeti.RiemannSurface.CriticalAtlas.pullback`,
  `TauCeti.RiemannSurface.CriticalAtlas.isoOfPullback`,
  `TauCeti.RiemannSurface.CriticalAtlas.areMetricIso_pullback`.
-/

@[expose] public noncomputable section

open Filter IsManifold Set Topology Metric
open scoped Manifold

namespace TauCeti.RiemannSurface

universe u

/-! ### 1. Root-of-Unity Helpers for Rotation Equivariance -/

private def rootOfUnity (k : ℕ) (j : Fin k) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ))

private theorem rootOfUnity_ne_zero (k : ℕ) (j : Fin k) : rootOfUnity k j ≠ 0 :=
  Complex.exp_ne_zero _

private theorem rootOfUnity_finRotate {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    rootOfUnity k (finRotate k j) =
      Complex.exp (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ)) * rootOfUnity k j := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rootOfUnity, rootOfUnity, ← Complex.exp_add]
  by_cases hlt : j.1 + 1 < k
  · have hval : (finRotate k j).1 = j.1 + 1 := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have h1 : j.1 < k' := by omega
      have h2 := finRotate_of_lt (n := k') h1
      simpa using congrArg Fin.val h2
    rw [hval]
    congr 1; push_cast; field_simp [hkC]; ring
  · have hj_eq : j.1 + 1 = k := by omega
    have hval : (finRotate k j).1 = 0 := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hj' : j = Fin.last k' := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hj', finRotate_last]; rfl
    rw [hval, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have harg : Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I := by
      have hjC : (j : ℂ) + 1 = (k : ℂ) := by exact_mod_cast hj_eq
      push_cast; field_simp [hkC]; rw [← hjC]; ring
    rw [harg, Complex.exp_two_pi_mul_I]

private theorem rootOfUnity_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (rootOfUnity k) := by
  intro j₁ j₂ h
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have heq := Complex.exp_eq_exp_iff_exists_int.mp h
  obtain ⟨n, hn⟩ := heq
  rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I =
      Complex.I * ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring] at hn
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, add_zero,
    Complex.intCast_re, Complex.intCast_im, mul_zero] at him
  have hmul : 2 * Real.pi * (j₁ : ℝ) = 2 * Real.pi * ((j₂ : ℝ) + (n : ℝ) * (k : ℝ)) := by
    have h2 := congrArg (· * (k : ℝ)) him
    simp only [zero_add, add_mul] at h2
    rw [div_mul_cancel₀ _ hkR.ne', div_mul_cancel₀ _ hkR.ne'] at h2
    linarith
  have hreal : (j₁ : ℝ) = (j₂ : ℝ) + (n : ℝ) * (k : ℝ) :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hmul
  have hint : (j₁.1 : ℤ) = (j₂.1 : ℤ) + n * (k : ℤ) := by exact_mod_cast hreal
  have hn0 : n = 0 := by nlinarith [j₁.2, j₂.2]
  subst hn0
  exact Fin.ext (by omega)

/-! ### 2. Witness and Atlas Independence (`isoOfCriticalAtlas`) -/

section WitnessIndependence

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [PreconnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

omit [T2Space X] [CompactSpace X] [PreconnectedSpace X] [IsManifold 𝓘(ℂ) 1 X] in
theorem IsRegularTraj.congr_witness {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {W₁ W₂ : StrebelWitness q P L} {V : Finset X} {a b : ℝ} {γ : ℝ → X}
    (hcrit : W₁.criticalSet = W₂.criticalSet) :
    IsRegularTraj W₁ V a b γ ↔ IsRegularTraj W₂ V a b γ := by
  simp only [isRegularTraj_iff, hcrit]

namespace CriticalAtlas

variable {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
  {hq : q.IsStrebelOn P L} {hP : 3 ≤ P.card}
  {W₁ W₂ : StrebelWitness q P L} {V : Finset X}
  (A₁ : CriticalAtlas hq hP W₁ V) (A₂ : CriticalAtlas hq hP W₂ V)

/-- Every dart `d₁` of `A₁` corresponds to a dart `d₂` of `A₂` with the same trajectory and
length. -/
theorem exists_dart_match (d₁ : A₁.Dart) :
    ∃ d₂ : A₂.Dart, A₂.dartLen d₂ = A₁.dartLen d₁ ∧
      Set.EqOn (A₂.dartTraj d₂) (A₁.dartTraj d₁) (Set.Ioo 0 (A₁.dartLen d₁)) := by
  have hcrit : W₁.criticalSet = W₂.criticalSet := W₁.criticalSet_eq hq hP W₂
  let d₁' : A₁.Dart := A₁.dartRev d₁
  have hlen' : A₁.dartLen d₁' = A₁.dartLen d₁ := A₁.dartLen_dartRev d₁
  have hγ₁ : IsRegularTraj W₁ V 0 (A₁.dartLen d₁) (A₁.dartTraj d₁') :=
    hlen' ▸ A₁.dartTraj_isRegularTraj d₁'
  have hγ₂ : IsRegularTraj W₂ V 0 (A₁.dartLen d₁) (A₁.dartTraj d₁') :=
    (IsRegularTraj.congr_witness hcrit).mp hγ₁
  have hmax₂ : ∀ T' > A₁.dartLen d₁, ∀ γ' : ℝ → X, IsRegularTraj W₂ V 0 T' γ' →
      Set.EqOn γ' (A₁.dartTraj d₁') (Set.Ioo 0 (A₁.dartLen d₁)) → False := by
    intro T' hT' γ' hγ' hEq'
    exact A₁.dartTraj_maximal d₁' T' (hlen'.symm ▸ hT') γ'
      ((IsRegularTraj.congr_witness hcrit).mpr hγ') (hlen'.symm ▸ hEq')
  obtain ⟨z', j', δ, hδ_pos, hδ_le, hterm⟩ := exists_terminal_ray_of_maximal hq A₂.hV_zero
    A₂.rOf A₂.eOf A₂.hr_pos A₂.he_max A₂.hz_src A₂.he_zero A₂.he_tgt A₂.he_poles A₂.he_verts
    A₂.he_coeff (A₁.dartLen_pos d₁) hγ₂ hmax₂
  let d₂ : A₂.Dart := ⟨z', j'⟩
  have hEq_ray : Set.EqOn (A₁.dartTraj d₁) (A₂.rayMap d₂) (Set.Ioo 0 δ) := by
    intro s hs
    have hs_len : s < A₁.dartLen d₁ := lt_of_lt_of_le hs.2 (le_trans hδ_le (min_le_left _ _))
    have hsub_mem : A₁.dartLen d₁ - s ∈ Set.Ioo 0 (A₁.dartLen d₁) :=
      ⟨sub_pos.mpr hs_len, sub_lt_self _ hs.1⟩
    have hrev := A₁.dartTraj_dartRev d₁ hsub_mem
    rw [sub_sub_cancel] at hrev
    exact hrev.symm.trans (hterm s hs)
  have hreg_d₁ : IsRegularTraj W₂ V 0 (A₁.dartLen d₁) (A₁.dartTraj d₁) :=
    (IsRegularTraj.congr_witness hcrit).mp (A₁.dartTraj_isRegularTraj d₁)
  obtain ⟨hle, hEq⟩ := A₂.dartTraj_unique hδ_pos
    (le_trans hδ_le (min_le_left _ _))
    (show δ ≤ A₂.rad d₂.1 by
      rw [A₂.rad_def]
      simpa [CriticalAtlas.deg_def, CriticalAtlas.ord_def, d₂] using
        le_trans hδ_le (min_le_right _ _))
    hreg_d₁ hEq_ray
  have hlen_eq : A₂.dartLen d₂ = A₁.dartLen d₁ := by
    by_contra hne
    have hlt : A₁.dartLen d₁ < A₂.dartLen d₂ := lt_of_le_of_ne hle (Ne.symm hne)
    exact A₁.dartTraj_maximal d₁ (A₂.dartLen d₂) hlt (A₂.dartTraj d₂)
      ((IsRegularTraj.congr_witness hcrit).mpr (A₂.dartTraj_isRegularTraj d₂)) hEq.symm
  exact ⟨d₂, hlen_eq, hEq.symm⟩

/-- Canonical dart bijection `A₁.Dart → A₂.Dart` matching trajectories on `(0, dartLen d₁)`. -/
def dartMap (d₁ : A₁.Dart) : A₂.Dart :=
  (A₁.exists_dart_match A₂ d₁).choose

@[simp]
theorem dartLen_dartMap (d₁ : A₁.Dart) :
    A₂.dartLen (A₁.dartMap A₂ d₁) = A₁.dartLen d₁ :=
  (A₁.exists_dart_match A₂ d₁).choose_spec.1

theorem dartTraj_dartMap (d₁ : A₁.Dart) :
    Set.EqOn (A₂.dartTraj (A₁.dartMap A₂ d₁)) (A₁.dartTraj d₁) (Set.Ioo 0 (A₁.dartLen d₁)) :=
  (A₁.exists_dart_match A₂ d₁).choose_spec.2

theorem dartMap_unique {d₁ : A₁.Dart} {d₂ : A₂.Dart}
    (hEq : Set.EqOn (A₂.dartTraj d₂) (A₁.dartTraj d₁)
      (Set.Ioo 0 (min (A₁.dartLen d₁) (A₂.dartLen d₂)))) :
    d₂ = A₁.dartMap A₂ d₁ := by
  let d₂' := A₁.dartMap A₂ d₁
  have hpos : 0 < min (min (A₁.dartLen d₁) (A₂.dartLen d₂))
      (min (A₂.rad d₂.1) (A₂.rad d₂'.1)) :=
    lt_min (lt_min (A₁.dartLen_pos d₁) (A₂.dartLen_pos d₂))
      (lt_min (A₂.rad_pos d₂.1) (A₂.rad_pos d₂'.1))
  refine A₂.dart_eq_of_rayMap_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhdsGT hpos] with t ht
  have ht_min : t ∈ Set.Ioo 0 (min (A₁.dartLen d₁) (A₂.dartLen d₂)) :=
    ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have ht_len₁ : t ∈ Set.Ioo 0 (A₁.dartLen d₁) :=
    ⟨ht.1, lt_of_lt_of_le ht_min.2 (min_le_left _ _)⟩
  have ht_r₂ : t ∈ Set.Ioo 0 (A₂.rad d₂.1) :=
    ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  have ht_r₂' : t ∈ Set.Ioo 0 (A₂.rad d₂'.1) :=
    ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  rw [← A₂.dartTraj_eqOn_rayMap d₂ ht_r₂, ← A₂.dartTraj_eqOn_rayMap d₂' ht_r₂',
    hEq ht_min, A₁.dartTraj_dartMap A₂ d₁ ht_len₁]

@[simp]
theorem dartMap_fst (d₁ : A₁.Dart) : (A₁.dartMap A₂ d₁).1 = d₁.1 := by
  have hev : A₂.dartTraj (A₁.dartMap A₂ d₁) =ᶠ[𝓝[>] 0] A₁.dartTraj d₁ := by
    filter_upwards [Ioo_mem_nhdsGT (A₁.dartLen_pos d₁)] with t ht
    exact A₁.dartTraj_dartMap A₂ d₁ ht
  exact Subtype.ext (tendsto_nhds_unique
    (A₂.dartTraj_tendsto_zero (A₁.dartMap A₂ d₁))
    ((A₁.dartTraj_tendsto_zero d₁).congr' hev.symm))

@[simp]
theorem dartMap_comp_symm (d₁ : A₁.Dart) : A₂.dartMap A₁ (A₁.dartMap A₂ d₁) = d₁ := by
  refine (A₂.dartMap_unique A₁ (d₁ := A₁.dartMap A₂ d₁) (d₂ := d₁) ?_).symm
  intro t ht
  have ht₁ : t ∈ Set.Ioo 0 (A₁.dartLen d₁) := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  exact (A₁.dartTraj_dartMap A₂ d₁ ht₁).symm

theorem dartMap_dartRev (d₁ : A₁.Dart) :
    A₁.dartMap A₂ (A₁.dartRev d₁) = A₂.dartRev (A₁.dartMap A₂ d₁) := by
  refine (A₁.dartMap_unique A₂ (d₁ := A₁.dartRev d₁)
    (d₂ := A₂.dartRev (A₁.dartMap A₂ d₁)) ?_).symm
  intro t ht
  have hlen : A₁.dartLen (A₁.dartRev d₁) = A₁.dartLen d₁ := A₁.dartLen_dartRev d₁
  have hlen₂ : A₂.dartLen (A₁.dartMap A₂ d₁) = A₁.dartLen d₁ := A₁.dartLen_dartMap A₂ d₁
  have ht₁ : t ∈ Set.Ioo 0 (A₁.dartLen d₁) :=
    ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) hlen.le)⟩
  have ht₂ : t ∈ Set.Ioo 0 (A₂.dartLen (A₁.dartMap A₂ d₁)) := hlen₂.symm ▸ ht₁
  have hsub₁ : A₁.dartLen d₁ - t ∈ Set.Ioo 0 (A₁.dartLen d₁) :=
    ⟨sub_pos.mpr ht₁.2, sub_lt_self _ ht₁.1⟩
  rw [A₂.dartTraj_dartRev (A₁.dartMap A₂ d₁) ht₂, hlen₂,
    A₁.dartTraj_dartMap A₂ d₁ hsub₁, A₁.dartTraj_dartRev d₁ ht₁]

theorem dartMap_rotPerm (d₁ : A₁.Dart) :
    A₁.dartMap A₂ (A₁.rotPerm d₁) = A₂.rotPerm (A₁.dartMap A₂ d₁) := by
  rcases d₁ with ⟨z, j⟩
  set k : ℕ := (q.order z.1).untop₀.toNat + 2
  have hk2 : 2 ≤ k := by omega
  have hk_pos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hdeg₁ : A₁.deg z = k := rfl
  have hdeg₂ : A₂.deg z = k := rfl
  let π : Fin k → Fin k := fun i ↦
    finCongr (congrArg A₂.deg (A₁.dartMap_fst A₂ ⟨z, i⟩)) (A₁.dartMap A₂ ⟨z, i⟩).2
  have hmap_eq : ∀ i : Fin k, A₁.dartMap A₂ ⟨z, i⟩ = ⟨z, π i⟩ := fun i ↦ by
    have hfst := A₁.dartMap_fst A₂ ⟨z, i⟩
    rcases h : A₁.dartMap A₂ ⟨z, i⟩ with ⟨z', j'⟩
    rw [h] at hfst
    dsimp only at hfst
    subst hfst
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    dsimp only [π]
    ext
    simp only [finCongr_apply, Fin.val_cast]
    exact (congrArg (fun d : A₂.Dart ↦ d.2.1) h).symm
  let g : ℂ → ℂ := (A₂.eOf z) ∘ (A₁.eOf z).symm
  have hg_zero : g 0 = 0 := by
    have h0 : (A₁.eOf z).symm 0 = z.1 := by
      rw [← A₁.he_zero z, (A₁.eOf z).left_inv (A₁.hz_src z)]
    simp [g, h0, A₂.he_zero z]
  have hg_an : AnalyticAt ℂ g 0 := by
    have htr := TauCeti.analyticAt_symm_trans (A₁.he_max z) (A₂.he_max z)
      (A₁.hz_src z) (A₂.hz_src z)
    rw [A₁.he_zero z] at htr
    exact htr
  have hg_deriv : HasDerivAt g (deriv g 0) 0 := hg_an.differentiableAt.hasDerivAt
  -- Along each outgoing ray `i`, `g (t * ω_i) = t * ω_{π i}` for small `t > 0`.
  have hray_rel : ∀ i : Fin k, deriv g 0 * rootOfUnity k i = rootOfUnity k (π i) := by
    intro i
    let ωi := rootOfUnity k i
    let ωπ := rootOfUnity k (π i)
    have hωi_ne : ωi ≠ 0 := rootOfUnity_ne_zero k i
    let R₀ : ℝ := min (A₁.rOf z) (A₂.rOf z)
    have hR₀ : 0 < R₀ := lt_min (A₁.hr_pos z) (A₂.hr_pos z)
    have hEv : ∀ᶠ t : ℝ in 𝓝[>] 0, g ((t : ℂ) * ωi) = (t : ℂ) * ωπ := by
      filter_upwards [Ioo_mem_nhdsGT hR₀] with t ht
      have ht_r₁ : t < A₁.rOf z := lt_of_lt_of_le ht.2 (min_le_left _ _)
      have ht_r₂ : t < A₂.rOf z := lt_of_lt_of_le ht.2 (min_le_right _ _)
      let s : ℝ := t ^ ((k : ℝ) / 2)
      have hs_pos : 0 < s := Real.rpow_pos_of_pos ht.1 _
      have hs_r₁ : s < A₁.rad z := by
        rw [A₁.rad_def]; exact Real.rpow_lt_rpow ht.1.le ht_r₁ (by positivity)
      have hs_r₂ : s < A₂.rad z := by
        rw [A₂.rad_def]; exact Real.rpow_lt_rpow ht.1.le ht_r₂ (by positivity)
      have hs_len₁ : s < A₁.dartLen ⟨z, i⟩ := lt_of_lt_of_le hs_r₁ (A₁.rad_le_dartLen ⟨z, i⟩)
      have hpow : s ^ ((2 : ℝ) / (k : ℝ)) = t := by
        dsimp only [s]
        rw [← Real.rpow_mul ht.1.le,
          show ((k : ℝ) / 2) * (2 / (k : ℝ)) = 1 by field_simp [hkR.ne'], Real.rpow_one]
      have hsc₁ : sectorCoord k i (s : ℂ) = (t : ℂ) * ωi := by
        rw [sectorCoord_ofReal_pos i hs_pos, hpow]; rfl
      have hsc₂ : sectorCoord k (π i) (s : ℂ) = (t : ℂ) * ωπ := by
        rw [sectorCoord_ofReal_pos (π i) hs_pos, hpow]; rfl
      have htraj := A₁.dartTraj_dartMap A₂ ⟨z, i⟩ ⟨hs_pos, hs_len₁⟩
      rw [hmap_eq i, A₂.dartTraj_eqOn_rayMap ⟨z, π i⟩ ⟨hs_pos, hs_r₂⟩,
        A₁.dartTraj_eqOn_rayMap ⟨z, i⟩ ⟨hs_pos, hs_r₁⟩,
        A₂.rayMap_def, A₁.rayMap_def] at htraj
      change (A₂.eOf z).symm (sectorCoord k (π i) (s : ℂ)) =
        (A₁.eOf z).symm (sectorCoord k i (s : ℂ)) at htraj
      rw [hsc₁, hsc₂] at htraj
      have hmem₂ : (t : ℂ) * ωπ ∈ (A₂.eOf z).target := by
        rw [A₂.he_tgt z, mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le]
        have hnorm : ‖ωπ‖ = 1 := by
          dsimp only [ωπ, rootOfUnity]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        rw [hnorm, mul_one]; exact ht_r₂
      dsimp only [g, Function.comp_apply]
      rw [← htraj, (A₂.eOf z).right_inv hmem₂]
    -- Compute `deriv g 0` via the slope along `t ↦ (t : ℂ) * ωi` as `t → 0⁺`.
    have hslope := hasDerivAt_iff_tendsto_slope.mp hg_deriv
    have hpath : Tendsto (fun t : ℝ ↦ (t : ℂ) * ωi) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * ωi) 0 :=
          Complex.continuous_ofReal.continuousAt.mul continuousAt_const
        simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)) hωi_ne
    have hlim₁ : Tendsto (fun t : ℝ ↦ ((t : ℂ) * ωi)⁻¹ * (g ((t : ℂ) * ωi) - g 0))
        (𝓝[>] 0) (𝓝 (deriv g 0)) :=
      (hslope.comp hpath).congr fun t ↦ by
        simp [Function.comp_apply, slope_def_field, div_eq_inv_mul]
    have hlim₂ : Tendsto (fun t : ℝ ↦ ((t : ℂ) * ωi)⁻¹ * (g ((t : ℂ) * ωi) - g 0))
        (𝓝[>] 0) (𝓝 (ωi⁻¹ * ωπ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hEv, self_mem_nhdsWithin] with t ht ht_pos
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht_pos)
      rw [ht, hg_zero, sub_zero, mul_inv, mul_comm (t : ℂ)⁻¹, ← mul_assoc,
        mul_assoc ωi⁻¹, inv_mul_cancel₀ htC, mul_one]
    have hdiv : deriv g 0 = ωi⁻¹ * ωπ := tendsto_nhds_unique hlim₁ hlim₂
    rw [hdiv, mul_comm ωi⁻¹, mul_assoc, inv_mul_cancel₀ hωi_ne, mul_one]
  -- Deduce `π (finRotate k j) = finRotate k (π j)`.
  have hπ_rot : π (finRotate k j) = finRotate k (π j) := by
    apply rootOfUnity_injective hk_pos
    calc rootOfUnity k (π (finRotate k j))
        = deriv g 0 * rootOfUnity k (finRotate k j) := (hray_rel (finRotate k j)).symm
      _ = deriv g 0 * (Complex.exp (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ)) *
            rootOfUnity k j) := by rw [rootOfUnity_finRotate hk2 j]
      _ = Complex.exp (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ)) *
            (deriv g 0 * rootOfUnity k j) := by ring
      _ = Complex.exp (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ)) *
            rootOfUnity k (π j) := by rw [hray_rel j]
      _ = rootOfUnity k (finRotate k (π j)) := (rootOfUnity_finRotate hk2 (π j)).symm
  calc A₁.dartMap A₂ (A₁.rotPerm ⟨z, j⟩)
      = A₁.dartMap A₂ ⟨z, finRotate k j⟩ := rfl
    _ = ⟨z, π (finRotate k j)⟩ := hmap_eq (finRotate k j)
    _ = ⟨z, finRotate k (π j)⟩ := by rw [hπ_rot]
    _ = A₂.rotPerm ⟨z, π j⟩ := rfl
    _ = A₂.rotPerm (A₁.dartMap A₂ ⟨z, j⟩) := by rw [hmap_eq j]

/-- Canonical ribbon-graph isomorphism `A₁.toRibbonGraph.Iso A₂.toRibbonGraph` between any two
critical atlases for the same Strebel differential `q` and marked vertex set `V`. -/
def isoOfCriticalAtlas : A₁.toRibbonGraph.Iso A₂.toRibbonGraph where
  dart :=
    { toFun := fun d ↦ A₂.toD (A₁.dartMap A₂ (A₁.ofD d))
      invFun := fun d ↦ A₁.toD (A₂.dartMap A₁ (A₂.ofD d))
      left_inv := fun d ↦ A₁.dartMap_comp_symm A₂ (A₁.ofD d)
      right_inv := fun d ↦ A₂.dartMap_comp_symm A₁ (A₂.ofD d) }
  map_rot := fun d ↦ A₁.dartMap_rotPerm A₂ (A₁.ofD d)
  map_edgeRev := fun d ↦ A₁.dartMap_dartRev A₂ (A₁.ofD d)

@[simp] theorem isoOfCriticalAtlas_dart (d : A₁.Dart) :
    (A₁.isoOfCriticalAtlas A₂).dart (A₁.toD d) = A₂.toD (A₁.dartMap A₂ d) := rfl

theorem isMetricIso_isoOfCriticalAtlas :
    PaperLib.RibbonGraph.Iso.IsMetricIso (A₁.isoOfCriticalAtlas A₂) A₁.edgeLen A₂.edgeLen := by
  rw [PaperLib.RibbonGraph.Iso.isMetricIso_iff]
  intro e
  obtain ⟨d, rfl⟩ := A₁.toRibbonGraph.edgeOf_surjective e
  rw [PaperLib.RibbonGraph.Iso.edgeEquiv_edgeOf]
  change A₂.edgeLen (A₂.toRibbonGraph.edgeOf (A₂.toD (A₁.dartMap A₂ (A₁.ofD d)))) =
    A₁.edgeLen (A₁.toRibbonGraph.edgeOf (A₁.toD (A₁.ofD d)))
  rw [A₂.edgeLen_edgeOf, A₁.edgeLen_edgeOf, A₁.dartLen_dartMap A₂ (A₁.ofD d)]

theorem areMetricIso_of_criticalAtlas :
    PaperLib.RibbonGraph.AreMetricIso A₁.toRibbonGraph A₁.edgeLen A₂.toRibbonGraph A₂.edgeLen :=
  (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mpr
    ⟨A₁.isoOfCriticalAtlas A₂, A₁.isMetricIso_isoOfCriticalAtlas A₂⟩

end CriticalAtlas

end WitnessIndependence

/-! ### 3. Meromorphic Equality Rigidity and Pole/Profile Congruence -/

section MeromorphicRigidity

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

omit [T2Space X] in
/-- Two Strebel quadratic differentials that are meromorphically equal have identical pole sets,
identical circumferences on all poles, and are pointwise equal everywhere on `X`. -/
theorem eq_of_isStrebelOn_of_meromorphicEq
    {q₁ q₂ : QuadraticDifferential X} {P₁ P₂ : Finset X} {L₁ L₂ : X → ℝ}
    (hq₁ : q₁.IsStrebelOn P₁ L₁) (hq₂ : q₂.IsStrebelOn P₂ L₂)
    (hm : q₁.MeromorphicEq q₂) :
    P₁ = P₂ ∧ (∀ p ∈ P₁, L₁ p = L₂ p) ∧ q₁ = q₂ := by
  have hP_eq : P₁ = P₂ := by
    apply Finset.coe_injective
    rw [← hq₁.poleSet_eq, ← hq₂.poleSet_eq]
    ext x; simp [hm.order_eq x]
  subst hP_eq
  have hL_eq : ∀ p ∈ P₁, L₁ p = L₂ p := by
    intro p hp
    have hres₁ := (hq₁.isStrebelRingPole hp).2.2.2
    have hres₂ := (hq₂.isStrebelRingPole hp).2.2.2
    rw [hm.quadResidue_eq p] at hres₁
    have hsq : ((L₁ p : ℂ) / (2 * Real.pi)) ^ 2 = ((L₂ p : ℂ) / (2 * Real.pi)) ^ 2 :=
      neg_inj.mp (hres₁.symm.trans hres₂)
    have hreal : (L₁ p / (2 * Real.pi)) ^ 2 = (L₂ p / (2 * Real.pi)) ^ 2 := by
      have hre := congrArg Complex.re hsq
      have hof : ∀ r : ℝ, (((r : ℂ) / (2 * Real.pi)) ^ 2).re = (r / (2 * Real.pi)) ^ 2 := by
        intro r
        have h1 : ((r : ℂ) / (2 * Real.pi)) ^ 2 = (((r / (2 * Real.pi)) ^ 2 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [h1, Complex.ofReal_re]
      rwa [hof, hof] at hre
    have hpos₁ : 0 < L₁ p / (2 * Real.pi) :=
      div_pos (hq₁.isStrebelRingPole hp).1 (by positivity)
    have hpos₂ : 0 < L₂ p / (2 * Real.pi) :=
      div_pos (hq₂.isStrebelRingPole hp).1 (by positivity)
    have hdiv : L₁ p / (2 * Real.pi) = L₂ p / (2 * Real.pi) := by nlinarith
    exact (div_left_inj₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp hdiv
  refine ⟨rfl, hL_eq, ?_⟩
  funext x
  by_cases hx : x ∈ P₁
  · rw [hq₁.apply_eq_zero hx, hq₂.apply_eq_zero hx]
  · let e := chartAt ℂ x
    have hx_src : x ∈ e.source := mem_chart_source ℂ x
    have hhol₁ : AnalyticAt ℂ (q₁.coeff e) (e x) :=
      (QuadraticDifferential.holomorphicAt_def q₁ x).mp (hq₁.holomorphicAt_of_notMem hx)
    have hhol₂ : AnalyticAt ℂ (q₂.coeff e) (e x) :=
      (QuadraticDifferential.holomorphicAt_def q₂ x).mp (hq₂.holomorphicAt_of_notMem hx)
    have hev_coeff : q₁.coeff e =ᶠ[𝓝[≠] (e x)] q₂.coeff e := by
      have hcont_symm : ContinuousAt e.symm (e x) :=
        e.continuousAt_symm (e.map_source hx_src)
      have htend : Tendsto e.symm (𝓝[≠] (e x)) (𝓝[≠] x) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto e.symm (𝓝 (e x)) (𝓝 (e.symm (e x))) := hcont_symm.tendsto
          rw [e.left_inv hx_src] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source hx_src)),
            self_mem_nhdsWithin] with w hw hne
          intro heq
          apply hne
          calc w = e (e.symm w) := (e.right_inv hw).symm
            _ = e x := congrArg e heq
      filter_upwards [htend.eventually (hm x),
        nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source hx_src))] with w hw _
      rw [QuadraticDifferential.coeff_def, QuadraticDifferential.coeff_def, hw]
    have htend0 : Tendsto (fun t : ℝ ↦ e x + (t : ℂ)) (𝓝[>] 0) (𝓝[≠] (e x)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun t : ℝ ↦ e x + (t : ℂ)) 0 :=
          continuousAt_const.add Complex.continuous_ofReal.continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp [Complex.ofReal_eq_zero.not.mpr (ne_of_gt ht)]
    have hne : (𝓝[≠] (e x)).NeBot := ((nhdsGT_neBot (0 : ℝ)).map _).mono htend0
    have hcoeff_eq : q₁.coeff e (e x) = q₂.coeff e (e x) :=
      tendsto_nhds_unique (hhol₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hhol₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_coeff.symm)
    have h1 := q₁.coeff_smul_mvfderiv_sq (chart_mem_maximalAtlas x) (e.map_source hx_src)
    have h2 := q₂.coeff_smul_mvfderiv_sq (chart_mem_maximalAtlas x) (e.map_source hx_src)
    rw [e.left_inv hx_src] at h1 h2
    rw [← h1, ← h2, hcoeff_eq]

/-- Reindex a `StrebelWitness` along an equality of pole sets and agreement of circumference
profiles on the poles. -/
def StrebelWitness.congr {q : QuadraticDifferential X} {P₁ P₂ : Finset X} {L₁ L₂ : X → ℝ}
    (W : StrebelWitness q P₁ L₁) (hP : P₁ = P₂) (hL : ∀ p ∈ P₁, L₁ p = L₂ p) :
    StrebelWitness q P₂ L₂ := by
  subst hP
  exact
    { U := W.U
      φ := W.φ
      ψ := W.ψ
      isOpen_U := W.isOpen_U
      mem_U := W.mem_U
      pairwise_disjoint := W.pairwise_disjoint
      dense_iUnion := W.dense_iUnion
      mapsTo_φ := W.mapsTo_φ
      mapsTo_ψ := W.mapsTo_ψ
      leftInvOn := W.leftInvOn
      rightInvOn := W.rightInvOn
      φ_zero := W.φ_zero
      mdiff_φ := W.mdiff_φ
      mdiff_ψ := W.mdiff_ψ
      coeff_pullback_φ := fun p z hz ↦ by
        rw [← hL p.1 p.2]; exact W.coeff_pullback_φ p z hz }

theorem CriticalAtlas.areMetricIso_of_isStrebelOn [CompactSpace X] [PreconnectedSpace X]
    {q : QuadraticDifferential X} {P₁ P₂ : Finset X} {L₁ L₂ : X → ℝ}
    {hq₁ : q.IsStrebelOn P₁ L₁} {hq₂ : q.IsStrebelOn P₂ L₂}
    {hP₁ : 3 ≤ P₁.card} {hP₂ : 3 ≤ P₂.card}
    {W₁ : StrebelWitness q P₁ L₁} {W₂ : StrebelWitness q P₂ L₂} {V : Finset X}
    (A₁ : CriticalAtlas hq₁ hP₁ W₁ V) (A₂ : CriticalAtlas hq₂ hP₂ W₂ V) :
    PaperLib.RibbonGraph.AreMetricIso A₁.toRibbonGraph A₁.edgeLen A₂.toRibbonGraph A₂.edgeLen := by
  obtain ⟨hP_eq, hL_eq, -⟩ :=
    eq_of_isStrebelOn_of_meromorphicEq hq₁ hq₂ (QuadraticDifferential.MeromorphicEq.refl q)
  subst hP_eq
  let W₂' : StrebelWitness q P₁ L₁ := W₂.congr rfl fun p hp ↦ (hL_eq p hp).symm
  let A₂' : CriticalAtlas hq₁ hP₁ W₂' V :=
    { hV_zero := A₂.hV_zero
      hV_crit := A₂.hV_crit
      rOf := A₂.rOf
      eOf := A₂.eOf
      hr_pos := A₂.hr_pos
      he_max := A₂.he_max
      hz_src := A₂.hz_src
      he_zero := A₂.he_zero
      he_tgt := A₂.he_tgt
      he_poles := A₂.he_poles
      he_verts := A₂.he_verts
      he_coeff := A₂.he_coeff }
  have h1 : PaperLib.RibbonGraph.AreMetricIso
      A₁.toRibbonGraph A₁.edgeLen A₂'.toRibbonGraph A₂'.edgeLen :=
    A₁.areMetricIso_of_criticalAtlas A₂'
  have hreg_eq : ∀ a b γ, IsRegularTraj W₂' V a b γ ↔ IsRegularTraj W₂ V a b γ := fun _ _ _ ↦ by
    simp only [isRegularTraj_iff]; rfl
  have hlen_eq : ∀ d : A₂'.Dart, A₂'.dartLen d = A₂.dartLen d := fun _ ↦ rfl
  have htraj_eq : ∀ d t, t ∈ Set.Ioo 0 (A₂'.dartLen d) → A₂'.dartTraj d t = A₂.dartTraj d t := by
    intro d t ht
    have hreg : IsRegularTraj W₂ V 0 (A₂'.dartLen d) (A₂'.dartTraj d) :=
      (hreg_eq _ _ _).mp (A₂'.dartTraj_isRegularTraj d)
    have hEq_ray : Set.EqOn (A₂'.dartTraj d) (A₂.rayMap d) (Set.Ioo 0 (A₂.rad d.1)) :=
      A₂'.dartTraj_eqOn_rayMap d
    exact (A₂.dartTraj_unique (A₂.rad_pos d.1) (A₂'.rad_le_dartLen d) (le_refl _)
      hreg hEq_ray).2 ht
  have hrev_eq : ∀ d : A₂'.Dart, A₂'.dartRev d = A₂.dartRev d := fun d ↦ by
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hterm₁⟩ := A₂'.dartTraj_terminal d
    obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hterm₂⟩ := A₂.dartTraj_terminal d
    refine A₂.dart_eq_of_rayMap_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁_pos hδ₂_pos)] with s hs
    have hs₁ : s ∈ Set.Ioo 0 δ₁ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have hs₂ : s ∈ Set.Ioo 0 δ₂ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
    have hsub : A₂'.dartLen d - s ∈ Set.Ioo 0 (A₂'.dartLen d) :=
      ⟨sub_pos.mpr (lt_of_lt_of_le hs₁.2 (le_trans hδ₁_le (min_le_left _ _))), sub_lt_self _ hs.1⟩
    calc A₂.rayMap (A₂'.dartRev d) s
        = A₂'.rayMap (A₂'.dartRev d) s := rfl
      _ = A₂'.dartTraj d (A₂'.dartLen d - s) := (hterm₁ s hs₁).symm
      _ = A₂.dartTraj d (A₂.dartLen d - s) := by
          rw [← hlen_eq d]; exact htraj_eq d _ hsub
      _ = A₂.rayMap (A₂.dartRev d) s := hterm₂ s hs₂
  let φ : A₂'.toRibbonGraph.Iso A₂.toRibbonGraph :=
    { dart := Equiv.refl _
      map_rot := fun _ ↦ rfl
      map_edgeRev := fun d ↦ hrev_eq (A₂'.ofD d) }
  have hφ_met : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₂'.edgeLen A₂.edgeLen := by
    rw [PaperLib.RibbonGraph.Iso.isMetricIso_iff]
    intro e
    obtain ⟨d, rfl⟩ := A₂'.toRibbonGraph.edgeOf_surjective e
    rw [PaperLib.RibbonGraph.Iso.edgeEquiv_edgeOf]
    exact (hlen_eq (A₂'.ofD d)).symm
  exact h1.trans ((PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mpr ⟨φ, hφ_met⟩)

end MeromorphicRigidity

/-! ### 4. Biholomorphic Pullback of Witnesses, Atlases, and Critical Graphs -/

section BiholomorphicPullback

variable {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- Composing a holomorphic chart on `X` with a biholomorphism `e : Y ≃ₘ^⊤ X` yields a chart in
`maximalAtlas 𝓘(ℂ) 1 Y`. -/
theorem diffeomorph_trans_mem_maximalAtlas [IsManifold 𝓘(ℂ) 1 Y]
    (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) {c : OpenPartialHomeomorph X ℂ}
    (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X) :
    e.toHomeomorph.toOpenPartialHomeomorph.trans c ∈ maximalAtlas 𝓘(ℂ) 1 Y := by
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have hes_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := e.symm.contMDiff.mdifferentiable (by simp)
  refine mem_maximalAtlas_one_of_mdifferentiableOn (fun y hy ↦ ?_) (fun w hw ↦ ?_)
  · have hy_c : e y ∈ c.source := hy.2
    exact ((mdifferentiableAt_of_mem_maximalAtlas hc hy_c).comp y (he_md y)).mdifferentiableWithinAt
  · have hw_c : w ∈ c.target := hw.1
    exact ((hes_md (c.symm w)).comp w
      (mdifferentiableAt_symm_of_mem_maximalAtlas hc hw_c)).mdifferentiableWithinAt

/-- Coefficient of `q.pullback e` in the pulled-back chart `e.trans c` equals `q.coeff c`. -/
theorem coeff_pullback_diffeomorph_trans
    (q : QuadraticDifferential X) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
    {c : OpenPartialHomeomorph X ℂ} (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {w : ℂ} (hw : w ∈ c.target) :
    (q.pullback e).coeff (e.toHomeomorph.toOpenPartialHomeomorph.trans c) w = q.coeff c w := by
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have hes_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := e.symm.contMDiff.mdifferentiable (by simp)
  have hc_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm w :=
    mdifferentiableAt_symm_of_mem_maximalAtlas hc hw
  have hcomp_at : ((q.pullback e).pullback (fun u ↦ e.symm (c.symm u))) w =
      (q.pullback c.symm) w := by
    have h1 := (q.pullback_comp_apply (φ := fun u ↦ e.symm (c.symm u)) (ψ := e)
      ((hes_md (c.symm w)).comp w hc_md) (he_md _)).symm
    rwa [show e ∘ (fun u ↦ e.symm (c.symm u)) = c.symm from
      funext fun u ↦ e.apply_symm_apply _] at h1
  rw [QuadraticDifferential.coeff_def, QuadraticDifferential.coeff_def]
  exact congrArg
    (fun B ↦ B ((NormedSpace.fromTangentSpace w).symm 1)
      ((NormedSpace.fromTangentSpace w).symm 1)) hcomp_at

/-- Order of `q.pullback e` at `y` equals `q.order (e y)` for any biholomorphism `e`. -/
theorem order_pullback_diffeomorph [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y]
    [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) {q : QuadraticDifferential X} {y : Y}
    (hq : q.MeromorphicAt (e y)) :
    (q.pullback e).order y = q.order (e y) := by
  have he_md : ∀ᶠ u in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e u :=
    Eventually.of_forall fun u ↦ e.contMDiff.mdifferentiable (by simp) u
  have hord := QuadraticDifferential.order_pullback hq he_md
    (QuadraticDifferential.not_eventuallyConst_diffeomorph e y)
  rw [QuadraticDifferential.localMultiplicity_diffeomorph e y] at hord
  simpa using hord

/-- Pull back a `StrebelWitness` along a biholomorphism `e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X`. -/
def StrebelWitness.pullback {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (W : StrebelWitness q P L) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    StrebelWitness (q.pullback e) (P.map e.symm.toEquiv.toEmbedding) (L ∘ e) :=
  let idx : (P.map e.symm.toEquiv.toEmbedding) → P := fun p ↦
    ⟨e p.1, by
      obtain ⟨x, hxP, hxp⟩ := Finset.mem_map.mp p.2
      rwa [show e p.1 = x by rw [← hxp]; simp]⟩
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have hes_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := e.symm.contMDiff.mdifferentiable (by simp)
  { U := fun p ↦ e ⁻¹' W.U (idx p)
    φ := fun p z ↦ e.symm (W.φ (idx p) z)
    ψ := fun p y ↦ W.ψ (idx p) (e y)
    isOpen_U := fun p ↦ (W.isOpen_U (idx p)).preimage e.continuous
    mem_U := fun p ↦ W.mem_U (idx p)
    pairwise_disjoint := fun _ _ hne ↦
      (W.pairwise_disjoint fun h ↦
        hne (Subtype.ext (e.injective (congrArg Subtype.val h)))).preimage e
    dense_iUnion := by
      have hunion : (⋃ p : P.map e.symm.toEquiv.toEmbedding, e ⁻¹' W.U (idx p)) =
          e ⁻¹' (⋃ q : P, W.U q) := by
        ext y; simp only [mem_iUnion, mem_preimage]
        exact ⟨fun ⟨p, hp⟩ ↦ ⟨idx p, hp⟩, fun ⟨q, hqU⟩ ↦
          ⟨⟨e.symm q.1, Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩⟩, by
            rwa [show idx ⟨e.symm q.1, Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩⟩ = q from
              Subtype.ext (e.apply_symm_apply q.1)]⟩⟩
      rw [hunion]; exact W.dense_iUnion.preimage e.toHomeomorph.isOpenMap
    mapsTo_φ := fun p _ hz ↦ by
      simp only [mem_preimage, e.apply_symm_apply]; exact W.mapsTo_φ (idx p) hz
    mapsTo_ψ := fun p _ hy ↦ W.mapsTo_ψ (idx p) hy
    leftInvOn := fun p _ hz ↦ by
      simp only [e.apply_symm_apply]; exact W.leftInvOn (idx p) hz
    rightInvOn := fun p _ hy ↦ by
      simp only [W.rightInvOn (idx p) hy, e.symm_apply_apply]
    φ_zero := fun p ↦ by simp only [W.φ_zero (idx p), idx, e.symm_apply_apply]
    mdiff_φ := fun p ↦ hes_md.comp_mdifferentiableOn (W.mdiff_φ (idx p))
    mdiff_ψ := fun p ↦ (W.mdiff_ψ (idx p)).comp he_md.mdifferentiableOn (fun _ hy ↦ hy)
    coeff_pullback_φ := fun p z hz ↦ by
      have hcomp_at : ((q.pullback e).pullback (fun w ↦ e.symm (W.φ (idx p) w))) z =
          (q.pullback (W.φ (idx p))) z := by
        have h1 := (q.pullback_comp_apply (φ := fun w ↦ e.symm (W.φ (idx p) w)) (ψ := e)
          ((hes_md _).comp z
            ((W.mdiff_φ (idx p)).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hz.1)))
          (he_md _)).symm
        rwa [show e ∘ (fun w ↦ e.symm (W.φ (idx p) w)) = W.φ (idx p) from
          funext fun w ↦ e.apply_symm_apply _] at h1
      rw [show (L ∘ e) p.1 = L (idx p).1 from rfl, ← W.coeff_pullback_φ (idx p) z hz,
        QuadraticDifferential.coeff_def, QuadraticDifferential.coeff_def,
        OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq, hcomp_at] }

theorem StrebelWitness.criticalSet_pullback {q : QuadraticDifferential X} {P : Finset X}
    {L : X → ℝ} (W : StrebelWitness q P L) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    (W.pullback e).criticalSet = e ⁻¹' W.criticalSet := by
  ext y
  simp only [StrebelWitness.mem_criticalSet_iff, mem_preimage, StrebelWitness.pullback]
  constructor
  · intro hy p hp
    exact hy ⟨e.symm p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩ (by
      simpa [e.apply_symm_apply] using hp)
  · intro hy p
    exact hy ⟨e p.1, by
      obtain ⟨x, hxP, hxp⟩ := Finset.mem_map.mp p.2
      rwa [show e p.1 = x by rw [← hxp]; simp]⟩

theorem isRegularTraj_pullback_iff [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (W : StrebelWitness q P L) (V : Finset X) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
    {a b : ℝ} {γ : ℝ → Y} :
    IsRegularTraj (W.pullback e) (V.map e.symm.toEquiv.toEmbedding) a b γ ↔
      IsRegularTraj W V a b (e ∘ γ) := by
  constructor
  · intro hγ t ht
    obtain ⟨hc, hv, r, c, hr, hmax, hsrc, hc0, htgt, hpol, hcoeff, hloc⟩ := hγ t ht
    have hc' : (e ∘ γ) t ∈ W.criticalSet := by
      change γ t ∈ e ⁻¹' W.criticalSet; rwa [← W.criticalSet_pullback e]
    refine ⟨hc', fun hmem ↦ hv (Finset.mem_map.mpr ⟨e (γ t), hmem, by simp⟩),
      r, e.symm.toHomeomorph.toOpenPartialHomeomorph.trans c, hr,
      diffeomorph_trans_mem_maximalAtlas e.symm hmax,
      ⟨trivial, by simpa using hsrc⟩, by simpa using hc0, ?_, ?_, ?_, ?_⟩
    · ext w; simp [htgt]
    · intro x hx hp
      exact hpol hx.2 (Finset.mem_map.mpr ⟨x, hp, rfl⟩)
    · intro w hw
      have hw_t : w ∈ c.target := htgt.symm ▸ hw
      have h1 := coeff_pullback_diffeomorph_trans (q.pullback e) e.symm hmax hw_t
      have hpb : (q.pullback e).pullback e.symm = q := by
        funext x
        have hcomp := q.pullback_comp_apply (φ := e.symm) (ψ := e)
          (e.symm.contMDiff.mdifferentiable (by simp) x)
          (e.contMDiff.mdifferentiable (by simp) (e.symm x))
        rw [show e ∘ e.symm = id from funext e.apply_symm_apply] at hcomp
        simpa [QuadraticDifferential.pullback_id] using hcomp.symm
      rw [hpb] at h1
      rw [h1, hcoeff w hw]
    · intro s hs hts
      change e (γ (t + s)) = e (c.symm (s : ℂ))
      exact congrArg e (hloc s hs hts)
  · intro hγ t ht
    obtain ⟨hc, hv, r, c, hr, hmax, hsrc, hc0, htgt, hpol, hcoeff, hloc⟩ := hγ t ht
    have hc' : γ t ∈ (W.pullback e).criticalSet := by
      rw [W.criticalSet_pullback e]; exact hc
    refine ⟨hc', fun hmem ↦ by
        obtain ⟨x, hxV, hxy⟩ := Finset.mem_map.mp hmem
        apply hv; change e (γ t) ∈ V
        rwa [show e (γ t) = x by rw [← hxy]; simp],
      r, e.toHomeomorph.toOpenPartialHomeomorph.trans c, hr,
      diffeomorph_trans_mem_maximalAtlas e hmax,
      ⟨trivial, hsrc⟩, hc0, ?_, ?_, ?_, ?_⟩
    · ext w; simp [htgt]
    · intro y hy hp
      obtain ⟨x, hxP, hxy⟩ := Finset.mem_map.mp hp
      apply hpol hy.2
      change e y ∈ (P : Set X)
      rwa [show e y = x by rw [← hxy]; simp]
    · intro w hw
      rw [coeff_pullback_diffeomorph_trans q e hmax (htgt.symm ▸ hw), hcoeff w hw]
    · intro s hs hts
      exact e.injective (by
        have h1 := hloc s hs hts
        simpa [e.apply_symm_apply] using h1)

/-- Pull back a `CriticalAtlas` along a biholomorphism `e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X`. -/
def CriticalAtlas.pullback [CompactSpace X] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace Y] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y]
    [IsManifold 𝓘(ℂ) 1 Y]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {hq : q.IsStrebelOn P L} {hP : 3 ≤ P.card}
    {W : StrebelWitness q P L} {V : Finset X}
    (A : CriticalAtlas hq hP W V) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    CriticalAtlas (hq.pullback_diffeomorph e) (by simpa using hP)
      (W.pullback e) (V.map e.symm.toEquiv.toEmbedding) :=
  let vIdx : (V.map e.symm.toEquiv.toEmbedding) → V := fun z ↦
    ⟨e z.1, by
      obtain ⟨x, hxV, hxz⟩ := Finset.mem_map.mp z.2
      rwa [show e z.1 = x by rw [← hxz]; simp]⟩
  { hV_zero := Finset.subset_iff.mpr fun y hy ↦ by
      have hq' := hq.pullback_diffeomorph e
      have hord := (QuadraticDifferential.mem_zeroFinset_iff hq'.meromorphicAt
        hq'.order_ne_top).mp hy
      rw [order_pullback_diffeomorph e (hq.meromorphicAt (e y))] at hord
      have hey_zero : e y ∈ q.zeroFinset :=
        (QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top).mpr hord
      exact Finset.mem_map.mpr ⟨e y, A.hV_zero hey_zero, by simp⟩
    hV_crit := fun y hy ↦ by
      rw [W.criticalSet_pullback e, mem_preimage]
      obtain ⟨x, hxV, hxy⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      have heq : e y = x := by rw [← hxy]; simp
      exact heq ▸ A.hV_crit hxV
    rOf := fun z ↦ A.rOf (vIdx z)
    eOf := fun z ↦ e.toHomeomorph.toOpenPartialHomeomorph.trans (A.eOf (vIdx z))
    hr_pos := fun z ↦ A.hr_pos (vIdx z)
    he_max := fun z ↦ diffeomorph_trans_mem_maximalAtlas e (A.he_max (vIdx z))
    hz_src := fun z ↦ ⟨trivial, A.hz_src (vIdx z)⟩
    he_zero := fun z ↦ A.he_zero (vIdx z)
    he_tgt := fun z ↦ by
      ext w; simp [A.he_tgt (vIdx z)]
    he_poles := fun z y hy hp ↦ by
      obtain ⟨x, hxP, hxy⟩ := Finset.mem_map.mp hp
      apply A.he_poles (vIdx z) hy.2
      change e y ∈ (P : Set X)
      rwa [show e y = x by rw [← hxy]; simp]
    he_verts := fun z ↦ by
      ext y; constructor
      · rintro ⟨hy_e, hy_V⟩
        obtain ⟨x, hxV, hxy⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy_V)
        have hex : e y = x := by rw [← hxy]; simp
        have hmem : e y ∈ (A.eOf (vIdx z)).source ∩ (V : Set X) := ⟨hy_e.2, hex ▸ hxV⟩
        rw [A.he_verts (vIdx z), mem_singleton_iff] at hmem
        exact e.injective hmem
      · rintro rfl
        exact ⟨⟨trivial, A.hz_src (vIdx z)⟩, z.2⟩
    he_coeff := fun z w hw ↦ by
      rw [coeff_pullback_diffeomorph_trans q e (A.he_max (vIdx z))
          ((A.he_tgt (vIdx z)).symm ▸ hw),
        order_pullback_diffeomorph e (hq.meromorphicAt (e z.1))]
      exact A.he_coeff (vIdx z) w hw }

/-- Canonical ribbon-graph isomorphism `(A.pullback e).toRibbonGraph.Iso A.toRibbonGraph`. -/
def CriticalAtlas.isoOfPullback [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X]
    [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X]
    [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y]
    [IsManifold 𝓘(ℂ) 1 Y] [PreconnectedSpace Y]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {hq : q.IsStrebelOn P L} {hP : 3 ≤ P.card}
    {W : StrebelWitness q P L} {V : Finset X}
    (A : CriticalAtlas hq hP W V) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    (A.pullback e).toRibbonGraph.Iso A.toRibbonGraph := by
  let A' := A.pullback e
  let vEquiv : (V.map e.symm.toEquiv.toEmbedding) ≃ V :=
    { toFun := fun z ↦ ⟨e z.1, by
        obtain ⟨x, hxV, hxz⟩ := Finset.mem_map.mp z.2
        rwa [show e z.1 = x by rw [← hxz]; simp]⟩
      invFun := fun z ↦ ⟨e.symm z.1, Finset.mem_map.mpr ⟨z.1, z.2, rfl⟩⟩
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.1) }
  have hdeg : ∀ z' : (V.map e.symm.toEquiv.toEmbedding),
      A'.deg z' = A.deg (vEquiv z') := fun z' ↦ by
    simp only [CriticalAtlas.deg_def, CriticalAtlas.ord_def]
    rw [order_pullback_diffeomorph e (hq.meromorphicAt (e z'.1))]; rfl
  let dEquiv : A'.Dart ≃ A.Dart :=
    Equiv.sigmaCongr vEquiv (fun z' ↦ finCongr (hdeg z'))
  have hrad : ∀ z', A'.rad z' = A.rad (vEquiv z') := fun z' ↦ by
    rw [A'.rad_def, A.rad_def, hdeg z']; rfl
  have hsec : ∀ {m n : ℕ} (h : m = n) (i : Fin m) (w : ℂ),
      sectorCoord m i w = sectorCoord n (finCongr h i) w := by
    intro m n h i w; subst h; rfl
  have hray : ∀ (d' : A'.Dart) (t : ℝ), e (A'.rayMap d' t) = A.rayMap (dEquiv d') t := by
    rintro ⟨z', j'⟩ t
    change e (e.symm ((A.eOf (vEquiv z')).symm (sectorCoord (A'.deg z') j' (t : ℂ)))) =
      (A.eOf (vEquiv z')).symm (sectorCoord (A.deg (vEquiv z')) (finCongr (hdeg z') j') (t : ℂ))
    rw [e.apply_symm_apply]
    congr 1
    exact hsec (hdeg z') j' (t : ℂ)
  have hgood : ∀ d' : A'.Dart, A'.GoodSet d' = A.GoodSet (dEquiv d') := fun d' ↦ by
    ext b; constructor
    · rintro ⟨hb, γ, hγ, hEq⟩
      refine ⟨hrad d'.1 ▸ hb, e ∘ γ, (isRegularTraj_pullback_iff W V e).mp hγ, fun t ht ↦ ?_⟩
      change e (γ t) = A.rayMap (dEquiv d') t
      rw [hEq (hrad d'.1 ▸ ht), hray d' t]
    · rintro ⟨hb, γ, hγ, hEq⟩
      refine ⟨(hrad d'.1).symm ▸ hb, e.symm ∘ γ,
        (isRegularTraj_pullback_iff W V e).mpr (by
          simpa [Function.comp_def, e.apply_symm_apply] using hγ), fun t ht ↦ ?_⟩
      apply e.injective
      change e (e.symm (γ t)) = e (A'.rayMap d' t)
      rw [e.apply_symm_apply, hray d' t, hEq (hrad d'.1 ▸ ht)]
  have hlen : ∀ d' : A'.Dart, A'.dartLen d' = A.dartLen (dEquiv d') := fun d' ↦ by
    change sSup (A'.GoodSet d') = sSup (A.GoodSet (dEquiv d'))
    rw [hgood d']
  have htraj : ∀ (d' : A'.Dart) (t : ℝ), t ∈ Set.Ioo 0 (A'.dartLen d') →
      e (A'.dartTraj d' t) = A.dartTraj (dEquiv d') t := by
    intro d' t ht
    have hreg : IsRegularTraj W V 0 (A'.dartLen d') (e ∘ A'.dartTraj d') :=
      (isRegularTraj_pullback_iff W V e).mp (A'.dartTraj_isRegularTraj d')
    have hEq_ray : Set.EqOn (e ∘ A'.dartTraj d') (A.rayMap (dEquiv d'))
        (Set.Ioo 0 (A.rad (dEquiv d').1)) := fun s hs ↦ by
      change e (A'.dartTraj d' s) = A.rayMap (dEquiv d') s
      rw [A'.dartTraj_eqOn_rayMap d' (hrad d'.1 ▸ hs), hray d' s]
    exact (A.dartTraj_unique (A.rad_pos (dEquiv d').1)
      (hrad d'.1 ▸ A'.rad_le_dartLen d') (le_refl _) hreg hEq_ray).2 ht
  have hfinRot : ∀ {m n : ℕ} (h : m = n) (i : Fin m),
      finCongr h (finRotate m i) = finRotate n (finCongr h i) := by
    intro m n h i; subst h; rfl
  have hrot : ∀ d' : A'.Dart, dEquiv (A'.rotPerm d') = A.rotPerm (dEquiv d') := by
    rintro ⟨z', j'⟩
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    exact hfinRot (hdeg z') j'
  have hrev : ∀ d' : A'.Dart, dEquiv (A'.dartRev d') = A.dartRev (dEquiv d') := fun d' ↦ by
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hterm₁⟩ := A'.dartTraj_terminal d'
    obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hterm₂⟩ := A.dartTraj_terminal (dEquiv d')
    refine A.dart_eq_of_rayMap_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁_pos hδ₂_pos)] with s hs
    have hs₁ : s ∈ Set.Ioo 0 δ₁ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have hs₂ : s ∈ Set.Ioo 0 δ₂ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
    have hsub : A'.dartLen d' - s ∈ Set.Ioo 0 (A'.dartLen d') :=
      ⟨sub_pos.mpr (lt_of_lt_of_le hs₁.2 (le_trans hδ₁_le (min_le_left _ _))), sub_lt_self _ hs.1⟩
    calc A.rayMap (dEquiv (A'.dartRev d')) s
        = e (A'.rayMap (A'.dartRev d') s) := (hray _ s).symm
      _ = e (A'.dartTraj d' (A'.dartLen d' - s)) := congrArg e (hterm₁ s hs₁).symm
      _ = A.dartTraj (dEquiv d') (A.dartLen (dEquiv d') - s) := by
          rw [← hlen d']; exact htraj d' _ hsub
      _ = A.rayMap (A.dartRev (dEquiv d')) s := hterm₂ s hs₂
  exact
    { dart := dEquiv
      map_rot := fun d ↦ hrot (A'.ofD d)
      map_edgeRev := fun d ↦ hrev (A'.ofD d) }

theorem CriticalAtlas.isMetricIso_isoOfPullback [T2Space X] [CompactSpace X]
    [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X] [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X]
    [T2Space Y] [CompactSpace Y]
    [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y] [IsManifold 𝓘(ℂ) 1 Y] [PreconnectedSpace Y]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {hq : q.IsStrebelOn P L} {hP : 3 ≤ P.card}
    {W : StrebelWitness q P L} {V : Finset X}
    (A : CriticalAtlas hq hP W V) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    PaperLib.RibbonGraph.Iso.IsMetricIso
      (A.isoOfPullback e) (A.pullback e).edgeLen A.edgeLen := by
  rw [PaperLib.RibbonGraph.Iso.isMetricIso_iff]
  intro ed
  let A' := A.pullback e
  obtain ⟨d, rfl⟩ := A'.toRibbonGraph.edgeOf_surjective ed
  rw [PaperLib.RibbonGraph.Iso.edgeEquiv_edgeOf]
  let d' : A'.Dart := A'.ofD d
  let d₂ : A.Dart := A.ofD ((A.isoOfPullback e).dart d)
  change A.edgeLen (A.toRibbonGraph.edgeOf (A.toD d₂)) =
    A'.edgeLen (A'.toRibbonGraph.edgeOf (A'.toD d'))
  rw [A.edgeLen_edgeOf, A'.edgeLen_edgeOf]
  have hrad : A'.rad d'.1 = A.rad d₂.1 := by
    rw [A'.rad_def, A.rad_def]
    have hdeg : A'.deg d'.1 = A.deg d₂.1 := by
      simp only [CriticalAtlas.deg_def, CriticalAtlas.ord_def]
      rw [order_pullback_diffeomorph e (hq.meromorphicAt (e d'.1.1))]; rfl
    rw [hdeg]; rfl
  have hray : ∀ t : ℝ, e (A'.rayMap d' t) = A.rayMap d₂ t := fun t ↦ by
    change e (e.symm ((A.eOf d₂.1).symm (sectorCoord (A'.deg d'.1) d'.2 (t : ℂ)))) =
      (A.eOf d₂.1).symm (sectorCoord (A.deg d₂.1) d₂.2 (t : ℂ))
    rw [e.apply_symm_apply]
    congr 1
    have hdeg : A'.deg d'.1 = A.deg d₂.1 := by
      simp only [CriticalAtlas.deg_def, CriticalAtlas.ord_def]
      rw [order_pullback_diffeomorph e (hq.meromorphicAt (e d'.1.1))]; rfl
    have hsec : ∀ {m n : ℕ} (h : m = n) (i : Fin m) (w : ℂ),
        sectorCoord m i w = sectorCoord n (finCongr h i) w := by
      intro m n h i w; subst h; rfl
    exact hsec hdeg d'.2 (t : ℂ)
  have hgood : A'.GoodSet d' = A.GoodSet d₂ := by
    ext b; constructor
    · rintro ⟨hb, γ, hγ, hEq⟩
      refine ⟨hrad ▸ hb, e ∘ γ, (isRegularTraj_pullback_iff W V e).mp hγ, fun t ht ↦ ?_⟩
      change e (γ t) = A.rayMap d₂ t
      rw [hEq (hrad ▸ ht), hray t]
    · rintro ⟨hb, γ, hγ, hEq⟩
      refine ⟨hrad.symm ▸ hb, e.symm ∘ γ,
        (isRegularTraj_pullback_iff W V e).mpr (by
          simpa [Function.comp_def, e.apply_symm_apply] using hγ), fun t ht ↦ ?_⟩
      apply e.injective
      change e (e.symm (γ t)) = e (A'.rayMap d' t)
      rw [e.apply_symm_apply, hray t, hEq (hrad ▸ ht)]
  change sSup (A.GoodSet d₂) = sSup (A'.GoodSet d')
  rw [hgood]

theorem CriticalAtlas.areMetricIso_pullback [T2Space X] [CompactSpace X]
    [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X] [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X]
    [T2Space Y] [CompactSpace Y]
    [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y] [IsManifold 𝓘(ℂ) 1 Y] [PreconnectedSpace Y]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {hq : q.IsStrebelOn P L} {hP : 3 ≤ P.card}
    {W : StrebelWitness q P L} {V : Finset X}
    (A : CriticalAtlas hq hP W V) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
    {P' : Finset Y} {L' : Y → ℝ}
    {hq' : (q.pullback e).IsStrebelOn P' L'} {hP' : 3 ≤ P'.card}
    {W' : StrebelWitness (q.pullback e) P' L'}
    (A' : CriticalAtlas hq' hP' W' (V.map e.symm.toEquiv.toEmbedding)) :
    PaperLib.RibbonGraph.AreMetricIso A'.toRibbonGraph A'.edgeLen A.toRibbonGraph A.edgeLen :=
  (A'.areMetricIso_of_isStrebelOn (A.pullback e)).trans
    ((PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mpr
      ⟨A.isoOfPullback e, A.isMetricIso_isoOfPullback e⟩)

end BiholomorphicPullback

end TauCeti.RiemannSurface
