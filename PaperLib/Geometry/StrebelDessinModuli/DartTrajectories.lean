module

public import PaperLib.Geometry.StrebelDessinModuli.TrajectoryTermination
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Maximal Dart Trajectories and Edge Reversal for Strebel Differentials

Given a Strebel quadratic differential `q` with `≥ 3` poles on a compact connected Hausdorff
Riemann surface `X`, a Strebel witness `W`, and a finite marked set `V ⊆ W.criticalSet` containing
`q.zeroFinset`, a `CriticalAtlas` equips each vertex `z ∈ V` with a local flat chart `eOf z`
isolating `z` from `P` and `V \ {z}`.

For each outgoing dart `d = (z, j)` (`j : Fin (ord z + 2)`), we construct:
* The left-sector pole `A.pSec d : P` and unit boundary phase `A.CSec d : ℂ`,
* The maximal unit-speed regular critical trajectory `A.dartTraj d : ℝ → X` on `(0, A.dartLen d)`
  with `0 < A.dartLen d ≤ L (A.pSec d)`,
* The fixed-point-free reversal involution `A.dartRev : A.Dart → A.Dart` (`dartLen_dartRev`,
  `dartTraj_dartRev`, `dartRev_dartRev`, `dartRev_ne`),
* The face-step monodromy identities `pSec_faceStep` and `CSec_faceStep`,
* Disjointness of distinct edges (`dartTraj_eq_iff`) and coverage of `W.criticalSet \ V`
  (`exists_dartTraj_of_mem_criticalSet`).

## Main declarations

* `TauCeti.RiemannSurface.CriticalAtlas` and `TauCeti.RiemannSurface.CriticalAtlas.nonempty`.
* `TauCeti.RiemannSurface.CriticalAtlas.Dart`, `rotPerm`, `dartLen`, `dartTraj`, `dartRev`,
  `faceStep`, `pSec`, `CSec`.
* `TauCeti.RiemannSurface.CriticalAtlas.pSec_faceStep`, `CSec_faceStep`, `dartTraj_eq_iff`,
  `exists_dartTraj_of_mem_criticalSet`.
-/

@[expose] public noncomputable section

open Filter IsManifold Set Topology Metric
open scoped Manifold

namespace TauCeti.RiemannSurface

section CriticalAtlasDefs

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- A finite vertex atlas for a Strebel differential `q` with `≥ 3` poles, witness `W`, and marked
vertex set `V` (`q.zeroFinset ⊆ V`, `(V : Set X) ⊆ W.criticalSet`), assigning to each `z ∈ V` a
centered flat chart `eOf z` whose source avoids `P` and intersects `V` solely at `z`. -/
structure CriticalAtlas {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (hP : 3 ≤ P.card) (W : StrebelWitness q P L) (V : Finset X) where
  /-- Every zero of `q` is included in `V`. -/
  hV_zero : q.zeroFinset ⊆ V
  /-- Every marked vertex lies in the critical set `W.criticalSet`. -/
  hV_crit : (V : Set X) ⊆ W.criticalSet
  /-- Radius of the flat-chart ball at each vertex `z ∈ V`. -/
  rOf : V → ℝ
  /-- Local holomorphic flat chart at each vertex `z ∈ V`. -/
  eOf : V → OpenPartialHomeomorph X ℂ
  /-- Positivity of chart radii. -/
  hr_pos : ∀ z : V, 0 < rOf z
  /-- Charts belong to the holomorphic maximal atlas of `X`. -/
  he_max : ∀ z : V, eOf z ∈ maximalAtlas 𝓘(ℂ) 1 X
  /-- Each vertex lies in its chart source. -/
  hz_src : ∀ z : V, z.1 ∈ (eOf z).source
  /-- Each chart maps its vertex to `0`. -/
  he_zero : ∀ z : V, eOf z z.1 = 0
  /-- Each chart target is the open ball `Metric.ball 0 (rOf z)`. -/
  he_tgt : ∀ z : V, (eOf z).target = Metric.ball 0 (rOf z)
  /-- Chart sources avoid all poles `P`. -/
  he_poles : ∀ z : V, (eOf z).source ⊆ (P : Set X)ᶜ
  /-- Each chart source intersects `V` only at its center vertex. -/
  he_verts : ∀ z : V, (eOf z).source ∩ (V : Set X) = {z.1}
  /-- In each vertex chart, `q` has the canonical flat form `((k / 2)^2) * w^m dw^2`. -/
  he_coeff : ∀ z : V, ∀ w ∈ Metric.ball (0 : ℂ) (rOf z),
    q.coeff (eOf z) w =
      (((((q.order z.1).untop₀.toNat + 2 : ℕ) : ℂ) / 2) ^ 2) *
        w ^ ((q.order z.1).untop₀.toNat)

/-- Every marked vertex set `V ⊆ W.criticalSet` containing `q.zeroFinset` admits a
`CriticalAtlas`. -/
theorem CriticalAtlas.nonempty {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (hP : 3 ≤ P.card) (W : StrebelWitness q P L) {V : Finset X}
    (hV_zero : q.zeroFinset ⊆ V) (hV_crit : (V : Set X) ⊆ W.criticalSet) :
    Nonempty (CriticalAtlas hq hP W V) := by
  classical
  have hex : ∀ z : V, ∃ (r : ℝ) (e : OpenPartialHomeomorph X ℂ),
      0 < r ∧ e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ z.1 ∈ e.source ∧ e z.1 = 0 ∧
      e.target = Metric.ball 0 r ∧ e.source ⊆ (P : Set X)ᶜ ∧
      e.source ∩ (V : Set X) = {z.1} ∧
      ∀ w ∈ Metric.ball (0 : ℂ) r, q.coeff e w =
        (((((q.order z.1).untop₀.toNat + 2 : ℕ) : ℂ) / 2) ^ 2) *
          w ^ ((q.order z.1).untop₀.toNat) := by
    intro z
    have hz_crit : z.1 ∈ W.criticalSet := hV_crit z.2
    have hz_notP : z.1 ∉ P := W.notMem_poles_of_mem_criticalSet hz_crit
    have hz_hol : q.HolomorphicAt z.1 := hq.holomorphicAt_of_notMem hz_notP
    have hz_ord : q.order z.1 = (((q.order z.1).untop₀.toNat : ℕ) : ℤ) := by
      have hnt := hq.order_ne_top z.1
      have hnn : (0 : WithTop ℤ) ≤ q.order z.1 := by
        rw [QuadraticDifferential.order_def]; exact hz_hol.meromorphicOrderAt_nonneg
      have hne : q.order z.1 = (((q.order z.1).untop₀ : ℤ) : WithTop ℤ) :=
        (WithTop.coe_untop₀_of_ne_top hnt).symm
      have hnn' : (0 : ℤ) ≤ (q.order z.1).untop₀ := by
        rw [hne] at hnn; exact WithTop.coe_le_coe.mp hnn
      calc q.order z.1 = (((q.order z.1).untop₀ : ℤ) : WithTop ℤ) := hne
        _ = (((q.order z.1).untop₀.toNat : ℕ) : ℤ) := by
          exact_mod_cast (Int.toNat_of_nonneg hnn').symm
    let U : Set X := (P : Set X)ᶜ ∩ ((V.erase z.1 : Finset X) : Set X)ᶜ
    have hU_nhd : U ∈ 𝓝 z.1 :=
      (P.finite_toSet.isClosed.isOpen_compl.inter
        (V.erase z.1).finite_toSet.isClosed.isOpen_compl).mem_nhds
        ⟨hz_notP, fun h ↦ (Finset.mem_erase.mp h).1 rfl⟩
    obtain ⟨r, e, hr, hmax, hsrc, hzero, hsub, htgt, hcoeff⟩ :=
      exists_localFlatChart hz_hol hz_ord hU_nhd
    refine ⟨r, e, hr, hmax, hsrc, hzero, htgt, hsub.trans inter_subset_left, ?_, hcoeff⟩
    ext y; constructor
    · rintro ⟨hy_e, hy_V⟩
      by_contra hne
      exact (hsub hy_e).2 (Finset.mem_erase.mpr ⟨hne, hy_V⟩)
    · rintro rfl; exact ⟨hsrc, z.2⟩
  exact ⟨{
    hV_zero := hV_zero
    hV_crit := hV_crit
    rOf := fun z ↦ (hex z).choose
    eOf := fun z ↦ (hex z).choose_spec.choose
    hr_pos := fun z ↦ (hex z).choose_spec.choose_spec.1
    he_max := fun z ↦ (hex z).choose_spec.choose_spec.2.1
    hz_src := fun z ↦ (hex z).choose_spec.choose_spec.2.2.1
    he_zero := fun z ↦ (hex z).choose_spec.choose_spec.2.2.2.1
    he_tgt := fun z ↦ (hex z).choose_spec.choose_spec.2.2.2.2.1
    he_poles := fun z ↦ (hex z).choose_spec.choose_spec.2.2.2.2.2.1
    he_verts := fun z ↦ (hex z).choose_spec.choose_spec.2.2.2.2.2.2.1
    he_coeff := fun z ↦ (hex z).choose_spec.choose_spec.2.2.2.2.2.2.2
  }⟩

namespace CriticalAtlas

variable {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
  {hq : q.IsStrebelOn P L} {hP : 3 ≤ P.card} {W : StrebelWitness q P L} {V : Finset X}
  (A : CriticalAtlas hq hP W V)

/-- Vanishing order `m(z) ∈ ℕ` of `q` at a vertex `z : V`. -/
def ord (_A : CriticalAtlas hq hP W V) (z : V) : ℕ := (q.order z.1).untop₀.toNat

/-- Combinatorial degree `k(z) = m(z) + 2 ≥ 2` at a vertex `z : V`. -/
def deg (z : V) : ℕ := A.ord z + 2

/-- Flat-coordinate radius `R(z) = r(z) ^ (k(z) / 2)` of the chart at `z : V`. -/
def rad (z : V) : ℝ := A.rOf z ^ ((A.deg z : ℝ) / 2)

/-- Outgoing darts of `A`: pairs `(z, j)` with `z : V` and `j : Fin (A.deg z)`. -/
abbrev Dart := Σ z : V, Fin (A.deg z)

omit [T2Space X] in
@[simp] theorem ord_def (z : V) : A.ord z = (q.order z.1).untop₀.toNat := rfl

omit [T2Space X] in
@[simp] theorem deg_def (z : V) : A.deg z = A.ord z + 2 := rfl

omit [T2Space X] in
@[simp] theorem rad_def (z : V) : A.rad z = A.rOf z ^ ((A.deg z : ℝ) / 2) := rfl

omit [T2Space X] in
theorem two_le_deg (z : V) : 2 ≤ A.deg z := by simp [deg]

omit [T2Space X] in
theorem deg_ne_zero (z : V) : A.deg z ≠ 0 := by have := A.two_le_deg z; omega

omit [T2Space X] in
theorem deg_pos (z : V) : 0 < A.deg z := by have := A.two_le_deg z; omega

omit [T2Space X] in
theorem rad_pos (z : V) : 0 < A.rad z := Real.rpow_pos_of_pos (A.hr_pos z) _

/-- Counterclockwise cyclic rotation permutation on `A.Dart`, advancing `j ↦ j + 1 mod deg z`. -/
def rotPerm : Equiv.Perm A.Dart :=
  Equiv.sigmaCongrRight fun z ↦ finRotate (A.deg z)

omit [T2Space X] in
@[simp] theorem rotPerm_fst (d : A.Dart) : (A.rotPerm d).1 = d.1 := rfl

omit [T2Space X] in
theorem rotPerm_symm_fst (d : A.Dart) : (A.rotPerm⁻¹ d).1 = d.1 := rfl

omit [T2Space X] in
theorem rotPerm_snd (d : A.Dart) : (A.rotPerm d).2 = finRotate (A.deg d.1) d.2 := rfl

omit [T2Space X] in
theorem rotPerm_symm_snd_val (d : A.Dart) :
    (A.rotPerm⁻¹ d).2.1 = (d.2.1 + A.deg d.1 - 1) % A.deg d.1 := by
  rcases d with ⟨z, j⟩
  set m : ℕ := A.ord z + 1
  have hdeg : A.deg z = m + 1 := rfl
  set i : Fin (A.deg z) := (finRotate (A.deg z)).symm j
  have h1 : finRotate (A.deg z) i = j := (finRotate (A.deg z)).apply_symm_apply j
  have hi_lt : i.1 < A.deg z := i.2
  change i.1 = (j.1 + A.deg z - 1) % A.deg z
  by_cases hi : i.1 < m
  · have hrot : finRotate (m + 1) i = ⟨i.1 + 1, by omega⟩ := finRotate_of_lt hi
    have heq : j = ⟨i.1 + 1, by omega⟩ := h1.symm.trans hrot
    have hj : j.1 = i.1 + 1 := congrArg Fin.val heq
    rw [hj, show i.1 + 1 + A.deg z - 1 = i.1 + A.deg z by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
  · have him : i = ⟨m, by omega⟩ := Fin.ext (by change i.1 = m; omega)
    have hrot : finRotate (m + 1) ⟨m, by omega⟩ = ⟨0, Nat.zero_lt_succ m⟩ := finRotate_last'
    have heq : j = ⟨0, Nat.zero_lt_succ m⟩ := h1.symm.trans (him ▸ hrot)
    have hj : j.1 = 0 := congrArg Fin.val heq
    have hi1 : i.1 = m := congrArg Fin.val him
    rw [hj, show 0 + A.deg z - 1 = m by omega, hi1, Nat.mod_eq_of_lt (by omega)]

/-- Local unit-speed critical-ray parameterization leaving vertex `d.1` in direction `d.2`. -/
def rayMap (d : A.Dart) (t : ℝ) : X :=
  (A.eOf d.1).symm (sectorCoord (A.deg d.1) d.2 (t : ℂ))

omit [T2Space X] in
@[simp] theorem rayMap_def (d : A.Dart) (t : ℝ) :
    A.rayMap d t = (A.eOf d.1).symm (sectorCoord (A.deg d.1) d.2 (t : ℂ)) := rfl

omit [T2Space X] in
private theorem exists_dartRayFlatChart (d : A.Dart) {t : ℝ} (ht_pos : 0 < t)
    (ht_lt : t < A.rad d.1) :
    ∃ (δ : ℝ) (er : OpenPartialHomeomorph X ℂ),
      0 < δ ∧ δ ≤ min t (A.rad d.1 - t) ∧
      er ∈ maximalAtlas 𝓘(ℂ) 1 X ∧
      er.source ⊆ (A.eOf d.1).source ∧
      er.target = Metric.ball 0 δ ∧
      (∀ u ∈ Metric.ball (0 : ℂ) δ,
        er.symm u = (A.eOf d.1).symm (sectorCoord (A.deg d.1) d.2 ((t : ℂ) + u))) ∧
      (∀ u ∈ Metric.ball (0 : ℂ) δ, q.coeff er u = 1) := by
  have h := exists_rayFlatChart (A.hr_pos d.1) (A.he_max d.1) (A.he_tgt d.1) (A.he_coeff d.1)
    d.2 ht_pos ht_lt
  simpa only [deg, ord, rad, Nat.cast_add, Nat.cast_ofNat] using h

theorem localStructure (z : V) :
    (∀ j : Fin (A.deg z), ∃ (p : P) (C : ℂ), ‖C‖ = 1 ∧
      ∀ ζ ∈ upperHalfDisk (A.rad z),
        (A.eOf z).symm (sectorCoord (A.deg z) j ζ) ∈ W.U p ∧
        W.ψ p ((A.eOf z).symm (sectorCoord (A.deg z) j ζ)) =
          C * Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * ζ)) ∧
    (A.eOf z).source ∩ W.criticalSet =
      (A.eOf z).symm '' (⋃ j : Fin (A.deg z), criticalRay (A.rOf z) (A.deg z) j) :=
  localStructure_criticalSet hq W (A.hV_crit z.2) (A.hr_pos z) (A.he_max z)
    (A.hz_src z) (A.he_zero z) (A.he_tgt z) (A.he_poles z) (A.he_coeff z)

/-- The pole `p ∈ P` whose ring domain `W.U p` lies immediately to the left (`Im ζ > 0`) of
outgoing dart `d`. -/
def pSec (d : A.Dart) : P := ((A.localStructure d.1).1 d.2).choose

/-- Unit complex boundary phase `C` (`‖C‖ = 1`) of `W.ψ (A.pSec d)` on the left sector of `d`. -/
def CSec (d : A.Dart) : ℂ := ((A.localStructure d.1).1 d.2).choose_spec.choose

theorem norm_CSec (d : A.Dart) : ‖A.CSec d‖ = 1 :=
  ((A.localStructure d.1).1 d.2).choose_spec.choose_spec.1

theorem sectorData_spec (d : A.Dart) {ζ : ℂ} (hζ : ζ ∈ upperHalfDisk (A.rad d.1)) :
    (A.eOf d.1).symm (sectorCoord (A.deg d.1) d.2 ζ) ∈ W.U (A.pSec d) ∧
    W.ψ (A.pSec d) ((A.eOf d.1).symm (sectorCoord (A.deg d.1) d.2 ζ)) =
      A.CSec d * Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec d).1 : ℝ) : ℂ) * ζ) :=
  ((A.localStructure d.1).1 d.2).choose_spec.choose_spec.2 ζ hζ

theorem rayMap_isRegularTraj (d : A.Dart) :
    IsRegularTraj W V 0 (A.rad d.1) (A.rayMap d) := fun u hu ↦ by
  have hk_ne := A.deg_ne_zero d.1
  obtain ⟨hray_mem, hray_ne⟩ :=
    sectorCoord_ofReal_mem_criticalRay (A.hr_pos d.1) hk_ne d.2 hu.1 hu.2
  have hw_r : sectorCoord (A.deg d.1) d.2 (u : ℂ) ∈ Metric.ball (0 : ℂ) (A.rOf d.1) := by
    obtain ⟨t1, ht1, heq⟩ := hray_mem
    rw [heq, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht1.1,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ht1.2
  have hsrc_u : A.rayMap d u ∈ (A.eOf d.1).source :=
    (A.eOf d.1).map_target ((A.he_tgt d.1).symm ▸ hw_r)
  have hcrit_u : A.rayMap d u ∈ W.criticalSet := by
    have hmem : A.rayMap d u ∈
        (A.eOf d.1).symm '' (⋃ j : Fin (A.deg d.1), criticalRay (A.rOf d.1) (A.deg d.1) j) :=
      ⟨sectorCoord (A.deg d.1) d.2 (u : ℂ), mem_iUnion.mpr ⟨d.2, hray_mem⟩, rfl⟩
    exact ((A.localStructure d.1).2.symm ▸ hmem).2
  have hnotV_u : A.rayMap d u ∉ V := fun hV ↦ by
    have h1 : A.rayMap d u ∈ (A.eOf d.1).source ∩ (V : Set X) := ⟨hsrc_u, hV⟩
    rw [A.he_verts d.1, mem_singleton_iff] at h1
    have h2 := congrArg (A.eOf d.1) h1
    rw [rayMap, (A.eOf d.1).right_inv ((A.he_tgt d.1).symm ▸ hw_r), A.he_zero d.1] at h2
    exact hray_ne h2
  obtain ⟨δ, er, hδ_pos, _, her_max, her_src, her_tgt, her_symm, her_coeff⟩ :=
    A.exists_dartRayFlatChart d hu.1 hu.2
  have hγu_er : A.rayMap d u ∈ er.source := by
    have h := er.map_target (her_tgt.symm ▸ Metric.mem_ball_self hδ_pos)
    simpa [her_symm 0 (Metric.mem_ball_self hδ_pos), rayMap] using h
  have her0 : er (A.rayMap d u) = 0 := by
    have h := her_symm 0 (Metric.mem_ball_self hδ_pos)
    simp only [add_zero] at h
    rw [rayMap, ← h, er.right_inv (her_tgt.symm ▸ Metric.mem_ball_self hδ_pos)]
  refine ⟨hcrit_u, hnotV_u, δ, er, hδ_pos, her_max, hγu_er, her0, her_tgt,
    her_src.trans (A.he_poles d.1), her_coeff, fun s hs _ ↦ ?_⟩
  have hs_b : (s : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs
  rw [rayMap, her_symm (s : ℂ) hs_b, Complex.ofReal_add]

omit [T2Space X] in
theorem rayMap_tendsto (d : A.Dart) : Tendsto (A.rayMap d) (𝓝[>] 0) (𝓝 d.1.1) := by
  have hkpos : (0 : ℝ) < (A.deg d.1 : ℝ) := by exact_mod_cast A.deg_pos d.1
  have hsec0 : Tendsto (fun t : ℝ ↦ sectorCoord (A.deg d.1) d.2 (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min (Real.rpow_pos_of_pos hε _) (A.rad_pos d.1)
      : 0 < min (ε ^ ((A.deg d.1 : ℝ) / 2)) (A.rad d.1))] with t ht
    rw [dist_zero_right, sectorCoord_ofReal_pos d.2 ht.1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos ht.1 _).le, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have ht1 : t < ε ^ ((A.deg d.1 : ℝ) / 2) := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have h2 := Real.rpow_lt_rpow ht.1.le ht1 (by positivity : (0 : ℝ) < 2 / (A.deg d.1 : ℝ))
    rwa [← Real.rpow_mul hε.le,
      show ((A.deg d.1 : ℝ) / 2) * (2 / (A.deg d.1 : ℝ)) = 1 by field_simp [hkpos.ne'],
      Real.rpow_one] at h2
  have hsym0 : ContinuousAt (A.eOf d.1).symm 0 :=
    (A.eOf d.1).continuousAt_symm ((A.he_tgt d.1).symm ▸ Metric.mem_ball_self (A.hr_pos d.1))
  have he0 : (A.eOf d.1).symm 0 = d.1.1 := by
    rw [← A.he_zero d.1, (A.eOf d.1).left_inv (A.hz_src d.1)]
  exact he0 ▸ hsym0.tendsto.comp hsec0

/-- Two outgoing darts whose rays agree near `0⁺` are identical. -/
theorem dart_eq_of_rayMap_eventuallyEq {d₁ d₂ : A.Dart}
    (hev : A.rayMap d₁ =ᶠ[𝓝[>] 0] A.rayMap d₂) : d₁ = d₂ := by
  have hz : d₁.1 = d₂.1 := Subtype.ext <|
    tendsto_nhds_unique (A.rayMap_tendsto d₁) ((A.rayMap_tendsto d₂).congr' hev.symm)
  rcases d₁ with ⟨z₁, j₁⟩; rcases d₂ with ⟨z₂, j₂⟩
  dsimp only at hz; subst hz
  congr 1
  have hmem : ∀ᶠ t in 𝓝[>] 0, t ∈ Set.Ioo 0 (A.rad z₁) := Ioo_mem_nhdsGT (A.rad_pos z₁)
  obtain ⟨t, ht_I, ht_eq⟩ := (hmem.and hev).exists
  have hw1 : sectorCoord (A.deg z₁) j₁ (t : ℂ) ∈ Metric.ball (0 : ℂ) (A.rOf z₁) := by
    obtain ⟨⟨t1, ht1, heq⟩, _⟩ :=
      sectorCoord_ofReal_mem_criticalRay (A.hr_pos z₁) (A.deg_ne_zero z₁) j₁ ht_I.1 ht_I.2
    rw [heq, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht1.1,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ht1.2
  have hw2 : sectorCoord (A.deg z₁) j₂ (t : ℂ) ∈ Metric.ball (0 : ℂ) (A.rOf z₁) := by
    obtain ⟨⟨t1, ht1, heq⟩, _⟩ :=
      sectorCoord_ofReal_mem_criticalRay (A.hr_pos z₁) (A.deg_ne_zero z₁) j₂ ht_I.1 ht_I.2
    rw [heq, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht1.1,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ht1.2
  have hsec := (A.eOf z₁).symm.injOn
    (by rw [OpenPartialHomeomorph.symm_source, A.he_tgt z₁]; exact hw1)
    (by rw [OpenPartialHomeomorph.symm_source, A.he_tgt z₁]; exact hw2) ht_eq
  rw [sectorCoord_ofReal_pos j₁ ht_I.1, sectorCoord_ofReal_pos j₂ ht_I.1] at hsec
  have hrpow_ne : ((t ^ ((2 : ℝ) / (A.deg z₁ : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht_I.1 _).ne'
  have hexp := mul_left_cancel₀ hrpow_ne hsec
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨n, hn⟩ := hexp
  have hkpos : (0 : ℝ) < (A.deg z₁ : ℝ) := by exact_mod_cast A.deg_pos z₁
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, one_mul, add_zero, mul_zero, zero_add, sub_zero, mul_one] at him
  rw [show (2 : ℂ).re = 2 by rfl] at him
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hkn : (j₁.1 : ℝ) / (A.deg z₁ : ℝ) = (j₂.1 : ℝ) / (A.deg z₁ : ℝ) + (n : ℝ) := by
    have h1 : (2 * Real.pi) * ((j₁.1 : ℝ) / (A.deg z₁ : ℝ)) =
        (2 * Real.pi) * ((j₂.1 : ℝ) / (A.deg z₁ : ℝ) + (n : ℝ)) := by
      have := him; ring_nf at this ⊢; linarith
    exact mul_left_cancel₀ h2pi h1
  have hmul : (j₁.1 : ℝ) = (j₂.1 : ℝ) + (n : ℝ) * (A.deg z₁ : ℝ) := by
    have := congrArg (· * (A.deg z₁ : ℝ)) hkn
    field_simp [hkpos.ne'] at this; linarith
  have hn0 : n = 0 := by
    have hlt1 : (j₁.1 : ℝ) < (A.deg z₁ : ℝ) := by exact_mod_cast j₁.2
    have hlt2 : (j₂.1 : ℝ) < (A.deg z₁ : ℝ) := by exact_mod_cast j₂.2
    have hnn1 : (0 : ℝ) ≤ (j₁.1 : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (j₂.1 : ℝ) := Nat.cast_nonneg _
    have hn_lt : (n : ℝ) < 1 := by nlinarith
    have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith
    have h1 : n < 1 := by exact_mod_cast hn_lt
    have h2 : (-1 : ℤ) < n := by exact_mod_cast hn_gt
    omega
  rw [hn0, Int.cast_zero, zero_mul, add_zero] at hmul
  exact Fin.ext (by exact_mod_cast hmul)

/-- Lengths `b ≥ A.rad d.1` admitting a regular critical trajectory extending `A.rayMap d`. -/
def GoodSet (d : A.Dart) : Set ℝ :=
  {b : ℝ | A.rad d.1 ≤ b ∧ ∃ γ : ℝ → X,
    IsRegularTraj W V 0 b γ ∧ Set.EqOn γ (A.rayMap d) (Set.Ioo 0 (A.rad d.1))}

theorem goodSet_nonempty (d : A.Dart) : (A.GoodSet d).Nonempty :=
  ⟨A.rad d.1, le_refl _, A.rayMap d, A.rayMap_isRegularTraj d, Set.eqOn_refl _ _⟩

/-- Side-pole and linear-phase determination for ANY regular critical trajectory extending
`A.rayMap d` on `(0, b)` (`b ≥ A.rad d.1`): the left side is `A.pSec d` with phase `A.CSec d`, and
the right side is `A.pSec (A.rotPerm⁻¹ d)` with phase `A.CSec (A.rotPerm⁻¹ d)`. -/
theorem side_data_of_extends_rayMap (d : A.Dart) {b : ℝ} (hb : A.rad d.1 ≤ b)
    {γ : ℝ → X} (hγ : IsRegularTraj W V 0 b γ)
    (hEq : Set.EqOn γ (A.rayMap d) (Set.Ioo 0 (A.rad d.1))) :
    ∀ t ∈ Set.Ioo 0 b, ∀ {r : ℝ} {e : OpenPartialHomeomorph X ℂ},
      0 < r → e ∈ maximalAtlas 𝓘(ℂ) 1 X → γ t ∈ e.source → e (γ t) = 0 →
      e.target = Metric.ball 0 r → e.source ⊆ (P : Set X)ᶜ →
      (∀ w ∈ Metric.ball (0 : ℂ) r, q.coeff e w = 1) →
      (∀ s : ℝ, |s| < r → t + s ∈ Set.Ioo 0 b → γ (t + s) = e.symm (s : ℂ)) →
      (∀ w ∈ Metric.ball (0 : ℂ) r, 0 < w.im →
        e.symm w ∈ W.U (A.pSec d) ∧
        W.ψ (A.pSec d) (e.symm w) = A.CSec d *
          Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec d).1 : ℝ) : ℂ) * ((t : ℂ) + w))) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r, w.im < 0 →
        e.symm w ∈ W.U (A.pSec (A.rotPerm⁻¹ d)) ∧
        W.ψ (A.pSec (A.rotPerm⁻¹ d)) (e.symm w) = A.CSec (A.rotPerm⁻¹ d) *
          Complex.exp (-Complex.I * ((2 * Real.pi / L (A.pSec (A.rotPerm⁻¹ d)).1 : ℝ) : ℂ) *
            ((t : ℂ) + w))) := by
  have hb_pos : 0 < b := lt_of_lt_of_le (A.rad_pos d.1) hb
  obtain ⟨pHi, pLo, CHi, CLo, _, _, hside⟩ := hγ.side_data hq hb_pos
  -- Evaluate at `t₀ = A.rad d.1 / 2` in a ray flat chart of `A.rayMap d`.
  let t₀ : ℝ := A.rad d.1 / 2
  have ht₀_pos : 0 < t₀ := half_pos (A.rad_pos d.1)
  have ht₀_lt : t₀ < A.rad d.1 := half_lt_self (A.rad_pos d.1)
  have ht₀_b : t₀ ∈ Set.Ioo 0 b := ⟨ht₀_pos, lt_of_lt_of_le ht₀_lt hb⟩
  obtain ⟨δ, er, hδ_pos, hδ_le, her_max, her_src, her_tgt, her_symm, her_coeff⟩ :=
    A.exists_dartRayFlatChart d ht₀_pos ht₀_lt
  have hγt₀ : γ t₀ = A.rayMap d t₀ := hEq ⟨ht₀_pos, ht₀_lt⟩
  have hsrc₀ : γ t₀ ∈ er.source := by
    rw [hγt₀, rayMap]
    have h := er.map_target (her_tgt.symm ▸ Metric.mem_ball_self hδ_pos)
    simpa [her_symm 0 (Metric.mem_ball_self hδ_pos)] using h
  have her0 : er (γ t₀) = 0 := by
    rw [hγt₀, rayMap]
    have h := her_symm 0 (Metric.mem_ball_self hδ_pos)
    simp only [add_zero] at h
    rw [← h, er.right_inv (her_tgt.symm ▸ Metric.mem_ball_self hδ_pos)]
  have hloc₀ : ∀ s : ℝ, |s| < δ → t₀ + s ∈ Set.Ioo 0 b → γ (t₀ + s) = er.symm (s : ℂ) := by
    intro s hs _
    have hs_t₀ : |s| < t₀ := lt_of_lt_of_le hs (le_trans hδ_le (min_le_left _ _))
    have hs_R : |s| < A.rad d.1 - t₀ := lt_of_lt_of_le hs (le_trans hδ_le (min_le_right _ _))
    have hmem : t₀ + s ∈ Set.Ioo 0 (A.rad d.1) :=
      ⟨by linarith [(abs_lt.mp hs_t₀).1], by linarith [(abs_lt.mp hs_R).2]⟩
    have hs_b : (s : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs
    rw [hEq hmem, rayMap, her_symm (s : ℂ) hs_b, Complex.ofReal_add]
  have hs_er := hside t₀ ht₀_b hδ_pos her_max hsrc₀ her0 her_tgt
    (her_src.trans (A.he_poles d.1)) her_coeff hloc₀
  -- Pick `ε = min (δ / 2) ((A.rad d.1 - t₀) / 2)` so `‖t₀ ± i ε‖ < A.rad d.1`.
  let ε : ℝ := min (δ / 2) ((A.rad d.1 - t₀) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr ht₀_lt))
  have hε_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hε_R : t₀ + ε < A.rad d.1 := by
    have h1 : ε ≤ (A.rad d.1 - t₀) / 2 := min_le_right _ _; linarith
  -- Upper test point `w⁺ = i ε`: match `(pHi, CHi)` with `(A.pSec d, A.CSec d)`.
  let wp : ℂ := Complex.I * (ε : ℂ)
  have hwp_b : wp ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hε_pos.le]
    exact hε_δ
  have hwp_im : 0 < wp.im := by simp [wp, hε_pos]
  have htp_uhd : (t₀ : ℂ) + wp ∈ upperHalfDisk (A.rad d.1) := by
    refine ⟨?_, by simp [wp, hε_pos]⟩
    calc ‖(t₀ : ℂ) + wp‖ ≤ ‖(t₀ : ℂ)‖ + ‖wp‖ := norm_add_le _ _
      _ = t₀ + ε := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      _ < A.rad d.1 := hε_R
  have h1p := hs_er.1 wp hwp_b hwp_im
  have h2p := A.sectorData_spec d htp_uhd
  rw [her_symm wp hwp_b] at h1p
  have hpHi : pHi = A.pSec d := by
    by_contra hne; exact Set.disjoint_left.mp (W.pairwise_disjoint hne) h1p.1 h2p.1
  have hCHi : CHi = A.CSec d := by
    subst hpHi
    have heq := h1p.2.symm.trans h2p.2
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) heq
  -- Lower test point `w⁻ = -i ε`: match `(pLo, CLo)` with `(A.pSec (A.rotPerm⁻¹ d), A.CSec ...)`.
  let wm : ℂ := -(Complex.I * (ε : ℂ))
  have hwm_b : wm ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hε_pos.le]
    exact hε_δ
  have hwm_im : wm.im < 0 := by simp [wm, hε_pos]
  have htm_im : ((t₀ : ℂ) + wm).im < 0 := by simp [wm, hε_pos]
  have htm_uhd : -((t₀ : ℂ) + wm) ∈ upperHalfDisk (A.rad (A.rotPerm⁻¹ d).1) := by
    refine ⟨?_, by simp [wm, hε_pos]⟩
    rw [norm_neg, rotPerm_symm_fst]
    calc ‖(t₀ : ℂ) + wm‖ ≤ ‖(t₀ : ℂ)‖ + ‖wm‖ := norm_add_le _ _
      _ = t₀ + ε := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le, norm_neg, norm_mul, Complex.norm_I,
          one_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      _ < A.rad d.1 := hε_R
  have h1m := hs_er.2 wm hwm_b hwm_im
  have h2m := A.sectorData_spec (A.rotPerm⁻¹ d) htm_uhd
  have hsec_neg : sectorCoord (A.deg d.1) d.2 ((t₀ : ℂ) + wm) =
      sectorCoord (A.deg (A.rotPerm⁻¹ d).1) (A.rotPerm⁻¹ d).2 (-((t₀ : ℂ) + wm)) := by
    have hpred := sectorCoord_neg_pred (A.two_le_deg d.1) d.2 htm_im
    rw [← hpred]
    congr 1
    exact Fin.ext (A.rotPerm_symm_snd_val d).symm
  rw [her_symm wm hwm_b, hsec_neg] at h1m
  have hpLo : pLo = A.pSec (A.rotPerm⁻¹ d) := by
    by_contra hne; exact Set.disjoint_left.mp (W.pairwise_disjoint hne) h1m.1 h2m.1
  have hCLo : CLo = A.CSec (A.rotPerm⁻¹ d) := by
    subst hpLo
    have heq := h1m.2.symm.trans h2m.2
    have hexp_eq :
        Complex.exp (-Complex.I * ((2 * Real.pi / L (A.pSec (A.rotPerm⁻¹ d)).1 : ℝ) : ℂ) *
          ((t₀ : ℂ) + wm)) =
        Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec (A.rotPerm⁻¹ d)).1 : ℝ) : ℂ) *
          (-((t₀ : ℂ) + wm))) := by
      congr 1; ring
    rw [hexp_eq] at heq
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) heq
  subst hpHi; subst hpLo; subst hCHi; subst hCLo
  exact hside

theorem eqOn_of_extends_rayMap {d : A.Dart} {b₁ b₂ : ℝ} {γ₁ γ₂ : ℝ → X}
    (hb₁ : A.rad d.1 ≤ b₁) (hb₂ : A.rad d.1 ≤ b₂)
    (h₁ : IsRegularTraj W V 0 b₁ γ₁) (h₂ : IsRegularTraj W V 0 b₂ γ₂)
    (he1 : Set.EqOn γ₁ (A.rayMap d) (Set.Ioo 0 (A.rad d.1)))
    (he2 : Set.EqOn γ₂ (A.rayMap d) (Set.Ioo 0 (A.rad d.1))) :
    Set.EqOn γ₁ γ₂ (Set.Ioo 0 (min b₁ b₂)) := by
  have hmid : A.rad d.1 / 2 ∈ Set.Ioo 0 (min b₁ b₂) :=
    ⟨half_pos (A.rad_pos d.1), lt_min (lt_of_lt_of_le (half_lt_self (A.rad_pos d.1)) hb₁)
      (lt_of_lt_of_le (half_lt_self (A.rad_pos d.1)) hb₂)⟩
  have hev : γ₁ =ᶠ[𝓝 (A.rad d.1 / 2)] γ₂ :=
    Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨half_pos (A.rad_pos d.1), half_lt_self (A.rad_pos d.1)⟩)
      fun u hu ↦ (he1 hu).trans (he2 hu).symm
  exact (h₁.mono (le_refl 0) (min_le_left _ _)).eqOn_of_eventuallyEq
    (h₂.mono (le_refl 0) (min_le_right _ _)) hmid hev

variable [PreconnectedSpace X]

theorem goodSet_bddAbove (d : A.Dart) : BddAbove (A.GoodSet d) := by
  refine ⟨L (A.pSec d).1, fun b ⟨hb, γ, hγ, hEq⟩ ↦ ?_⟩
  have hside := A.side_data_of_extends_rayMap d hb hγ hEq
  have hlen := (hγ.length_le hq hP (lt_of_lt_of_le (A.rad_pos d.1) hb) hside).1
  linarith

/-- Maximal flat length of the critical trajectory starting along dart `d`. -/
def dartLen (d : A.Dart) : ℝ := sSup (A.GoodSet d)

theorem rad_le_dartLen (d : A.Dart) : A.rad d.1 ≤ A.dartLen d :=
  le_csSup (A.goodSet_bddAbove d) ⟨le_refl _, A.rayMap d, A.rayMap_isRegularTraj d,
    Set.eqOn_refl _ _⟩

theorem dartLen_pos (d : A.Dart) : 0 < A.dartLen d :=
  lt_of_lt_of_le (A.rad_pos d.1) (A.rad_le_dartLen d)

theorem dartLen_le_L (d : A.Dart) : A.dartLen d ≤ L (A.pSec d).1 :=
  csSup_le (A.goodSet_nonempty d) fun b ⟨hb, γ, hγ, hEq⟩ ↦ by
    have hlen := (hγ.length_le hq hP (lt_of_lt_of_le (A.rad_pos d.1) hb)
      (A.side_data_of_extends_rayMap d hb hγ hEq)).1
    linarith

/-- Canonical maximal unit-speed regular critical trajectory `A.dartTraj d : ℝ → X` along dart `d`
on `(0, A.dartLen d)`. -/
def dartTraj (d : A.Dart) (t : ℝ) : X :=
  if ht : t ∈ Set.Ioo 0 (A.dartLen d) then
    (exists_lt_of_lt_csSup (A.goodSet_nonempty d) ht.2).choose_spec.1.2.choose t
  else d.1.1

theorem dartTraj_eqOn_of_mem_goodSet {d : A.Dart} {b : ℝ} {γ : ℝ → X}
    (hb : A.rad d.1 ≤ b) (hγ : IsRegularTraj W V 0 b γ)
    (hEq : Set.EqOn γ (A.rayMap d) (Set.Ioo 0 (A.rad d.1))) :
    Set.EqOn (A.dartTraj d) γ (Set.Ioo 0 b) := by
  have hbT : b ≤ A.dartLen d := le_csSup (A.goodSet_bddAbove d) ⟨hb, γ, hγ, hEq⟩
  intro t ht
  have htT : t ∈ Set.Ioo 0 (A.dartLen d) := ⟨ht.1, lt_of_lt_of_le ht.2 hbT⟩
  dsimp only [dartTraj]; simp only [htT, ↓reduceDIte]
  have hspec := (exists_lt_of_lt_csSup (A.goodSet_nonempty d) htT.2).choose_spec
  have hγt := hspec.1.2.choose_spec
  exact A.eqOn_of_extends_rayMap hspec.1.1 hb hγt.1 hγ hγt.2 hEq ⟨ht.1, lt_min hspec.2 ht.2⟩

theorem dartTraj_eqOn_rayMap (d : A.Dart) :
    Set.EqOn (A.dartTraj d) (A.rayMap d) (Set.Ioo 0 (A.rad d.1)) :=
  A.dartTraj_eqOn_of_mem_goodSet (le_refl _) (A.rayMap_isRegularTraj d) (Set.eqOn_refl _ _)

theorem dartTraj_isRegularTraj (d : A.Dart) :
    IsRegularTraj W V 0 (A.dartLen d) (A.dartTraj d) := fun t ht ↦ by
  obtain ⟨b, ⟨hbr, γb, hγb, hEqb⟩, htb⟩ := exists_lt_of_lt_csSup (A.goodSet_nonempty d) ht.2
  have hEq_b := A.dartTraj_eqOn_of_mem_goodSet hbr hγb hEqb
  obtain ⟨hc, hv, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, hloc⟩ := hγb t ⟨ht.1, htb⟩
  let δ : ℝ := min r (b - t)
  have hδ_pos : 0 < δ := lt_min hr (sub_pos.mpr htb)
  let er := restrBallChart e δ
  have her_tgt : er.target = Metric.ball 0 δ := restrBallChart_target htgt (min_le_left _ _)
  rw [hEq_b ⟨ht.1, htb⟩]
  refine ⟨hc, hv, δ, er, hδ_pos, restrBallChart_mem_maximalAtlas hmax δ,
    ⟨hsrc, by
      change e (γb t) ∈ Metric.ball 0 δ; rw [he0]; exact Metric.mem_ball_self hδ_pos⟩,
    he0, her_tgt, (restrBallChart_source_subset e δ).trans hpol,
    fun w hw ↦ (coeff_restrBallChart q hmax (her_tgt.symm ▸ hw)).trans
      (hcoeff w (Metric.ball_subset_ball (min_le_left _ _) hw)),
    fun s hs hts ↦ ?_⟩
  have hltb : t + s < b := by
    have h1 := lt_of_lt_of_le hs (min_le_right _ _); linarith [(abs_lt.mp h1).2]
  exact (hEq_b ⟨hts.1, hltb⟩).trans (hloc s (lt_of_lt_of_le hs (min_le_left _ _)) ⟨hts.1, hltb⟩)

theorem dartTraj_maximal (d : A.Dart) :
    ∀ T' > A.dartLen d, ∀ γ' : ℝ → X, IsRegularTraj W V 0 T' γ' →
      Set.EqOn γ' (A.dartTraj d) (Set.Ioo 0 (A.dartLen d)) → False := by
  intro T' hT' γ' hγ' hEq'
  have hEq0 : Set.EqOn γ' (A.rayMap d) (Set.Ioo 0 (A.rad d.1)) := fun t ht ↦
    (hEq' ⟨ht.1, lt_of_lt_of_le ht.2 (A.rad_le_dartLen d)⟩).trans (A.dartTraj_eqOn_rayMap d ht)
  have hle : T' ≤ A.dartLen d :=
    le_csSup (A.goodSet_bddAbove d) ⟨le_trans (A.rad_le_dartLen d) hT'.le, γ', hγ', hEq0⟩
  linarith

/-- Any regular trajectory on `(0, b)` agreeing with `A.rayMap d` on `(0, δ)` (`0 < δ ≤ min b
(A.rad d.1)`) has `b ≤ A.dartLen d` and agrees with `A.dartTraj d` on `(0, b)`. -/
theorem dartTraj_unique {d : A.Dart} {b δ : ℝ} {γ : ℝ → X}
    (hδ_pos : 0 < δ) (hδ_b : δ ≤ b) (hδ_r : δ ≤ A.rad d.1)
    (hγ : IsRegularTraj W V 0 b γ) (hEq : Set.EqOn γ (A.rayMap d) (Set.Ioo 0 δ)) :
    b ≤ A.dartLen d ∧ Set.EqOn γ (A.dartTraj d) (Set.Ioo 0 b) := by
  have hmid : δ / 2 ∈ Set.Ioo 0 (min b (A.rad d.1)) :=
    ⟨half_pos hδ_pos, lt_min (lt_of_lt_of_le (half_lt_self hδ_pos) hδ_b)
      (lt_of_lt_of_le (half_lt_self hδ_pos) hδ_r)⟩
  have hev_ray : γ =ᶠ[𝓝 (δ / 2)] A.rayMap d :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩) hEq
  have hEq_min : Set.EqOn γ (A.rayMap d) (Set.Ioo 0 (min b (A.rad d.1))) :=
    (hγ.mono (le_refl 0) (min_le_left _ _)).eqOn_of_eventuallyEq
      ((A.rayMap_isRegularTraj d).mono (le_refl 0) (min_le_right _ _)) hmid hev_ray
  rcases le_total b (A.rad d.1) with hle | hge
  · refine ⟨le_trans hle (A.rad_le_dartLen d), fun t ht ↦ ?_⟩
    have h1 := hEq_min ⟨ht.1, lt_min ht.2 (lt_of_lt_of_le ht.2 hle)⟩
    exact h1.trans (A.dartTraj_eqOn_rayMap d ⟨ht.1, lt_of_lt_of_le ht.2 hle⟩).symm
  · have hEq_r : Set.EqOn γ (A.rayMap d) (Set.Ioo 0 (A.rad d.1)) := by
      rwa [min_eq_right hge] at hEq_min
    exact ⟨le_csSup (A.goodSet_bddAbove d) ⟨hge, γ, hγ, hEq_r⟩,
      fun t ht ↦ (A.dartTraj_eqOn_of_mem_goodSet hge hγ hEq_r ht).symm⟩

theorem dartTraj_side_data (d : A.Dart) :
    ∀ t ∈ Set.Ioo 0 (A.dartLen d), ∀ {r : ℝ} {e : OpenPartialHomeomorph X ℂ},
      0 < r → e ∈ maximalAtlas 𝓘(ℂ) 1 X → A.dartTraj d t ∈ e.source → e (A.dartTraj d t) = 0 →
      e.target = Metric.ball 0 r → e.source ⊆ (P : Set X)ᶜ →
      (∀ w ∈ Metric.ball (0 : ℂ) r, q.coeff e w = 1) →
      (∀ s : ℝ, |s| < r → t + s ∈ Set.Ioo 0 (A.dartLen d) → A.dartTraj d (t + s) = e.symm (s : ℂ)) →
      (∀ w ∈ Metric.ball (0 : ℂ) r, 0 < w.im →
        e.symm w ∈ W.U (A.pSec d) ∧
        W.ψ (A.pSec d) (e.symm w) = A.CSec d *
          Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec d).1 : ℝ) : ℂ) * ((t : ℂ) + w))) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r, w.im < 0 →
        e.symm w ∈ W.U (A.pSec (A.rotPerm⁻¹ d)) ∧
        W.ψ (A.pSec (A.rotPerm⁻¹ d)) (e.symm w) = A.CSec (A.rotPerm⁻¹ d) *
          Complex.exp (-Complex.I * ((2 * Real.pi / L (A.pSec (A.rotPerm⁻¹ d)).1 : ℝ) : ℂ) *
            ((t : ℂ) + w))) :=
  A.side_data_of_extends_rayMap d (A.rad_le_dartLen d) (A.dartTraj_isRegularTraj d)
    (A.dartTraj_eqOn_rayMap d)

theorem dartTraj_tendsto_zero (d : A.Dart) :
    Tendsto (A.dartTraj d) (𝓝[>] 0) (𝓝 d.1.1) := by
  refine (A.rayMap_tendsto d).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (A.rad_pos d.1)] with t ht
  exact (A.dartTraj_eqOn_rayMap d ht).symm

/-- Every maximal dart trajectory terminates along a unique opposite dart `d'`. -/
theorem exists_terminal_dart (d : A.Dart) :
    ∃ (d' : A.Dart) (δ : ℝ), 0 < δ ∧ δ ≤ min (A.dartLen d) (A.rad d'.1) ∧
      ∀ s ∈ Set.Ioo 0 δ, A.dartTraj d (A.dartLen d - s) = A.rayMap d' s := by
  obtain ⟨z', j', δ, hδ_pos, hδ_le, hterm⟩ := exists_terminal_ray_of_maximal hq A.hV_zero
    A.rOf A.eOf A.hr_pos A.he_max A.hz_src A.he_zero A.he_tgt A.he_poles A.he_verts A.he_coeff
    (A.dartLen_pos d) (A.dartTraj_isRegularTraj d) (A.dartTraj_maximal d)
  exact ⟨⟨z', j'⟩, δ, hδ_pos,
    by simpa only [rad, deg, ord, Nat.cast_add, Nat.cast_ofNat] using hδ_le, hterm⟩

/-- Reversal map sending each outgoing dart `d` to the incoming dart `d'` at which `A.dartTraj d`
terminates. -/
def dartRev (d : A.Dart) : A.Dart := (A.exists_terminal_dart d).choose

theorem dartTraj_terminal (d : A.Dart) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ min (A.dartLen d) (A.rad (A.dartRev d).1) ∧
      ∀ s ∈ Set.Ioo 0 δ, A.dartTraj d (A.dartLen d - s) = A.rayMap (A.dartRev d) s :=
  (A.exists_terminal_dart d).choose_spec

theorem dartLen_dartRev (d : A.Dart) : A.dartLen (A.dartRev d) = A.dartLen d := by
  obtain ⟨δ, hδ_pos, hδ_le, hterm⟩ := A.dartTraj_terminal d
  let γrev : ℝ → X := fun s ↦ A.dartTraj d (A.dartLen d - s)
  have hγrev : IsRegularTraj W V 0 (A.dartLen d) γrev := by
    have h := (A.dartTraj_isRegularTraj d).rev (c := A.dartLen d)
    rwa [sub_self, sub_zero] at h
  obtain ⟨hle, hEq⟩ := A.dartTraj_unique hδ_pos (le_trans hδ_le (min_le_left _ _))
    (le_trans hδ_le (min_le_right _ _)) hγrev hterm
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq.symm
  · exfalso
    have hmem : A.dartLen d ∈ Set.Ioo 0 (A.dartLen (A.dartRev d)) := ⟨A.dartLen_pos d, hlt⟩
    have hcont1 : Tendsto (A.dartTraj (A.dartRev d)) (𝓝[<] (A.dartLen d))
        (𝓝 (A.dartTraj (A.dartRev d) (A.dartLen d))) :=
      (((A.dartTraj_isRegularTraj (A.dartRev d)).continuousOn).continuousAt
        (isOpen_Ioo.mem_nhds hmem)).tendsto.mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun s : ℝ ↦ A.dartLen d - s) (𝓝[<] (A.dartLen d)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h : ContinuousAt (fun s : ℝ ↦ A.dartLen d - s) (A.dartLen d) :=
          continuousAt_const.sub continuousAt_id
        simpa [sub_self] using h.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.mpr hs
    have hcont2 : Tendsto γrev (𝓝[<] (A.dartLen d)) (𝓝 d.1.1) :=
      (A.dartTraj_tendsto_zero d).comp hsub
    have hev : A.dartTraj (A.dartRev d) =ᶠ[𝓝[<] (A.dartLen d)] γrev := by
      filter_upwards [Ioo_mem_nhdsLT (A.dartLen_pos d)] with s hs
      exact (hEq hs).symm
    have hval : A.dartTraj (A.dartRev d) (A.dartLen d) = d.1.1 :=
      tendsto_nhds_unique (hcont1.congr' hev) hcont2
    exact (A.dartTraj_isRegularTraj (A.dartRev d) _ hmem).2.1 (hval.symm ▸ d.1.2)

theorem dartTraj_dartRev (d : A.Dart) {t : ℝ} (ht : t ∈ Set.Ioo 0 (A.dartLen d)) :
    A.dartTraj (A.dartRev d) t = A.dartTraj d (A.dartLen d - t) := by
  obtain ⟨δ, hδ_pos, hδ_le, hterm⟩ := A.dartTraj_terminal d
  let γrev : ℝ → X := fun s ↦ A.dartTraj d (A.dartLen d - s)
  have hγrev : IsRegularTraj W V 0 (A.dartLen d) γrev := by
    have h := (A.dartTraj_isRegularTraj d).rev (c := A.dartLen d)
    rwa [sub_self, sub_zero] at h
  exact ((A.dartTraj_unique hδ_pos (le_trans hδ_le (min_le_left _ _))
    (le_trans hδ_le (min_le_right _ _)) hγrev hterm).2 ht).symm

theorem dartTraj_tendsto_end (d : A.Dart) :
    Tendsto (A.dartTraj d) (𝓝[<] (A.dartLen d)) (𝓝 (A.dartRev d).1.1) := by
  have hsub : Tendsto (fun t : ℝ ↦ A.dartLen d - t) (𝓝[<] (A.dartLen d)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : ContinuousAt (fun t : ℝ ↦ A.dartLen d - t) (A.dartLen d) :=
        continuousAt_const.sub continuousAt_id
      simpa [sub_self] using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.mpr ht
  refine ((A.dartTraj_tendsto_zero (A.dartRev d)).comp hsub).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (A.dartLen_pos d)] with t ht
  dsimp only [Function.comp]
  rw [A.dartTraj_dartRev d ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩, sub_sub_cancel]

theorem dartRev_dartRev (d : A.Dart) : A.dartRev (A.dartRev d) = d := by
  obtain ⟨δ, hδ_pos, hδ_le, hterm⟩ := A.dartTraj_terminal (A.dartRev d)
  apply A.dart_eq_of_rayMap_eventuallyEq
  let η : ℝ := min δ (A.rad d.1)
  have hη_pos : 0 < η := lt_min hδ_pos (A.rad_pos d.1)
  filter_upwards [Ioo_mem_nhdsGT hη_pos] with s hs
  have hs_δ : s ∈ Set.Ioo 0 δ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have hs_r : s ∈ Set.Ioo 0 (A.rad d.1) := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
  have hs_L : A.dartLen d - s ∈ Set.Ioo 0 (A.dartLen d) :=
    ⟨by linarith [lt_of_lt_of_le hs_δ.2 (le_trans hδ_le (min_le_left _ _)), A.dartLen_dartRev d],
      by linarith [hs.1]⟩
  calc A.rayMap (A.dartRev (A.dartRev d)) s
      = A.dartTraj (A.dartRev d) (A.dartLen (A.dartRev d) - s) := (hterm s hs_δ).symm
    _ = A.dartTraj (A.dartRev d) (A.dartLen d - s) := by rw [A.dartLen_dartRev d]
    _ = A.dartTraj d (A.dartLen d - (A.dartLen d - s)) := A.dartTraj_dartRev d hs_L
    _ = A.dartTraj d s := by rw [sub_sub_cancel]
    _ = A.rayMap d s := A.dartTraj_eqOn_rayMap d hs_r

theorem dartRev_ne (d : A.Dart) : A.dartRev d ≠ d := by
  intro heq
  have hL : 0 < A.dartLen d := A.dartLen_pos d
  have h1 : A.dartLen d / 4 ∈ Set.Ioo 0 (A.dartLen d) := ⟨by linarith, by linarith⟩
  have h2 : 3 * A.dartLen d / 4 ∈ Set.Ioo 0 (A.dartLen d) := ⟨by linarith, by linarith⟩
  have hval := A.dartTraj_dartRev d h1
  rw [heq, show A.dartLen d - A.dartLen d / 4 = 3 * A.dartLen d / 4 by ring] at hval
  have hinj := (A.dartTraj_isRegularTraj d).injOn hq hP h1 h2 hval
  linarith

/-- Edge-reversal permutation on `A.Dart`. -/
def edgeRevPerm : Equiv.Perm A.Dart where
  toFun := A.dartRev
  invFun := A.dartRev
  left_inv := A.dartRev_dartRev
  right_inv := A.dartRev_dartRev

@[simp] theorem edgeRevPerm_apply (d : A.Dart) : A.edgeRevPerm d = A.dartRev d := rfl

/-- Face-step permutation `faceStep d = rotPerm⁻¹ (dartRev d)`, matching `RibbonGraph.facePerm`. -/
def faceStep (d : A.Dart) : A.Dart := A.rotPerm⁻¹ (A.dartRev d)

@[simp] theorem faceStep_def (d : A.Dart) : A.faceStep d = A.rotPerm⁻¹ (A.dartRev d) := rfl

/-- Advancing one step around a face preserves the left-side pole and advances the boundary phase
by `exp (I * (2π / L p) * dartLen d)`. -/
theorem pSec_and_CSec_faceStep (d : A.Dart) :
    A.pSec (A.faceStep d) = A.pSec d ∧
    A.CSec (A.faceStep d) = A.CSec d *
      Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec d).1 : ℝ) : ℂ) * (A.dartLen d : ℂ)) := by
  let d' := A.dartRev d
  have hLd' : A.dartLen d' = A.dartLen d := A.dartLen_dartRev d
  let s₀ : ℝ := A.rad d'.1 / 2
  have hs₀_pos : 0 < s₀ := half_pos (A.rad_pos d'.1)
  have hs₀_lt : s₀ < A.rad d'.1 := half_lt_self (A.rad_pos d'.1)
  have hs₀_L : s₀ < A.dartLen d := lt_of_lt_of_le hs₀_lt (hLd' ▸ A.rad_le_dartLen d')
  obtain ⟨δ, er, hδ_pos, hδ_le, her_max, her_src, her_tgt, her_symm, her_coeff⟩ :=
    A.exists_dartRayFlatChart d' hs₀_pos hs₀_lt
  have hγd'_s₀ : A.dartTraj d' s₀ = A.rayMap d' s₀ :=
    A.dartTraj_eqOn_rayMap d' ⟨hs₀_pos, hs₀_lt⟩
  have hsrc_er : A.dartTraj d' s₀ ∈ er.source := by
    rw [hγd'_s₀, rayMap]
    have h := er.map_target (her_tgt.symm ▸ Metric.mem_ball_self hδ_pos)
    simpa [her_symm 0 (Metric.mem_ball_self hδ_pos)] using h
  have her0 : er (A.dartTraj d' s₀) = 0 := by
    rw [hγd'_s₀, rayMap]
    have h := her_symm 0 (Metric.mem_ball_self hδ_pos)
    simp only [add_zero] at h
    rw [← h, er.right_inv (her_tgt.symm ▸ Metric.mem_ball_self hδ_pos)]
  have hloc_d' : ∀ s : ℝ, |s| < δ → s₀ + s ∈ Set.Ioo 0 (A.dartLen d') →
      A.dartTraj d' (s₀ + s) = er.symm (s : ℂ) := by
    intro s hs _
    have h1 : |s| < s₀ := lt_of_lt_of_le hs (le_trans hδ_le (min_le_left _ _))
    have h2 : |s| < A.rad d'.1 - s₀ := lt_of_lt_of_le hs (le_trans hδ_le (min_le_right _ _))
    have hmem : s₀ + s ∈ Set.Ioo 0 (A.rad d'.1) :=
      ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
    have hs_b : (s : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs
    rw [A.dartTraj_eqOn_rayMap d' hmem, rayMap, her_symm (s : ℂ) hs_b, Complex.ofReal_add]
  -- Apply `dartTraj_side_data d'` on the lower half (`Im w < 0`) of `er`.
  have hside_d' := (A.dartTraj_side_data d' s₀ ⟨hs₀_pos, hLd'.symm ▸ hs₀_L⟩ hδ_pos her_max
    hsrc_er her0 her_tgt (her_src.trans (A.he_poles d'.1)) her_coeff hloc_d').2
  -- Now view `negChart er` as a flat chart for `A.dartTraj d` at `t₀ = A.dartLen d - s₀`.
  let t₀ : ℝ := A.dartLen d - s₀
  have ht₀_mem : t₀ ∈ Set.Ioo 0 (A.dartLen d) := ⟨sub_pos.mpr hs₀_L, by linarith⟩
  have hγd_t₀ : A.dartTraj d t₀ = A.dartTraj d' s₀ :=
    (A.dartTraj_dartRev d ⟨hs₀_pos, hs₀_L⟩).symm
  let en := negChart er
  have hen_tgt : en.target = Metric.ball 0 δ := negChart_target her_tgt
  have hloc_d : ∀ s : ℝ, |s| < δ → t₀ + s ∈ Set.Ioo 0 (A.dartLen d) →
      A.dartTraj d (t₀ + s) = en.symm (s : ℂ) := by
    intro s hs hts
    have hmem_rev : s₀ - s ∈ Set.Ioo 0 (A.dartLen d) := by
      dsimp only [t₀] at hts; exact ⟨by linarith [hts.2], by linarith [hts.1]⟩
    have h1 := A.dartTraj_dartRev d hmem_rev
    rw [show A.dartLen d - (s₀ - s) = t₀ + s by dsimp only [t₀]; ring] at h1
    have h2 := hloc_d' (-s) (by rwa [abs_neg])
      (by rw [hLd', show s₀ + -s = s₀ - s by ring]; exact hmem_rev)
    rw [show s₀ + -s = s₀ - s by ring] at h2
    rw [← h1, h2]; dsimp only [en]; rw [negChart_symm_apply, Complex.ofReal_neg]
  have hside_d := (A.dartTraj_side_data d t₀ ht₀_mem hδ_pos (negChart_mem_maximalAtlas her_max)
    (by rw [negChart_source, hγd_t₀]; exact hsrc_er)
    (by rw [hγd_t₀, negChart_apply, her0, neg_zero])
    hen_tgt (by rw [negChart_source]; exact her_src.trans (A.he_poles d'.1))
    (fun w hw ↦ by
      have hmw : -w ∈ Metric.ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp hw
      rw [coeff_negChart q her_max (hen_tgt.symm ▸ hw)]; exact her_coeff (-w) hmw)
    hloc_d).1
  -- Evaluate both formulas at `v = i * (δ / 2)` (`v.im > 0`, `(-v).im < 0`).
  let v : ℂ := Complex.I * ((δ / 2 : ℝ) : ℂ)
  have hv_b : v ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hδ_pos).le]
    exact half_lt_self hδ_pos
  have hmv_b : -v ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp hv_b
  have h1 := hside_d v hv_b (by simp [v, half_pos hδ_pos])
  have h2 := hside_d' (-v) hmv_b (by simp [v, half_pos hδ_pos])
  have hen_v : en.symm v = er.symm (-v) := rfl
  rw [hen_v] at h1
  have hp_eq : A.pSec (A.faceStep d) = A.pSec d := by
    by_contra hne
    exact Set.disjoint_left.mp (W.pairwise_disjoint hne) h2.1 h1.1
  refine ⟨hp_eq, ?_⟩
  have hp_eq' : A.pSec (A.rotPerm⁻¹ d') = A.pSec d := hp_eq
  have h2' := h2.2
  rw [hp_eq'] at h2'
  have hψ := h2'.symm.trans h1.2
  have harg : Complex.I * ((2 * Real.pi / L (A.pSec d).1 : ℝ) : ℂ) * ((t₀ : ℂ) + v) =
      Complex.I * ((2 * Real.pi / L (A.pSec d).1 : ℝ) : ℂ) * (A.dartLen d : ℂ) +
      (-Complex.I * ((2 * Real.pi / L (A.pSec d).1 : ℝ) : ℂ) * ((s₀ : ℂ) + -v)) := by
    dsimp only [t₀]; push_cast; ring
  rw [harg, Complex.exp_add, ← mul_assoc] at hψ
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) hψ

theorem pSec_faceStep (d : A.Dart) : A.pSec (A.faceStep d) = A.pSec d :=
  (A.pSec_and_CSec_faceStep d).1

theorem CSec_faceStep (d : A.Dart) :
    A.CSec (A.faceStep d) = A.CSec d *
      Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec d).1 : ℝ) : ℂ) * (A.dartLen d : ℂ)) :=
  (A.pSec_and_CSec_faceStep d).2

/-- Two dart trajectories intersect at interior points if and only if they represent the same
dart at the same time, or mutually reversed darts at complementary times. -/
theorem dartTraj_eq_iff {d₁ d₂ : A.Dart} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo 0 (A.dartLen d₁)) (ht₂ : t₂ ∈ Set.Ioo 0 (A.dartLen d₂)) :
    A.dartTraj d₁ t₁ = A.dartTraj d₂ t₂ ↔
      (d₂ = d₁ ∧ t₂ = t₁) ∨ (d₂ = A.dartRev d₁ ∧ t₂ = A.dartLen d₁ - t₁) := by
  constructor
  · intro heq
    obtain ⟨_, _, r₁, e₁, hr₁, hmax₁, hsrc₁, he₁0, htgt₁, _, hc₁, hloc₁⟩ :=
      A.dartTraj_isRegularTraj d₁ t₁ ht₁
    obtain ⟨_, _, r₂, e₂, hr₂, hmax₂, hsrc₂, he₂0, htgt₂, _, hc₂, hloc₂⟩ :=
      A.dartTraj_isRegularTraj d₂ t₂ ht₂
    rw [← heq] at hsrc₂ he₂0
    obtain ⟨δ, hδ_pos, hδ_le, hpm⟩ := flatChart_transition_eq_self_or_neg hr₁ hr₂ hmax₁ hmax₂
      hsrc₁ hsrc₂ he₁0 he₂0 htgt₁ htgt₂ hc₁ hc₂
    -- Helper: if `γ₁(t₁ + s) = γ₂(t₂ + s)` near `0`, then `d₂ = d₁` and `t₂ = t₁`.
    have hsame : ∀ {da db : A.Dart} {ta tb : ℝ},
        ta ∈ Set.Ioo 0 (A.dartLen da) → tb ∈ Set.Ioo 0 (A.dartLen db) →
        (∀ᶠ s in 𝓝 (0 : ℝ), A.dartTraj da (ta + s) = A.dartTraj db (tb + s)) →
        db = da ∧ tb = ta := by
      intro da db ta tb hta htb hev0
      let γs : ℝ → X := fun t ↦ A.dartTraj db (t + (tb - ta))
      have hγs : IsRegularTraj W V (ta - tb) (ta - tb + A.dartLen db) γs := by
        have h := (A.dartTraj_isRegularTraj db).shift (c := tb - ta)
        rwa [show 0 - (tb - ta) = ta - tb by ring,
          show A.dartLen db - (tb - ta) = ta - tb + A.dartLen db by ring] at h
      let a' : ℝ := max 0 (ta - tb)
      let b' : ℝ := min (A.dartLen da) (ta - tb + A.dartLen db)
      have hta' : ta ∈ Set.Ioo a' b' :=
        ⟨max_lt hta.1 (by linarith [htb.1]), lt_min hta.2 (by linarith [htb.2])⟩
      have hev_ta : A.dartTraj da =ᶠ[𝓝 ta] γs := by
        have hmap : Tendsto (fun u : ℝ ↦ u - ta) (𝓝 ta) (𝓝 0) := by
          have h : ContinuousAt (fun u : ℝ ↦ u - ta) ta :=
            continuousAt_id.sub continuousAt_const
          simpa [sub_self] using h.tendsto
        filter_upwards [hmap hev0] with u hu
        change A.dartTraj da (ta + (u - ta)) = A.dartTraj db (tb + (u - ta)) at hu
        dsimp only [γs]
        rwa [show ta + (u - ta) = u by ring, show tb + (u - ta) = u + (tb - ta) by ring] at hu
      have hEqOn := ((A.dartTraj_isRegularTraj da).mono (le_max_left _ _) (min_le_left _ _))
        |>.eqOn_of_eventuallyEq
          (hγs.mono (le_max_right _ _) (min_le_right _ _)) hta' hev_ta
      have htatb : tb = ta := by
        rcases lt_trichotomy ta tb with hlt | heq' | hgt
        · exfalso
          have hmem : tb - ta ∈ Set.Ioo 0 (A.dartLen db) :=
            ⟨sub_pos.mpr hlt, by linarith [hta.1, htb.2]⟩
          have hcont1 : Tendsto (A.dartTraj db) (𝓝[>] (tb - ta))
              (𝓝 (A.dartTraj db (tb - ta))) :=
            (((A.dartTraj_isRegularTraj db).continuousOn).continuousAt
              (isOpen_Ioo.mem_nhds hmem)).tendsto.mono_left nhdsWithin_le_nhds
          have hadd : Tendsto (fun t : ℝ ↦ t + (tb - ta)) (𝓝[>] 0) (𝓝[>] (tb - ta)) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have h : ContinuousAt (fun t : ℝ ↦ t + (tb - ta)) 0 :=
                continuousAt_id.add continuousAt_const
              simpa [zero_add] using h.tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with t ht
              exact lt_add_of_pos_left _ (Set.mem_Ioi.mp ht)
          have hcont_γs : Tendsto γs (𝓝[>] 0) (𝓝 (A.dartTraj db (tb - ta))) :=
            hcont1.comp hadd
          have hev_0 : A.dartTraj da =ᶠ[𝓝[>] 0] γs := by
            filter_upwards [Ioo_mem_nhdsGT (lt_trans hta.1 hta'.2)] with t ht
            exact hEqOn ⟨max_lt ht.1 (by linarith [ht.1, hlt]), ht.2⟩
          have hval : A.dartTraj db (tb - ta) = da.1.1 :=
            tendsto_nhds_unique hcont_γs ((A.dartTraj_tendsto_zero da).congr' hev_0)
          exact (A.dartTraj_isRegularTraj db _ hmem).2.1 (hval.symm ▸ da.1.2)
        · exact heq'.symm
        · exfalso
          have hmem : ta - tb ∈ Set.Ioo 0 (A.dartLen da) :=
            ⟨sub_pos.mpr hgt, by linarith [htb.1, hta.2]⟩
          have hcont1 : Tendsto (A.dartTraj da) (𝓝[>] (ta - tb))
              (𝓝 (A.dartTraj da (ta - tb))) :=
            (((A.dartTraj_isRegularTraj da).continuousOn).continuousAt
              (isOpen_Ioo.mem_nhds hmem)).tendsto.mono_left nhdsWithin_le_nhds
          have hadd : Tendsto (fun t : ℝ ↦ t + (tb - ta)) (𝓝[>] (ta - tb)) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have h : ContinuousAt (fun t : ℝ ↦ t + (tb - ta)) (ta - tb) :=
                continuousAt_id.add continuousAt_const
              simpa [sub_add_sub_cancel, sub_self] using h.tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with t ht
              have ht' : ta - tb < t := Set.mem_Ioi.mp ht
              change 0 < t + (tb - ta); linarith
          have hcont_γs : Tendsto γs (𝓝[>] (ta - tb)) (𝓝 db.1.1) :=
            (A.dartTraj_tendsto_zero db).comp hadd
          have hev_a' : A.dartTraj da =ᶠ[𝓝[>] (ta - tb)] γs := by
            have hlt_b' : ta - tb < b' :=
              lt_of_le_of_lt (le_max_right 0 (ta - tb)) (lt_trans hta'.1 hta'.2)
            filter_upwards [Ioo_mem_nhdsGT hlt_b'] with t ht
            exact hEqOn ⟨max_lt (by linarith [ht.1, hgt]) ht.1, ht.2⟩
          have hval : A.dartTraj da (ta - tb) = db.1.1 :=
            tendsto_nhds_unique hcont1 (hcont_γs.congr' hev_a'.symm)
          exact (A.dartTraj_isRegularTraj da _ hmem).2.1 (hval.symm ▸ db.1.2)
      refine ⟨?_, htatb⟩
      apply (A.dart_eq_of_rayMap_eventuallyEq ?_).symm
      let η : ℝ := min (min (A.rad da.1) (A.rad db.1)) b'
      have hη_pos : 0 < η := lt_min (lt_min (A.rad_pos da.1) (A.rad_pos db.1))
        (lt_trans (lt_of_le_of_lt (le_max_left 0 (ta - tb)) hta'.1) hta'.2)
      filter_upwards [Ioo_mem_nhdsGT hη_pos] with t ht
      have ht_da : t ∈ Set.Ioo 0 (A.rad da.1) :=
        ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩
      have ht_db : t ∈ Set.Ioo 0 (A.rad db.1) :=
        ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩
      have ht_ab : t ∈ Set.Ioo a' b' := by
        refine ⟨max_lt ht.1 (by linarith [htatb, ht.1]),
          lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
      have h1 := hEqOn ht_ab
      dsimp only [γs] at h1
      rw [htatb, sub_self, add_zero] at h1
      rw [← A.dartTraj_eqOn_rayMap da ht_da, ← A.dartTraj_eqOn_rayMap db ht_db, h1]
    let ρ : ℝ := min δ (min (min t₁ (A.dartLen d₁ - t₁)) (min t₂ (A.dartLen d₂ - t₂)))
    have hρ_pos : 0 < ρ := lt_min hδ_pos (lt_min
      (lt_min ht₁.1 (sub_pos.mpr ht₁.2)) (lt_min ht₂.1 (sub_pos.mpr ht₂.2)))
    rcases hpm with hplus | hminus
    · left
      refine hsame ht₁ ht₂ ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos)] with s hs
      have habs : |s| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hsδ : |s| < δ := lt_of_lt_of_le habs (min_le_left _ _)
      have hs1a : |s| < t₁ := lt_of_lt_of_le habs
        (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
      have hs1b : |s| < A.dartLen d₁ - t₁ := lt_of_lt_of_le habs
        (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
      have hs2a : |s| < t₂ := lt_of_lt_of_le habs
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hs2b : |s| < A.dartLen d₂ - t₂ := lt_of_lt_of_le habs
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have h1 := hloc₁ s (lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_left _ _)))
        ⟨by linarith [(abs_lt.mp hs1a).1], by linarith [(abs_lt.mp hs1b).2]⟩
      have h2 := hloc₂ s (lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_right _ _)))
        ⟨by linarith [(abs_lt.mp hs2a).1], by linarith [(abs_lt.mp hs2b).2]⟩
      rw [h1, h2, hplus (s : ℂ)
        (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hsδ)]
    · right
      have ht₁' : A.dartLen d₁ - t₁ ∈ Set.Ioo 0 (A.dartLen (A.dartRev d₁)) := by
        rw [A.dartLen_dartRev d₁]; exact ⟨sub_pos.mpr ht₁.2, by linarith [ht₁.1]⟩
      refine hsame ht₁' ht₂ ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos)] with s hs
      have habs : |s| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hsδ : |s| < δ := lt_of_lt_of_le habs (min_le_left _ _)
      have hs1a : |s| < t₁ := lt_of_lt_of_le habs
        (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
      have hs1b : |s| < A.dartLen d₁ - t₁ := lt_of_lt_of_le habs
        (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
      have hs2a : |s| < t₂ := lt_of_lt_of_le habs
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hs2b : |s| < A.dartLen d₂ - t₂ := lt_of_lt_of_le habs
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hmem_rev : A.dartLen d₁ - t₁ + s ∈ Set.Ioo 0 (A.dartLen d₁) :=
        ⟨by linarith [(abs_lt.mp hs1b).1], by linarith [(abs_lt.mp hs1a).2]⟩
      have hrev := A.dartTraj_dartRev d₁ hmem_rev
      rw [show A.dartLen d₁ - (A.dartLen d₁ - t₁ + s) = t₁ + -s by ring] at hrev
      have h1 := hloc₁ (-s)
        (by rw [abs_neg]; exact lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_left _ _)))
        ⟨by linarith [(abs_lt.mp hs1a).2], by linarith [(abs_lt.mp hs1b).1]⟩
      have h2 := hloc₂ s (lt_of_lt_of_le hsδ (le_trans hδ_le (min_le_right _ _)))
        ⟨by linarith [(abs_lt.mp hs2a).1], by linarith [(abs_lt.mp hs2b).2]⟩
      rw [hrev, h1, h2, hminus (s : ℂ)
        (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hsδ),
        Complex.ofReal_neg]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (A.dartTraj_dartRev d₁ ⟨sub_pos.mpr ht₁.2, by linarith [ht₁.1]⟩).trans
        (by rw [sub_sub_cancel]) |>.symm

/-- Every non-vertex critical point `x ∈ W.criticalSet \ V` lies on the open trajectory of some
dart `d : A.Dart`. -/
theorem exists_dartTraj_of_mem_criticalSet {x : X}
    (hx_crit : x ∈ W.criticalSet) (hx_notV : x ∉ V) :
    ∃ (d : A.Dart) (t : ℝ), t ∈ Set.Ioo 0 (A.dartLen d) ∧ A.dartTraj d t = x := by
  have hx_notP : x ∉ P := W.notMem_poles_of_mem_criticalSet hx_crit
  have hx_hol : q.HolomorphicAt x := hq.holomorphicAt_of_notMem hx_notP
  have hx_ord0 : q.order x = ((0 : ℕ) : ℤ) := by
    have hge : (0 : WithTop ℤ) ≤ q.order x := by
      rw [QuadraticDifferential.order_def]; exact hx_hol.meromorphicOrderAt_nonneg
    have hle : q.order x ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact hx_notV (A.hV_zero ((QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt
        hq.order_ne_top).mpr hgt))
    exact le_antisymm hle hge
  have hnhd : (P : Set X)ᶜ ∩ (V : Set X)ᶜ ∈ 𝓝 x :=
    (P.finite_toSet.isClosed.isOpen_compl.inter V.finite_toSet.isClosed.isOpen_compl).mem_nhds
      ⟨hx_notP, hx_notV⟩
  obtain ⟨r₀, e₀, hr₀, he₀_max, hx_src, he₀_zero, he₀_sub, he₀_tgt, he₀_c0⟩ :=
    exists_localFlatChart hx_hol hx_ord0 hnhd
  have he₀_c : ∀ w ∈ Metric.ball (0 : ℂ) r₀, q.coeff e₀ w = 1 := fun w hw ↦ by
    have h := he₀_c0 w hw; norm_num at h; exact h
  have hcrit_loc := (localStructure_regularCritical hq W hx_crit hr₀ he₀_max hx_src he₀_zero
    he₀_tgt (he₀_sub.trans inter_subset_left) he₀_c).2.2
  -- Build a regular trajectory `γ₀(u) = e₀.symm (u - r₀ / 2)` on `(0, r₀)` passing through `x` at
  -- `u = r₀ / 2`, then extend maximally to `(0, T)` and reverse from its terminal dart `d`.
  let γ₀ : ℝ → X := fun u ↦ e₀.symm ((u - r₀ / 2 : ℝ) : ℂ)
  have hγ₀_reg : IsRegularTraj W V 0 r₀ γ₀ := fun u hu ↦ by
    have hu_abs : |u - r₀ / 2| < r₀ := by
      rw [abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hu_b : ((u - r₀ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hu_abs
    have hsrc_u : γ₀ u ∈ e₀.source := e₀.map_target (he₀_tgt.symm ▸ hu_b)
    have hcrit_u : γ₀ u ∈ W.criticalSet := by
      have h : γ₀ u ∈ e₀.symm '' {w ∈ Metric.ball (0 : ℂ) r₀ | w.im = 0} :=
        ⟨((u - r₀ / 2 : ℝ) : ℂ), ⟨hu_b, Complex.ofReal_im _⟩, rfl⟩
      exact (hcrit_loc.symm ▸ h).2
    have hnotV_u : γ₀ u ∉ V := (he₀_sub hsrc_u).2
    let δ : ℝ := r₀ - |u - r₀ / 2|
    have hδ_pos : 0 < δ := sub_pos.mpr hu_abs
    have hsub_u : Metric.ball ((u - r₀ / 2 : ℝ) : ℂ) δ ⊆ e₀.target := by
      rw [he₀_tgt]; intro z hz; rw [mem_ball_zero_iff]
      have h1 : ‖z - ((u - r₀ / 2 : ℝ) : ℂ)‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc ‖z‖ = ‖((u - r₀ / 2 : ℝ) : ℂ) + (z - ((u - r₀ / 2 : ℝ) : ℂ))‖ := by ring_nf
        _ ≤ ‖((u - r₀ / 2 : ℝ) : ℂ)‖ + ‖z - ((u - r₀ / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |u - r₀ / 2| + ‖z - ((u - r₀ / 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        _ < r₀ := by linarith
    let es := shiftBallChart e₀ ((u - r₀ / 2 : ℝ) : ℂ) δ
    have hes_tgt : es.target = Metric.ball 0 δ := shiftBallChart_target hsub_u
    refine ⟨hcrit_u, hnotV_u, δ, es, hδ_pos, shiftBallChart_mem_maximalAtlas he₀_max _ δ,
      by
        have h := es.map_target (hes_tgt.symm ▸ Metric.mem_ball_self hδ_pos)
        simpa [es, γ₀] using h,
      by rw [shiftBallChart_apply, e₀.right_inv (he₀_tgt.symm ▸ hu_b), sub_self],
      hes_tgt, (shiftBallChart_source_subset e₀ _ δ).trans (he₀_sub.trans inter_subset_left),
      fun w hw ↦ by
        rw [coeff_shiftBallChart q he₀_max (hes_tgt.symm ▸ hw)]
        have hwu : w + ((u - r₀ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
          rw [← he₀_tgt]; apply hsub_u
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.mp hw
        exact he₀_c _ hwu,
      fun s _ _ ↦ by
        dsimp only [γ₀, es]; rw [shiftBallChart_symm_apply]
        congr 1; push_cast; ring⟩
  let Good : Set ℝ :=
    {b : ℝ | r₀ ≤ b ∧ ∃ γ : ℝ → X, IsRegularTraj W V 0 b γ ∧ Set.EqOn γ γ₀ (Set.Ioo 0 r₀)}
  have hGood_ne : Good.Nonempty := ⟨r₀, le_refl _, γ₀, hγ₀_reg, Set.eqOn_refl _ _⟩
  obtain ⟨pHi0, _, _, _, _, _, hside0⟩ := hγ₀_reg.side_data hq hr₀
  have hGood_bdd : BddAbove Good := by
    refine ⟨L pHi0.1, fun b ⟨hb, γ, hγ, hEq⟩ ↦ ?_⟩
    obtain ⟨pHi, _, _, _, _, _, hside⟩ := hγ.side_data hq (lt_of_lt_of_le hr₀ hb)
    have hlen := (hγ.length_le hq hP (lt_of_lt_of_le hr₀ hb) hside).1
    have ht : r₀ / 2 ∈ Set.Ioo 0 r₀ := ⟨half_pos hr₀, half_lt_self hr₀⟩
    obtain ⟨_, _, r1, e1, hr1, hmax1, hsrc1, he10, htgt1, hpol1, hc1, hloc1⟩ := hγ₀_reg (r₀ / 2) ht
    let δ : ℝ := min r1 (r₀ / 4)
    have hδ_pos : 0 < δ := lt_min hr1 (by linarith)
    let er := restrBallChart e1 δ
    have her_tgt : er.target = Metric.ball 0 δ := restrBallChart_target htgt1 (min_le_left _ _)
    have hγeq_m : γ (r₀ / 2) = γ₀ (r₀ / 2) := hEq ht
    have hloc_γ : ∀ s : ℝ, |s| < δ → r₀ / 2 + s ∈ Set.Ioo 0 b →
        γ (r₀ / 2 + s) = er.symm (s : ℂ) := by
      intro s hs _
      have hlt1 : |s| < r₀ / 4 := lt_of_lt_of_le hs (min_le_right _ _)
      have hmem : r₀ / 2 + s ∈ Set.Ioo 0 r₀ :=
        ⟨by linarith [(abs_lt.mp hlt1).1], by linarith [(abs_lt.mp hlt1).2]⟩
      exact (hEq hmem).trans (hloc1 s (lt_of_lt_of_le hs (min_le_left _ _)) hmem)
    have h1 := (hside (r₀ / 2) ⟨ht.1, lt_of_lt_of_le ht.2 hb⟩ hδ_pos
      (restrBallChart_mem_maximalAtlas hmax1 δ)
      (hγeq_m.symm ▸ ⟨hsrc1, by
        change e1 (γ₀ (r₀ / 2)) ∈ Metric.ball 0 δ; rw [he10]; exact Metric.mem_ball_self hδ_pos⟩)
      (by rw [hγeq_m]; exact he10) her_tgt ((restrBallChart_source_subset e1 δ).trans hpol1)
      (fun w hw ↦ (coeff_restrBallChart q hmax1 (her_tgt.symm ▸ hw)).trans
        (hc1 w (Metric.ball_subset_ball (min_le_left _ _) hw))) hloc_γ).1
      (Complex.I * ((δ / 2 : ℝ) : ℂ))
      (by rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hδ_pos).le]; linarith)
      (by simp [half_pos hδ_pos])
    have h2 := (hside0 (r₀ / 2) ht hr1 hmax1 hsrc1 he10 htgt1 hpol1 hc1 hloc1).1
      (Complex.I * ((δ / 2 : ℝ) : ℂ))
      (Metric.ball_subset_ball (min_le_left r1 (r₀ / 4)) (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hδ_pos).le]; dsimp only [δ]; linarith))
      (by simp [half_pos hδ_pos])
    have hp_eq : pHi = pHi0 := by
      by_contra hne; exact Set.disjoint_left.mp (W.pairwise_disjoint hne) h1.1 h2.1
    rw [← hp_eq]; linarith
  let T : ℝ := sSup Good
  have hT_ge : r₀ ≤ T := le_csSup hGood_bdd ⟨le_refl r₀, γ₀, hγ₀_reg, Set.eqOn_refl _ _⟩
  have hT_pos : 0 < T := lt_of_lt_of_le hr₀ hT_ge
  have huniq : ∀ {b₁ b₂ : ℝ} {γ₁ γ₂ : ℝ → X},
      r₀ ≤ b₁ → r₀ ≤ b₂ → IsRegularTraj W V 0 b₁ γ₁ → IsRegularTraj W V 0 b₂ γ₂ →
      Set.EqOn γ₁ γ₀ (Set.Ioo 0 r₀) → Set.EqOn γ₂ γ₀ (Set.Ioo 0 r₀) →
      Set.EqOn γ₁ γ₂ (Set.Ioo 0 (min b₁ b₂)) := by
    intro b₁ b₂ γ₁ γ₂ hb₁ hb₂ h₁ h₂ he1 he2
    have hmid : r₀ / 2 ∈ Set.Ioo 0 (min b₁ b₂) :=
      ⟨half_pos hr₀, lt_min (lt_of_lt_of_le (half_lt_self hr₀) hb₁)
        (lt_of_lt_of_le (half_lt_self hr₀) hb₂)⟩
    have hev : γ₁ =ᶠ[𝓝 (r₀ / 2)] γ₂ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨half_pos hr₀, half_lt_self hr₀⟩) fun u hu ↦
        (he1 hu).trans (he2 hu).symm
    exact (h₁.mono (le_refl 0) (min_le_left _ _)).eqOn_of_eventuallyEq
      (h₂.mono (le_refl 0) (min_le_right _ _)) hmid hev
  have hex_lt : ∀ t ∈ Set.Ioo 0 T, ∃ b ∈ Good, t < b := fun t ht ↦
    exists_lt_of_lt_csSup hGood_ne ht.2
  let γT : ℝ → X := fun t ↦ if ht : t ∈ Set.Ioo 0 T then
    (hex_lt t ht).choose_spec.1.2.choose t else x
  have hγT_eq : ∀ {b : ℝ} {γ : ℝ → X}, r₀ ≤ b → IsRegularTraj W V 0 b γ →
      Set.EqOn γ γ₀ (Set.Ioo 0 r₀) → Set.EqOn γT γ (Set.Ioo 0 (min T b)) := by
    intro b γ hb hγ hEq t ht
    have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have htb : t < b := lt_of_lt_of_le ht.2 (min_le_right _ _)
    dsimp only [γT]; simp only [htT, ↓reduceDIte]
    have hspec_t := (hex_lt t htT).choose_spec
    have hγt_spec := hspec_t.1.2.choose_spec
    exact huniq hspec_t.1.1 hb hγt_spec.1 hγ hγt_spec.2 hEq ⟨ht.1, lt_min hspec_t.2 htb⟩
  have hγT_reg : IsRegularTraj W V 0 T γT := fun t ht ↦ by
    obtain ⟨b, hbG, htb⟩ := hex_lt t ht
    obtain ⟨hbr₀, γb, hγb, hEqb⟩ := hbG
    have hbT : b ≤ T := le_csSup hGood_bdd ⟨hbr₀, γb, hγb, hEqb⟩
    have hEq_b := hγT_eq hbr₀ hγb hEqb
    have hmin_b : min T b = b := min_eq_right hbT
    rw [hmin_b] at hEq_b
    obtain ⟨hc, hv, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, hloc⟩ := hγb t ⟨ht.1, htb⟩
    let δ : ℝ := min r (b - t)
    have hδ_pos : 0 < δ := lt_min hr (sub_pos.mpr htb)
    let er := restrBallChart e δ
    have her_tgt : er.target = Metric.ball 0 δ := restrBallChart_target htgt (min_le_left _ _)
    rw [hEq_b ⟨ht.1, htb⟩]
    refine ⟨hc, hv, δ, er, hδ_pos, restrBallChart_mem_maximalAtlas hmax δ,
      ⟨hsrc, by
        change e (γb t) ∈ Metric.ball 0 δ; rw [he0]; exact Metric.mem_ball_self hδ_pos⟩,
      he0, her_tgt, (restrBallChart_source_subset e δ).trans hpol,
      fun w hw ↦ (coeff_restrBallChart q hmax (her_tgt.symm ▸ hw)).trans
        (hcoeff w (Metric.ball_subset_ball (min_le_left _ _) hw)),
      fun s hs hts ↦ ?_⟩
    have hltb : t + s < b := by
      have h1 := lt_of_lt_of_le hs (min_le_right _ _); linarith [(abs_lt.mp h1).2]
    exact (hEq_b ⟨hts.1, hltb⟩).trans (hloc s (lt_of_lt_of_le hs (min_le_left _ _)) ⟨hts.1, hltb⟩)
  have hγT_max : ∀ T' > T, ∀ γ' : ℝ → X, IsRegularTraj W V 0 T' γ' →
      Set.EqOn γ' γT (Set.Ioo 0 T) → False := by
    intro T' hT' γ' hγ' hEq'
    have hEq0 : Set.EqOn γ' γ₀ (Set.Ioo 0 r₀) := fun t ht ↦
      (hEq' ⟨ht.1, lt_of_lt_of_le ht.2 hT_ge⟩).trans
        (hγT_eq (le_refl r₀) hγ₀_reg (Set.eqOn_refl _ _) ⟨ht.1, lt_min
          (lt_of_lt_of_le ht.2 hT_ge) ht.2⟩)
    have hle : T' ≤ T := le_csSup hGood_bdd ⟨le_trans hT_ge hT'.le, γ', hγ', hEq0⟩
    linarith
  obtain ⟨z', j', δ, hδ_pos, hδ_le, hterm⟩ := exists_terminal_ray_of_maximal hq A.hV_zero
    A.rOf A.eOf A.hr_pos A.he_max A.hz_src A.he_zero A.he_tgt A.he_poles A.he_verts A.he_coeff
    hT_pos hγT_reg hγT_max
  let d : A.Dart := ⟨z', j'⟩
  let γrev : ℝ → X := fun s ↦ γT (T - s)
  have hγrev : IsRegularTraj W V 0 T γrev := by
    have h := hγT_reg.rev (c := T); rwa [sub_self, sub_zero] at h
  have hδ_le' : δ ≤ min T (A.rad d.1) := by
    simpa only [d, rad, deg, ord, Nat.cast_add, Nat.cast_ofNat] using hδ_le
  obtain ⟨hT_le, hEq_rev⟩ := A.dartTraj_unique hδ_pos (le_trans hδ_le' (min_le_left _ _))
    (le_trans hδ_le' (min_le_right _ _)) hγrev hterm
  have ht_mem : T - r₀ / 2 ∈ Set.Ioo 0 (A.dartLen d) :=
    ⟨by linarith [hr₀, hT_ge], lt_of_lt_of_le (by linarith [hr₀]) hT_le⟩
  refine ⟨d, T - r₀ / 2, ht_mem, ?_⟩
  have h1 := (hEq_rev (x := T - r₀ / 2) ⟨by linarith [hr₀, hT_ge], by linarith [hr₀]⟩).symm
  dsimp only [γrev] at h1
  rw [sub_sub_cancel] at h1
  have h2 := hγT_eq (le_refl r₀) hγ₀_reg (Set.eqOn_refl _ _)
    ⟨half_pos hr₀, lt_min (lt_of_lt_of_le (half_lt_self hr₀) hT_ge) (half_lt_self hr₀)⟩
  rw [h1, h2]
  dsimp only [γ₀]; rw [sub_self, Complex.ofReal_zero, ← he₀_zero, e₀.left_inv hx_src]

end CriticalAtlas

end CriticalAtlasDefs

end TauCeti.RiemannSurface
