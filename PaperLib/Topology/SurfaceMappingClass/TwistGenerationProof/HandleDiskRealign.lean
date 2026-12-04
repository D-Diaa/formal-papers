module

public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.SurfaceMappingClass.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

import PaperLib.AlgebraicTopology.Sphere.Degree
import PaperLib.Topology.Homeomorph.Homogeneous
import PaperLib.Topology.SurfaceMappingClass.AlexanderSeam
import PaperLib.Topology.SurfaceMappingClass.AnnulusHomeomorph
import PaperLib.Topology.SurfaceMappingClass.BigonElimination
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.PuncturedSpherePi1
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.SeamSubCollar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.InnerProductSpace.Sphere.Stereographic
import TauCeti.Topology.Compactification.OnePoint.UnitCircleInversion
import TauCeti.Topology.Homotopy.AmbientIsotopyConj
import TauCeti.Topology.Homotopy.Isotopy.Alexander

/-!
# Planar Jordan Disk Realignment and Disk Straightening on `OnePoint ℂ`

Builds two planar / Riemann-sphere isotopy primitives needed for handle-surface arc straightening:

1. `TopologicalSpace.exists_onePointHomeomorph_realign_jordanDisks`:
   given `n` pairwise disjoint Jordan disks `filledHull (J k)` inside a connected open planar
   domain `U ⊆ ℂ` and `n` pairwise disjoint closed balls `Metric.closedBall (c k) (r k) ⊆ U`,
   constructs `φ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)` fixing `Uᶜ` and `∞`
   pointwise and carrying every `filledHull (J k)` onto `Metric.closedBall (c k) (r k)`.
2. `TopologicalSpace.exists_onePointHomeomorph_straighten_disks`:
   given `n` pairwise disjoint closed balls `Metric.closedBall (c k) (r k) ⊆ U` in open `U ⊆ ℂ`
   and an orientation-preserving `f ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)` mapping
   each ball onto itself setwise, constructs `g ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)`
   fixing `Uᶜ` and `∞` pointwise such that `g (f z) = z` for all `z` in every ball.

## Main declarations

- `TopologicalSpace.exists_onePointHomeomorph_realign_jordanDisks`
- `TopologicalSpace.exists_onePointHomeomorph_straighten_disks`
-/

public section

noncomputable section

open Complex Metric Set TauCeti Topology
open scoped OnePoint unitInterval InnerProductSpace

namespace TopologicalSpace

/-! ### Section 1: Compact-Support Extensions and Disjoint-Support Composition -/

section Helpers

private lemma exists_onePointHomeomorph_of_ambientIsotopy_complex_compact
    {U K : Set ℂ} (hK_comp : IsCompact K) (hKU : K ⊆ U)
    (Φ : TauCeti.AmbientIsotopy ℂ)
    (hsupp : ∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      φ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) ∧
      (∀ z : ℂ, z ∉ U → φ (z : OnePoint ℂ) = (z : OnePoint ℂ)) ∧
      φ ∞ = ∞ ∧
      ∀ z : ℂ, φ (z : OnePoint ℂ) = (Φ.finalHomeomorph z : OnePoint ℂ) := by
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
  have hM : ∀ (t : I) (z : ℂ), R + 1 ≤ ‖z‖ → Φ.toContinuousMap (t, z) = z := fun t z hz ↦
    hsupp t z fun hzK ↦ by
      have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hzK
      linarith
  let Φ' := extendBoundedComplexIsotopy Φ hM
  refine ⟨Φ'.finalHomeomorph, Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ', rfl⟩,
    fun z hzU ↦ ?_, ?_, fun z ↦ ?_⟩
  · rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      extendBoundedComplexIsotopy_apply_coe, hsupp 1 z fun hzK ↦ hzU (hKU hzK)]
  · rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      extendBoundedComplexIsotopy_apply_infty]
  · rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      extendBoundedComplexIsotopy_apply_coe, ← TauCeti.AmbientIsotopy.final_apply,
      ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]

private lemma onePointCongr_mem_of_mem_normedBallPushSubgroup {U : Set ℂ} {h : ℂ ≃ₜ ℂ}
    (hh : h ∈ Homeomorph.normedBallPushSubgroup U) :
    h.onePointCongr ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) ∧
      (∀ z : ℂ, z ∉ U → h.onePointCongr (z : OnePoint ℂ) = (z : OnePoint ℂ)) ∧
      h.onePointCongr ∞ = ∞ := by
  refine ⟨?_, fun z hz ↦ ?_, by simp⟩
  · induction hh using Subgroup.closure_induction with
    | mem ψ hψ =>
      rcases hψ with ⟨c, R, hR, v, hv, hball, rfl⟩
      let Φ := Homeomorph.normedBallPushIsotopy c hR hv
      have hsupp : ∀ (t : I) (z : ℂ), z ∉ closedBall c R → Φ.toContinuousMap (t, z) = z :=
        fun t z hz ↦ by
          have hdist : R ≤ dist z c := le_of_not_ge fun hle ↦ hz (mem_closedBall.mpr hle)
          have hmax : max (1 - ‖z - c‖ / R) 0 = 0 :=
            max_eq_right (sub_nonpos.mpr ((one_le_div hR).mpr (dist_eq_norm z c ▸ hdist)))
          simp [Φ, Homeomorph.normedBallPushIsotopy_apply, hmax]
      obtain ⟨φ, hφ_iso, -, hφ_inf, hφ_coe⟩ :=
        exists_onePointHomeomorph_of_ambientIsotopy_complex_compact
          (isCompact_closedBall c R) subset_rfl Φ hsupp
      have hφ_eq : (Homeomorph.normedBallPush c hR hv).onePointCongr = φ := by
        ext x; induction x using OnePoint.rec with
        | infty => simp [hφ_inf]
        | coe z => rw [hφ_coe z]; rfl
      rwa [hφ_eq]
    | one =>
      have : (1 : ℂ ≃ₜ ℂ).onePointCongr = 1 := by
        ext x; induction x using OnePoint.rec <;> rfl
      rw [this]; exact (Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)).one_mem
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      have : (g₁ * g₂).onePointCongr = g₁.onePointCongr * g₂.onePointCongr := by
        ext x; induction x using OnePoint.rec <;> rfl
      rw [this]; exact mul_mem ih₁ ih₂
    | inv g _ ih =>
      have : (g⁻¹).onePointCongr = g.onePointCongr⁻¹ := by
        ext x; induction x using OnePoint.rec with
        | infty => rfl
        | coe z =>
          change ((g.symm z : ℂ) : OnePoint ℂ) = g.onePointCongr.symm (z : OnePoint ℂ)
          symm; rw [Homeomorph.symm_apply_eq]; simp
      rw [this]; exact inv_mem ih
  · simp [Homeomorph.apply_eq_self_of_mem_normedBallPushSubgroup hh hz]

private lemma exists_disjoint_support_comp {X : Type*} [TopologicalSpace X]
    (H : Subgroup (X ≃ₜ X)) {n : ℕ} (f : Fin n → (X ≃ₜ X)) (V : Fin n → Set X)
    (hfH : ∀ k, f k ∈ H)
    (hV : Pairwise fun j k ↦ Disjoint (V j) (V k))
    (hsupp : ∀ k x, x ∉ V k → f k x = x) :
    ∃ g : X ≃ₜ X, g ∈ H ∧
      (∀ x, (∀ k, x ∉ V k) → g x = x) ∧
      (∀ k, ∀ x ∈ V k, g x = f k x) := by
  induction n with
  | zero => exact ⟨1, H.one_mem, fun _ _ ↦ rfl, fun k ↦ Fin.elim0 k⟩
  | succ m ih =>
    obtain ⟨g', hg'H, hg'out, hg'in⟩ := ih (fun k ↦ f k.castSucc) (fun k ↦ V k.castSucc)
      (fun k ↦ hfH k.castSucc) (fun j k hjk ↦ hV (Fin.castSucc_injective m |>.ne hjk))
      (fun k x hx ↦ hsupp k.castSucc x hx)
    refine ⟨f (Fin.last m) * g', H.mul_mem (hfH (Fin.last m)) hg'H, fun x hx ↦ ?_, fun k x hx ↦ ?_⟩
    · rw [Homeomorph.mul_apply, hg'out x (fun j ↦ hx j.castSucc), hsupp (Fin.last m) x (hx _)]
    · induction k using Fin.lastCases with
      | last =>
        have hnot : ∀ j : Fin m, x ∉ V j.castSucc := fun j hj ↦
          Set.disjoint_left.mp (hV (Fin.castSucc_ne_last j)) hj hx
        rw [Homeomorph.mul_apply, hg'out x hnot]
      | cast j =>
        rw [Homeomorph.mul_apply, hg'in j x hx]
        have hmem : f j.castSucc x ∈ V j.castSucc := by
          by_contra hnot
          have hfix := hsupp j.castSucc (f j.castSucc x) hnot
          have heq : f j.castSucc x = x := (f j.castSucc).injective hfix
          rw [heq] at hnot
          exact hnot hx
        exact hsupp (Fin.last m) _ fun hlast ↦
          Set.disjoint_left.mp (hV (Fin.castSucc_ne_last j)) hmem hlast

private lemma exists_pairwise_disjoint_thickening {U : Set ℂ} (hUo : IsOpen U) {n : ℕ}
    (hn : 0 < n) (K : Fin n → Set ℂ) (hKc : ∀ k, IsCompact (K k)) (hKU : ∀ k, K k ⊆ U)
    (hKd : Pairwise fun j k ↦ Disjoint (K j) (K k)) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ k, Metric.thickening (2 * δ) (K k) ⊆ U) ∧
      Pairwise fun j k ↦ Disjoint (Metric.thickening δ (K j)) (Metric.thickening δ (K k)) := by
  have hopen : ∀ k : Fin n, IsOpen (U ∩ (⋃ (j : Fin n) (_ : j ≠ k), K j)ᶜ) := fun k ↦
    hUo.inter (isClosed_iUnion_of_finite fun j ↦
      isClosed_iUnion_of_finite fun _ ↦ (hKc j).isClosed).isOpen_compl
  have hsub : ∀ k : Fin n, K k ⊆ U ∩ (⋃ (j : Fin n) (_ : j ≠ k), K j)ᶜ := fun k z hz ↦
    ⟨hKU k hz, by
      simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
      intro j hjk hzj
      exact Set.disjoint_left.mp (hKd hjk) hzj hz⟩
  have hex : ∀ k : Fin n, ∃ δk > 0,
      Metric.thickening δk (K k) ⊆ U ∩ (⋃ (j : Fin n) (_ : j ≠ k), K j)ᶜ := fun k ↦
    (hKc k).exists_thickening_subset_open (hopen k) (hsub k)
  choose δk hδk_pos hδk_sub using hex
  let k₀ : Fin n := ⟨0, hn⟩
  let δ : ℝ := (Finset.univ.inf' ⟨k₀, Finset.mem_univ k₀⟩ δk) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have : 0 < Finset.univ.inf' ⟨k₀, Finset.mem_univ k₀⟩ δk :=
      (Finset.lt_inf'_iff _).mpr fun k _ ↦ hδk_pos k
    positivity
  have h2δ_le : ∀ k : Fin n, 2 * δ ≤ δk k := fun k ↦ by
    dsimp only [δ]
    have hle := Finset.inf'_le δk (Finset.mem_univ k)
    linarith
  refine ⟨δ, hδ_pos, fun k ↦ (Metric.thickening_mono (h2δ_le k) _).trans
    ((hδk_sub k).trans inter_subset_left), fun j k hjk ↦ ?_⟩
  dsimp only
  rw [Set.disjoint_left]
  intro z hzj hzk
  rw [Metric.mem_thickening_iff] at hzj hzk
  obtain ⟨x, hx, hzx⟩ := hzj
  obtain ⟨y, hy, hzy⟩ := hzk
  have hxy : dist x y < 2 * δ := by
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ = dist z x + dist z y := by rw [dist_comm x z]
      _ < δ + δ := add_lt_add hzx hzy
      _ = 2 * δ := by ring
  have hx_thick : x ∈ Metric.thickening (δk k) (K k) :=
    Metric.mem_thickening_iff.mpr ⟨y, hy, hxy.trans_le (h2δ_le k)⟩
  have hnot := (hδk_sub k hx_thick).2
  simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and] at hnot
  exact hnot j hjk hx

private lemma homeomorph_image_mul {X : Type*} [TopologicalSpace X]
    (a b : X ≃ₜ X) (s : Set X) : (a * b) '' s = a '' (b '' s) :=
  Set.image_comp a b s

end Helpers

/-! ### Section 2: Realignment of Disjoint Jordan Disks -/

section RealignJordanDisks

private lemma complex_linearIndependent_one_I :
    LinearIndependent ℝ ![ (1 : ℂ), Complex.I ] := by
  have heq : ![(1 : ℂ), Complex.I] = (Complex.basisOneI : Fin 2 → ℂ) := by
    ext i; fin_cases i <;> simp [Complex.coe_basisOneI]
  rw [heq]; exact Complex.basisOneI.linearIndependent

private lemma radialShrink_ambientIsotopy (p : ℂ) {r₁ a b r₂ : ℝ}
    (hr₁ : 0 < r₁) (h1a : r₁ < a) (ha2 : a < r₂) (h1b : r₁ < b) (hb2 : b < r₂) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ,
      (∀ (t : I) (z : ℂ), z ∉ closedBall p r₂ → Φ.toContinuousMap (t, z) = z) ∧
      Φ.finalHomeomorph '' closedBall p a = closedBall p b := by
  let R : TauCeti.AmbientIsotopy ℂ := radialBumpIsotopy hr₁ h1a ha2 h1b hb2
  let tr : ℂ ≃ₜ ℂ := Homeomorph.addLeft p
  let Φ : TauCeti.AmbientIsotopy ℂ := R.conj tr
  refine ⟨Φ, fun t z hz ↦ ?_, ?_⟩
  · have hge : r₂ ≤ ‖tr.symm z‖ := by
      have : r₂ < dist z p := not_le.mp fun hle ↦ hz (mem_closedBall.mpr hle)
      rw [dist_eq_norm] at this
      have hsymm : tr.symm z = z - p := neg_add_eq_sub p z
      rw [hsymm]; exact this.le
    rw [AmbientIsotopy.conj_apply, radialBumpIsotopy_fix hr₁ h1a ha2 h1b hb2 t (Or.inr hge),
      tr.apply_symm_apply]
  · have hR_sph : R.finalHomeomorph '' sphere (0 : ℂ) a = sphere (0 : ℂ) b :=
      radialBumpIsotopy_final_sphere hr₁ h1a ha2 h1b hb2
    have htr_sph (r : ℝ) : tr '' sphere (0 : ℂ) r = sphere p r := by
      ext w; constructor
      · rintro ⟨x, hx, rfl⟩; simpa [tr, dist_eq_norm] using hx
      · intro hw; refine ⟨w - p, by simpa [dist_eq_norm] using hw, by simp [tr]⟩
    have hsymm_sph (r : ℝ) : tr.symm '' sphere p r = sphere (0 : ℂ) r := by
      ext w; constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : ‖x - p‖ = r := by simpa [dist_eq_norm] using hx
        have htr : tr.symm x = x - p := neg_add_eq_sub p x
        simpa [htr] using hx'
      · intro hw
        refine ⟨p + w, by simpa [dist_eq_norm] using hw, ?_⟩
        change -p + (p + w) = w
        ring
    have hsphere : Φ.finalHomeomorph '' sphere p a = sphere p b := by
      rw [AmbientIsotopy.finalHomeomorph_conj]
      ext w
      simp only [mem_image, Homeomorph.mul_apply, Homeomorph.inv_apply]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz0 : tr.symm z ∈ sphere (0 : ℂ) a := hsymm_sph a ▸ ⟨z, hz, rfl⟩
        have hw0 : R.finalHomeomorph (tr.symm z) ∈ sphere (0 : ℂ) b :=
          hR_sph ▸ ⟨tr.symm z, hz0, rfl⟩
        exact htr_sph b ▸ ⟨_, hw0, rfl⟩
      · intro hw
        obtain ⟨u, hu, rfl⟩ := htr_sph b ▸ hw
        obtain ⟨v, hv, rfl⟩ := hR_sph ▸ hu
        refine ⟨tr v, htr_sph a ▸ ⟨v, hv, rfl⟩, ?_⟩
        simp
    rw [← filledHull_sphere p (hr₁.trans h1a).le, ← filledHull_sphere p (hr₁.trans h1b).le,
      image_filledHull_homeomorph, hsphere]

/-- Given `n` pairwise disjoint Jordan disks `filledHull (J k)` inside a connected open planar
domain `U ⊆ ℂ` and `n` pairwise disjoint closed balls `Metric.closedBall (c k) (r k) ⊆ U`, there
exists `φ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)` fixing `Uᶜ` and `∞` pointwise and
carrying every `((↑) '' filledHull (J k))` onto `((↑) '' Metric.closedBall (c k) (r k))`. -/
theorem exists_onePointHomeomorph_realign_jordanDisks
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U)
    {n : ℕ}
    (J : Fin n → Set ℂ)
    (hJ_jordan : ∀ k, IsJordanCurve (J k))
    (hJ_sub : ∀ k, filledHull (J k) ⊆ U)
    (hJ_disj : Pairwise fun j k ↦ Disjoint (filledHull (J j)) (filledHull (J k)))
    (c : Fin n → ℂ) (r : Fin n → ℝ)
    (hr : ∀ k, 0 < r k)
    (hB_sub : ∀ k, Metric.closedBall (c k) (r k) ⊆ U)
    (hB_disj : Pairwise fun j k ↦
      Disjoint (Metric.closedBall (c j) (r j)) (Metric.closedBall (c k) (r k))) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      φ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) ∧
      (∀ z : ℂ, z ∉ U → φ (z : OnePoint ℂ) = (z : OnePoint ℂ)) ∧
      φ ∞ = ∞ ∧
      ∀ k : Fin n,
        φ '' (((↑) : ℂ → OnePoint ℂ) '' filledHull (J k)) =
          ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c k) (r k) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, (Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)).one_mem, fun _ _ ↦ rfl, rfl,
      fun k ↦ Fin.elim0 k⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hp_ex : ∀ k : Fin n, ∃ p : ℂ, p ∈ jordanInside (J k) :=
    fun k ↦ (hJ_jordan k).jordanInside_nonempty
  choose p hp_in using hp_ex
  have hδ₀_ex : ∀ k : Fin n, ∃ δ₀ > 0, ball (p k) δ₀ ⊆ jordanInside (J k) :=
    fun k ↦ Metric.isOpen_iff.mp (hJ_jordan k).isOpen_jordanInside (p k) (hp_in k)
  choose δ₀ hδ₀_pos hδ₀_sub using hδ₀_ex
  let ε : Fin n → ℝ := fun k ↦ δ₀ k / 2
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ half_pos (hδ₀_pos k)
  have hε_mid_sub : ∀ k, closedBall (p k) (3 / 2 * ε k) ⊆ jordanInside (J k) := fun k z hz ↦
    hδ₀_sub k (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by dsimp [ε]; linarith [hδ₀_pos k])))
  have hε_sub : ∀ k, closedBall (p k) (ε k) ⊆ jordanInside (J k) := fun k ↦
    (closedBall_subset_closedBall (by linarith [hε_pos k])).trans (hε_mid_sub k)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_U, hδ₁_disj⟩ := exists_pairwise_disjoint_thickening hUo hn_pos
    (fun k ↦ filledHull (J k)) (fun k ↦ (hJ_jordan k).isCompact_filledHull) hJ_sub hJ_disj
  let V : Fin n → Set ℂ := fun k ↦ Metric.thickening δ₁ (filledHull (J k))
  have hV_open : ∀ k, IsOpen (V k) := fun _ ↦ Metric.isOpen_thickening
  have hV_sub_U : ∀ k, V k ⊆ U := fun k ↦
    (Metric.thickening_mono (show δ₁ ≤ 2 * δ₁ by linarith) _).trans (hδ₁_U k)
  have hφ₁_k : ∀ k : Fin n, ∃ φk : OnePoint ℂ ≃ₜ OnePoint ℂ,
      φk ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) ∧
      (∀ x : OnePoint ℂ, x ∉ ((↑) : ℂ → OnePoint ℂ) '' V k → φk x = x) ∧
      φk '' (((↑) : ℂ → OnePoint ℂ) '' filledHull (J k)) =
        ((↑) : ℂ → OnePoint ℂ) '' closedBall (p k) (ε k) := by
    intro k
    have hEnc : JordanStrictlyEncloses (sphere (p k) (ε k)) (J k) := by
      rw [jordanStrictlyEncloses_iff]
      exact sphere_subset_closedBall.trans (hε_sub k)
    have hAnn : closure (jordanAnnulus (sphere (p k) (ε k)) (J k)) ⊆ V k := by
      rw [hEnc.closure_jordanAnnulus (isJordanCurve_sphere (p k) (hε_pos k)) (hJ_jordan k)]
      exact sdiff_subset.trans (Metric.self_subset_thickening hδ₁_pos _)
    obtain ⟨K, Φ, hK_comp, hKV, hΦ_supp, hΦ_img⟩ := exists_ambientIsotopy_complex_nested_jordan
      (hV_open k) (isJordanCurve_sphere (p k) (hε_pos k)) (hJ_jordan k) hEnc hAnn
    have hΦsymm_supp : ∀ (t : I) (z : ℂ), z ∉ K → Φ.symm.toContinuousMap (t, z) = z :=
      fun t z hz ↦ (Φ.isHomeomorph_apply t).injective <| by
        rw [TauCeti.AmbientIsotopy.apply_symm_apply_slice]
        exact (hΦ_supp t z hz).symm
    obtain ⟨φk, hφk_iso, hφk_out, hφk_inf, hφk_coe⟩ :=
      exists_onePointHomeomorph_of_ambientIsotopy_complex_compact hK_comp hKV Φ.symm hΦsymm_supp
    refine ⟨φk, hφk_iso, fun x hx ↦ ?_, ?_⟩
    · induction x using OnePoint.rec with
      | infty => exact hφk_inf
      | coe z => exact hφk_out z fun hzV ↦ hx ⟨z, hzV, rfl⟩
    · have hJk_img : Φ.symm.finalHomeomorph '' J k = sphere (p k) (ε k) := by
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_symm, ← hΦ_img]
        exact Φ.finalHomeomorph.toEquiv.symm_image_image _
      have hFH_img : Φ.symm.finalHomeomorph '' filledHull (J k) = closedBall (p k) (ε k) := by
        rw [image_filledHull_homeomorph, hJk_img, filledHull_sphere (p k) (hε_pos k).le]
      rw [← hFH_img, ← Set.image_comp, ← Set.image_comp]
      ext x; simp only [Set.mem_image, Function.comp_apply]
      exact ⟨fun ⟨z, hz, hzx⟩ ↦ ⟨z, hz, (hφk_coe z).symm.trans hzx⟩,
        fun ⟨z, hz, hzx⟩ ↦ ⟨z, hz, (hφk_coe z).trans hzx⟩⟩
  choose φ₁_fn hφ₁_iso hφ₁_supp hφ₁_img using hφ₁_k
  let V_op : Fin n → Set (OnePoint ℂ) := fun k ↦ ((↑) : ℂ → OnePoint ℂ) '' V k
  have hV_op_disj : Pairwise fun j k ↦ Disjoint (V_op j) (V_op k) := fun j k hjk ↦
    Set.disjoint_image_of_injective OnePoint.coe_injective (hδ₁_disj hjk)
  obtain ⟨φ₁, hφ₁_mem, hφ₁_out, hφ₁_in⟩ := exists_disjoint_support_comp
    (Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)) φ₁_fn V_op hφ₁_iso hV_op_disj hφ₁_supp
  have hφ₁_disk : ∀ k, φ₁ '' (((↑) : ℂ → OnePoint ℂ) '' filledHull (J k)) =
      ((↑) : ℂ → OnePoint ℂ) '' closedBall (p k) (ε k) := fun k ↦ by
    have hsub : ((↑) : ℂ → OnePoint ℂ) '' filledHull (J k) ⊆ V_op k :=
      Set.image_mono (Metric.self_subset_thickening hδ₁_pos _)
    rw [← hφ₁_img k]
    ext x; simp only [Set.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (hφ₁_in k y (hsub hy)).symm.trans hyx⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (hφ₁_in k y (hsub hy)).trans hyx⟩⟩
  have hp_inj : Function.Injective p := fun j k hjk ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hJ_disj hne)
      (jordanInside_subset_filledHull (J j) (hp_in j))
      (hjk ▸ jordanInside_subset_filledHull (J k) (hp_in k))
  have hc_inj : Function.Injective c := fun j k hjk ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hB_disj hne)
      (mem_closedBall_self (hr j).le) (hjk ▸ mem_closedBall_self (hr k).le)
  have hpU : ∀ k, p k ∈ U := fun k ↦ hJ_sub k (jordanInside_subset_filledHull (J k) (hp_in k))
  have hcU : ∀ k, c k ∈ U := fun k ↦ hB_sub k (mem_closedBall_self (hr k).le)
  obtain ⟨ψ, hψ_mem, hψ_pc⟩ := Homeomorph.exists_mem_normedBallPushSubgroup_apply_eq_of_injective
    ⟨1, Complex.I, complex_linearIndependent_one_I⟩ hUo hUc hp_inj hc_inj hpU hcU
  obtain ⟨hψ_iso, hψ_out, hψ_inf⟩ := onePointCongr_mem_of_mem_normedBallPushSubgroup hψ_mem
  have hδ'_ex : ∀ k : Fin n, ∃ δ' > 0, ψ '' closedBall (p k) δ' ⊆ ball (c k) (r k) := by
    intro k
    have hnhd : ψ ⁻¹' ball (c k) (r k) ∈ 𝓝 (p k) :=
      ψ.continuous.continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by rw [hψ_pc k]; exact mem_ball_self (hr k)))
    obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.mp hnhd
    exact ⟨δ' / 2, half_pos hδ', fun _ ⟨w, hw, hwx⟩ ↦
      hwx ▸ hsub (closedBall_subset_ball (half_lt_self hδ') hw)⟩
  choose δ' hδ'_pos hδ'_sub using hδ'_ex
  let ε' : Fin n → ℝ := fun k ↦ min (ε k / 2) (δ' k / 2)
  have hε'_pos : ∀ k, 0 < ε' k := fun k ↦ lt_min (half_pos (hε_pos k)) (half_pos (hδ'_pos k))
  have hε'_lt : ∀ k, ε' k < ε k := fun k ↦ (min_le_left _ _).trans_lt (half_lt_self (hε_pos k))
  have hε'_ball : ∀ k, ψ '' closedBall (p k) (ε' k) ⊆ ball (c k) (r k) := fun k ↦
    (Set.image_mono (closedBall_subset_closedBall ((min_le_right _ _).trans
      (half_lt_self (hδ'_pos k)).le))).trans (hδ'_sub k)
  have hφ₂_k : ∀ k : Fin n, ∃ φk : OnePoint ℂ ≃ₜ OnePoint ℂ,
      φk ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) ∧
      (∀ x : OnePoint ℂ, x ∉ ((↑) : ℂ → OnePoint ℂ) '' filledHull (J k) → φk x = x) ∧
      φk '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (p k) (ε k)) =
        ((↑) : ℂ → OnePoint ℂ) '' closedBall (p k) (ε' k) := by
    intro k
    have hr12 : (3 / 2 : ℝ) * ε k > ε k := by linarith [hε_pos k]
    obtain ⟨Φ, hΦ_supp, hΦ_img⟩ := radialShrink_ambientIsotopy (p k)
      (half_pos (hε'_pos k)) ((half_lt_self (hε'_pos k)).trans (hε'_lt k)) hr12
      (half_lt_self (hε'_pos k)) (by linarith [hε'_lt k, hε_pos k])
    have hK_sub : closedBall (p k) (3 / 2 * ε k) ⊆ filledHull (J k) :=
      (hε_mid_sub k).trans (jordanInside_subset_filledHull (J k))
    obtain ⟨φk, hφk_iso, hφk_out, hφk_inf, hφk_coe⟩ :=
      exists_onePointHomeomorph_of_ambientIsotopy_complex_compact
        (isCompact_closedBall (p k) (3 / 2 * ε k)) hK_sub Φ hΦ_supp
    refine ⟨φk, hφk_iso, fun x hx ↦ ?_, ?_⟩
    · induction x using OnePoint.rec with
      | infty => exact hφk_inf
      | coe z => exact hφk_out z fun hzJ ↦ hx ⟨z, hzJ, rfl⟩
    · rw [← hΦ_img, ← Set.image_comp, ← Set.image_comp]
      ext x; simp only [Set.mem_image, Function.comp_apply]
      exact ⟨fun ⟨z, hz, hzx⟩ ↦ ⟨z, hz, (hφk_coe z).symm.trans hzx⟩,
        fun ⟨z, hz, hzx⟩ ↦ ⟨z, hz, (hφk_coe z).trans hzx⟩⟩
  choose φ₂_fn hφ₂_iso hφ₂_supp hφ₂_img using hφ₂_k
  let J_op : Fin n → Set (OnePoint ℂ) := fun k ↦ ((↑) : ℂ → OnePoint ℂ) '' filledHull (J k)
  have hJ_op_disj : Pairwise fun j k ↦ Disjoint (J_op j) (J_op k) := fun j k hjk ↦
    Set.disjoint_image_of_injective OnePoint.coe_injective (hJ_disj hjk)
  obtain ⟨φ₂, hφ₂_mem, hφ₂_out, hφ₂_in⟩ := exists_disjoint_support_comp
    (Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)) φ₂_fn J_op hφ₂_iso hJ_op_disj hφ₂_supp
  have hφ₂_disk : ∀ k, φ₂ '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (p k) (ε k)) =
      ((↑) : ℂ → OnePoint ℂ) '' closedBall (p k) (ε' k) := fun k ↦ by
    have hsub : ((↑) : ℂ → OnePoint ℂ) '' closedBall (p k) (ε k) ⊆ J_op k :=
      Set.image_mono ((hε_sub k).trans (jordanInside_subset_filledHull (J k)))
    rw [← hφ₂_img k]
    ext x; simp only [Set.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (hφ₂_in k y (hsub hy)).symm.trans hyx⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (hφ₂_in k y (hsub hy)).trans hyx⟩⟩
  let J' : Fin n → Set ℂ := fun k ↦ ψ '' sphere (p k) (ε' k)
  have hJ'_jordan : ∀ k, IsJordanCurve (J' k) := fun k ↦
    (isJordanCurve_sphere (p k) (hε'_pos k)).image_homeomorph ψ
  have hJ'_fh : ∀ k, filledHull (J' k) = ψ '' closedBall (p k) (ε' k) := fun k ↦ by
    rw [← image_filledHull_homeomorph, filledHull_sphere (p k) (hε'_pos k).le]
  obtain ⟨δ₂, hδ₂_pos, hδ₂_U, hδ₂_disj⟩ := exists_pairwise_disjoint_thickening hUo hn_pos
    (fun k ↦ closedBall (c k) (r k)) (fun k ↦ isCompact_closedBall (c k) (r k)) hB_sub hB_disj
  let W : Fin n → Set ℂ := fun k ↦ Metric.thickening δ₂ (closedBall (c k) (r k))
  have hW_open : ∀ k, IsOpen (W k) := fun _ ↦ Metric.isOpen_thickening
  have hW_sub_U : ∀ k, W k ⊆ U := fun k ↦
    (Metric.thickening_mono (show δ₂ ≤ 2 * δ₂ by linarith) _).trans (hδ₂_U k)
  have hφ₄_k : ∀ k : Fin n, ∃ φk : OnePoint ℂ ≃ₜ OnePoint ℂ,
      φk ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) ∧
      (∀ x : OnePoint ℂ, x ∉ ((↑) : ℂ → OnePoint ℂ) '' W k → φk x = x) ∧
      φk '' (((↑) : ℂ → OnePoint ℂ) '' filledHull (J' k)) =
        ((↑) : ℂ → OnePoint ℂ) '' closedBall (c k) (r k) := by
    intro k
    have hEnc : JordanStrictlyEncloses (J' k) (sphere (c k) (r k)) := by
      rw [jordanStrictlyEncloses_iff, jordanInside_sphere (c k) (hr k).le]
      exact (subset_filledHull.trans (hJ'_fh k).subset).trans (hε'_ball k)
    have hAnn : closure (jordanAnnulus (J' k) (sphere (c k) (r k))) ⊆ W k := by
      rw [hEnc.closure_jordanAnnulus (hJ'_jordan k) (isJordanCurve_sphere (c k) (hr k)),
        filledHull_sphere (c k) (hr k).le]
      exact sdiff_subset.trans (Metric.self_subset_thickening hδ₂_pos _)
    obtain ⟨K, Φ, hK_comp, hKW, hΦ_supp, hΦ_img⟩ := exists_ambientIsotopy_complex_nested_jordan
      (hW_open k) (hJ'_jordan k) (isJordanCurve_sphere (c k) (hr k)) hEnc hAnn
    obtain ⟨φk, hφk_iso, hφk_out, hφk_inf, hφk_coe⟩ :=
      exists_onePointHomeomorph_of_ambientIsotopy_complex_compact hK_comp hKW Φ hΦ_supp
    refine ⟨φk, hφk_iso, fun x hx ↦ ?_, ?_⟩
    · induction x using OnePoint.rec with
      | infty => exact hφk_inf
      | coe z => exact hφk_out z fun hzW ↦ hx ⟨z, hzW, rfl⟩
    · have hFH_img : Φ.finalHomeomorph '' filledHull (J' k) = closedBall (c k) (r k) := by
        rw [image_filledHull_homeomorph, hΦ_img, filledHull_sphere (c k) (hr k).le]
      rw [← hFH_img, ← Set.image_comp, ← Set.image_comp]
      ext x; simp only [Set.mem_image, Function.comp_apply]
      exact ⟨fun ⟨z, hz, hzx⟩ ↦ ⟨z, hz, (hφk_coe z).symm.trans hzx⟩,
        fun ⟨z, hz, hzx⟩ ↦ ⟨z, hz, (hφk_coe z).trans hzx⟩⟩
  choose φ₄_fn hφ₄_iso hφ₄_supp hφ₄_img using hφ₄_k
  let W_op : Fin n → Set (OnePoint ℂ) := fun k ↦ ((↑) : ℂ → OnePoint ℂ) '' W k
  have hW_op_disj : Pairwise fun j k ↦ Disjoint (W_op j) (W_op k) := fun j k hjk ↦
    Set.disjoint_image_of_injective OnePoint.coe_injective (hδ₂_disj hjk)
  obtain ⟨φ₄, hφ₄_mem, hφ₄_out, hφ₄_in⟩ := exists_disjoint_support_comp
    (Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)) φ₄_fn W_op hφ₄_iso hW_op_disj hφ₄_supp
  have hφ₄_disk : ∀ k, φ₄ '' (((↑) : ℂ → OnePoint ℂ) '' filledHull (J' k)) =
      ((↑) : ℂ → OnePoint ℂ) '' closedBall (c k) (r k) := fun k ↦ by
    have hsub : ((↑) : ℂ → OnePoint ℂ) '' filledHull (J' k) ⊆ W_op k := by
      refine Set.image_mono ?_
      rw [hJ'_fh k]
      exact (hε'_ball k).trans
        (ball_subset_closedBall.trans (Metric.self_subset_thickening hδ₂_pos _))
    rw [← hφ₄_img k]
    ext x; simp only [Set.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (hφ₄_in k y (hsub hy)).symm.trans hyx⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (hφ₄_in k y (hsub hy)).trans hyx⟩⟩
  let φ : OnePoint ℂ ≃ₜ OnePoint ℂ := φ₄ * (ψ.onePointCongr * (φ₂ * φ₁))
  have hφ₁_U : ∀ z : ℂ, z ∉ U → φ₁ (z : OnePoint ℂ) = (z : OnePoint ℂ) := fun z hzU ↦
    hφ₁_out _ fun k ⟨w, hw, hwz⟩ ↦ hzU (hV_sub_U k (OnePoint.coe_injective hwz ▸ hw))
  have hφ₂_U : ∀ z : ℂ, z ∉ U → φ₂ (z : OnePoint ℂ) = (z : OnePoint ℂ) := fun z hzU ↦
    hφ₂_out _ fun k ⟨w, hw, hwz⟩ ↦ hzU (hJ_sub k (OnePoint.coe_injective hwz ▸ hw))
  have hφ₄_U : ∀ z : ℂ, z ∉ U → φ₄ (z : OnePoint ℂ) = (z : OnePoint ℂ) := fun z hzU ↦
    hφ₄_out _ fun k ⟨w, hw, hwz⟩ ↦ hzU (hW_sub_U k (OnePoint.coe_injective hwz ▸ hw))
  have hφ₁_inf : φ₁ ∞ = ∞ :=
    hφ₁_out ∞ fun k ⟨w, _, hw⟩ ↦ OnePoint.coe_ne_infty w hw
  have hφ₂_inf : φ₂ ∞ = ∞ :=
    hφ₂_out ∞ fun k ⟨w, _, hw⟩ ↦ OnePoint.coe_ne_infty w hw
  have hφ₄_inf : φ₄ ∞ = ∞ :=
    hφ₄_out ∞ fun k ⟨w, _, hw⟩ ↦ OnePoint.coe_ne_infty w hw
  refine ⟨φ, mul_mem hφ₄_mem (mul_mem hψ_iso (mul_mem hφ₂_mem hφ₁_mem)), fun z hzU ↦ ?_, ?_,
    fun k ↦ ?_⟩
  · simp only [φ, Homeomorph.mul_apply, hφ₁_U z hzU, hφ₂_U z hzU, hψ_out z hzU, hφ₄_U z hzU]
  · simp only [φ, Homeomorph.mul_apply, hφ₁_inf, hφ₂_inf, hψ_inf, hφ₄_inf]
  · dsimp only [φ]
    rw [homeomorph_image_mul, homeomorph_image_mul, homeomorph_image_mul,
      hφ₁_disk k, hφ₂_disk k]
    have hψ_img : ψ.onePointCongr '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (p k) (ε' k)) =
        ((↑) : ℂ → OnePoint ℂ) '' filledHull (J' k) := by
      rw [hJ'_fh k, ← Set.image_comp, ← Set.image_comp]
      ext x; simp only [Set.mem_image, Function.comp_apply, Homeomorph.onePointCongr_apply,
        OnePoint.map_some]
    rw [hψ_img, hφ₄_disk k]

end RealignJordanDisks

/-! ### Section 3: Disk Straightening on `OnePoint ℂ` -/

section StraightenDisks

private lemma onePointConj_notMem_isotopyIdentitySubgroup :
    Complex.conjCLE.toHomeomorph.onePointCongr ∉
      Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
  intro hmem
  let E := EuclideanSpace ℝ (Fin 3)
  let v : E := EuclideanSpace.single 2 1
  have hv1 : ‖v‖ = 1 := by
    simpa [v] using EuclideanSpace.orthonormal_single.norm_eq_one (2 : Fin 3)
  have hfin : Module.finrank ℝ E = 2 + 1 := by simp [E]
  let _ : Fact (Module.finrank ℝ E = 2 + 1) := ⟨hfin⟩
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  have he₀_orth : e₀ ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact EuclideanSpace.orthonormal_single.inner_eq_zero (by decide)
  have he₁_orth : e₁ ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact EuclideanSpace.orthonormal_single.inner_eq_zero (by decide)
  let b_orth : Fin 2 → (ℝ ∙ v)ᗮ := ![⟨e₀, he₀_orth⟩, ⟨e₁, he₁_orth⟩]
  have hb_on : Orthonormal ℝ b_orth := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [b_orth, Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue, ↓reduceIte,
        inner_self_eq_norm_sq_to_K, ← Submodule.norm_coe, RCLike.ofReal_real_eq_id, id_eq,
        sq_eq_one_iff]
      exact Or.inl (EuclideanSpace.orthonormal_single.norm_eq_one (0 : Fin 3))
    · simp only [b_orth, e₀, e₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, Submodule.coe_inner,
        zero_ne_one, ↓reduceIte]
      exact EuclideanSpace.orthonormal_single.inner_eq_zero (by decide)
    · simp only [b_orth, e₀, e₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.mk_one, Fin.zero_eta, Fin.isValue, Submodule.coe_inner,
        one_ne_zero, ↓reduceIte]
      exact EuclideanSpace.orthonormal_single.inner_eq_zero (by decide)
    · simp only [b_orth, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one, Fin.isValue,
        ↓reduceIte, inner_self_eq_norm_sq_to_K, ← Submodule.norm_coe, RCLike.ofReal_real_eq_id,
        id_eq, sq_eq_one_iff]
      exact Or.inl (EuclideanSpace.orthonormal_single.norm_eq_one (1 : Fin 3))
  have hfin_orth : Module.finrank ℝ (ℝ ∙ v)ᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    have hspan : Module.finrank ℝ (ℝ ∙ v) = 1 :=
      finrank_span_singleton (fun h0 ↦ by simp [h0] at hv1)
    omega
  let ob : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ v)ᗮ :=
    OrthonormalBasis.mk hb_on (by
      have hli : LinearIndependent ℝ b_orth := hb_on.linearIndependent
      have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (ℝ ∙ v)ᗮ := by simp [hfin_orth]
      simpa only [coe_basisOfLinearIndependentOfCardEqFinrank] using
        (basisOfLinearIndependentOfCardEqFinrank hli hcard).span_eq.ge)
  let ι : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ := Complex.isometryOfOrthonormal ob
  have hι1 : (ι 1 : E) = e₀ := by
    have h := Complex.isometryOfOrthonormal_apply ob 1
    simpa [ι, b_orth, ob, OrthonormalBasis.coe_mk] using congrArg Subtype.val h
  have hιI : (ι Complex.I : E) = e₁ := by
    have h := Complex.isometryOfOrthonormal_apply ob Complex.I
    simpa [ι, b_orth, ob, OrthonormalBasis.coe_mk] using congrArg Subtype.val h
  let K : OnePoint ℂ ≃ₜ sphere (0 : E) 1 :=
    ι.toHomeomorph.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hv1)
  let refl_e₁ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ e₁)ᗮ.reflection
  have hrefl_v : refl_e₁ v = v := by
    apply (Submodule.reflection_eq_self_iff v).mpr
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact EuclideanSpace.orthonormal_single.inner_eq_zero (by decide)
  have hrefl_e₀ : refl_e₁ e₀ = e₀ := by
    apply (Submodule.reflection_eq_self_iff e₀).mpr
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact EuclideanSpace.orthonormal_single.inner_eq_zero (by decide)
  have hrefl_e₁ : refl_e₁ e₁ = -e₁ :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg e₁
  have hι_conj (z : ℂ) : (ι (starRingEnd ℂ z) : E) = refl_e₁ (ι z) := by
    have hz_decomp : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    have hz_conj : starRingEnd ℂ z = z.re • (1 : ℂ) - z.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hz_conj]
    conv_rhs => rw [hz_decomp]
    simp only [map_add, map_neg, map_smul, Submodule.coe_add, Submodule.coe_neg,
      Submodule.coe_smul_of_tower, hι1, hιI, hrefl_e₀, hrefl_e₁, smul_neg, sub_eq_add_neg]
  let R_sph : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
    { toFun := refl_e₁.toLinearIsometry.unitSphereMap
      invFun := refl_e₁.toLinearIsometry.unitSphereMap
      left_inv := fun x ↦ Subtype.ext (by simp [refl_e₁])
      right_inv := fun x ↦ Subtype.ext (by simp [refl_e₁])
      continuous_toFun := refl_e₁.toLinearIsometry.continuous_unitSphereMap
      continuous_invFun := refl_e₁.toLinearIsometry.continuous_unitSphereMap }
  have hR_coe (y : sphere (0 : E) 1) : (R_sph y : E) = refl_e₁ (y : E) :=
    LinearIsometry.coe_unitSphereMap_apply refl_e₁.toLinearIsometry y
  have hconj_eq : K.symm.trans (Complex.conjCLE.toHomeomorph.onePointCongr.trans K) = R_sph := by
    ext1 x
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.onePointCongr_apply]
    obtain ⟨q, rfl⟩ := K.surjective x
    rw [K.symm_apply_apply]
    induction q using OnePoint.rec with
    | infty =>
      apply Subtype.ext
      simp [K, R_sph, TauCeti.coe_onePointHyperplaneHomeoUnitSphere_infty, hrefl_v]
    | coe z =>
      apply Subtype.ext
      have hL : (K (Complex.conjCLE.toHomeomorph.onePointCongr (z : OnePoint ℂ)) : E) =
          ((onePointHyperplaneHomeoUnitSphere hv1 ((ι (Complex.conjCLE z) : (ℝ ∙ v)ᗮ) :
            OnePoint (ℝ ∙ v)ᗮ) : sphere (0 : E) 1) : E) := rfl
      have hR : (R_sph (K (z : OnePoint ℂ)) : E) =
          refl_e₁ ((onePointHyperplaneHomeoUnitSphere hv1 ((ι z : (ℝ ∙ v)ᗮ) :
            OnePoint (ℝ ∙ v)ᗮ) : sphere (0 : E) 1) : E) := hR_coe _
      change (K (Complex.conjCLE.toHomeomorph.onePointCongr (z : OnePoint ℂ)) : E) = _
      rw [hL, hR, TauCeti.coe_onePointHyperplaneHomeoUnitSphere_coe,
        TauCeti.coe_onePointHyperplaneHomeoUnitSphere_coe]
      have hrefl_norm : ‖(ι (Complex.conjCLE z) : (ℝ ∙ v)ᗮ)‖ = ‖(ι z : (ℝ ∙ v)ᗮ)‖ := by
        rw [ι.norm_map, ι.norm_map]; simp
      rw [hrefl_norm]
      simp only [map_smul, map_add, hrefl_v]
      have hι_conj' : (ι (Complex.conjCLE z) : E) = refl_e₁ (ι z) := by
        rw [Complex.conjCLE_apply]; exact hι_conj z
      rw [hι_conj']
  have hmemS : K.symm.trans (Complex.conjCLE.toHomeomorph.onePointCongr.trans K) ∈
      Homeomorph.isotopyIdentitySubgroup (sphere (0 : E) 1) := by
    obtain ⟨Φ, hΦ⟩ := Homeomorph.mem_isotopyIdentitySubgroup_iff.mp hmem
    refine Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ.transport K, ?_⟩
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_transport, hΦ]
    ext x; rfl
  have hhom : ContinuousMap.Homotopic
      (⟨refl_e₁.toLinearIsometry.unitSphereMap, refl_e₁.toLinearIsometry.continuous_unitSphereMap⟩ :
        C(sphere (0 : E) 1, sphere (0 : E) 1)) (ContinuousMap.id _) := by
    have h1 := Homeomorph.homotopic_id_of_mem_isotopyIdentitySubgroup hmemS
    rw [hconj_eq] at h1
    exact h1.symm
  have hdeg : (⟨refl_e₁.toLinearIsometry.unitSphereMap,
      refl_e₁.toLinearIsometry.continuous_unitSphereMap⟩ :
      C(sphere (0 : E) 1, sphere (0 : E) 1)).sphereDegree = 1 :=
    hhom.sphereDegree_eq.trans ContinuousMap.sphereDegree_id
  have hdeg_neg : (⟨refl_e₁.toLinearIsometry.unitSphereMap,
      refl_e₁.toLinearIsometry.continuous_unitSphereMap⟩ :
      C(sphere (0 : E) 1, sphere (0 : E) 1)).sphereDegree = -1 :=
    ContinuousMap.sphereDegree_reflection (v := e₁) (fun h0 ↦ by
      have := congrArg (fun y : E ↦ y 1) h0; simp [e₁] at this)
  omega

private lemma mem_isotopyIdentitySubgroup_extend_closedBall
    (e : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (he : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → e z = z) :
    ∃ a : OnePoint ℂ ≃ₜ OnePoint ℂ,
      a ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) ∧
      a ∞ = ∞ ∧
      (∀ z : ℂ, 1 ≤ ‖z‖ → a (z : OnePoint ℂ) = (z : OnePoint ℂ)) ∧
      (∀ z : closedBall (0 : ℂ) 1, a (z.1 : OnePoint ℂ) = (e z : OnePoint ℂ)) := by
  let f₀ : ℂ ≃ₜ ℂ := e.extendClosedBall he
  let Φalex := f₀.alexanderIsotopy 2 (e.norm_extendClosedBall_sub_le he)
  have hsupp : ∀ (t : I) (z : ℂ), z ∉ closedBall (0 : ℂ) 1 → Φalex.toContinuousMap (t, z) = z :=
    fun t z hz ↦ by
      have h1 : 1 ≤ ‖z‖ := le_of_lt (not_le.mp fun hle ↦ hz (mem_closedBall_zero_iff.mpr hle))
      exact f₀.alexanderIsotopy_apply_of_le_norm 2 _ (fun w hw ↦ e.extendClosedBall_of_one_le he hw)
        t (t.2.2.trans h1)
  obtain ⟨a, ha_iso, ha_out, ha_inf, ha_coe⟩ :=
    exists_onePointHomeomorph_of_ambientIsotopy_complex_compact (isCompact_closedBall 0 1)
      Subset.rfl Φalex hsupp
  refine ⟨a, ha_iso, ha_inf, fun z hz ↦ ?_, fun z ↦ ?_⟩
  · rw [ha_coe, TauCeti.AmbientIsotopy.finalHomeomorph_apply, Homeomorph.alexanderIsotopy_final]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) (e.extendClosedBall_of_one_le he hz)
  · rw [ha_coe, TauCeti.AmbientIsotopy.finalHomeomorph_apply, Homeomorph.alexanderIsotopy_final]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) (e.extendClosedBall_coe he z)

private lemma exists_onePointHomeomorph_collar_straighten_sphere
    (τ : Circle ≃ₜ Circle) (hτ : Homeomorph.circleOrientationHom τ = 1)
    {η' : ℝ} (hη' : 0 < η') :
    ∃ g₁ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      g₁ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) ∧
      g₁ ∞ = ∞ ∧
      (∀ z : ℂ, 1 + η' ≤ ‖z‖ → g₁ (z : OnePoint ℂ) = (z : OnePoint ℂ)) ∧
      (∀ z : ℂ, ∃ w : ℂ, ‖w‖ = ‖z‖ ∧ g₁ (z : OnePoint ℂ) = (w : OnePoint ℂ)) ∧
      (∀ u : Circle, g₁ (u : OnePoint ℂ) = (τ.symm u : OnePoint ℂ)) := by
  obtain ⟨Φ_S, hΦS⟩ := Homeomorph.exists_ambientIsotopy_circle_of_circleOrientationHom_eq_one
    τ.symm (by rw [show τ.symm = τ⁻¹ from rfl, map_inv, hτ, inv_one])
  let Φc := collarCircleIsotopyOnAnnulus (r₁ := 1 / 2) (r₀ := 1) (r₂ := 1 + η')
    (by norm_num) (by norm_num) (by linarith) Φ_S
  have hsupp : ∀ (t : I) (z : ℂ), z ∉ closedBall (0 : ℂ) (1 + η') →
      Φc.toContinuousMap (t, z) = z := fun t z hz ↦
    collarCircleIsotopyOnAnnulus_fix (by norm_num) (by norm_num) (by linarith) Φ_S t
      (Or.inr (le_of_lt (not_le.mp fun hle ↦ hz (mem_closedBall_zero_iff.mpr hle))))
  obtain ⟨g₁, hg₁_iso, hg₁_out, hg₁_inf, hg₁_coe⟩ :=
    exists_onePointHomeomorph_of_ambientIsotopy_complex_compact
      (isCompact_closedBall (0 : ℂ) (1 + η')) Subset.rfl Φc hsupp
  refine ⟨g₁, hg₁_iso, hg₁_inf, fun z hz ↦ ?_, fun z ↦ ?_, fun u ↦ ?_⟩
  · rw [hg₁_coe, TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      collarCircleIsotopyOnAnnulus_fix (by norm_num) (by norm_num) (by linarith) Φ_S 1 (Or.inr hz)]
  · refine ⟨Φc.finalHomeomorph z, ?_, hg₁_coe z⟩
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    exact collarCircleIsotopyOnAnnulus_norm (by norm_num) (by norm_num) (by linarith) Φ_S 1 z
  · rw [hg₁_coe]
    have h1 := collarCircleIsotopyOnAnnulus_final_sphere (r₁ := 1 / 2) (r₀ := 1) (r₂ := 1 + η')
      (by norm_num) (by norm_num) (by linarith) Φ_S u
    simp only [Complex.ofReal_one, one_mul, hΦS] at h1
    exact congrArg ((↑) : ℂ → OnePoint ℂ) h1

private lemma onePoint_interior_closedBall :
    interior (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
      ((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1 := by
  refine Subset.antisymm ?_ (interior_maximal (Set.image_mono ball_subset_closedBall)
    (OnePoint.isOpen_image_coe.mpr isOpen_ball))
  intro x hx
  have hxD : x ∈ ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 := interior_subset hx
  obtain ⟨z, hz, rfl⟩ := hxD
  refine ⟨z, ?_, rfl⟩
  rw [← interior_closedBall (0 : ℂ) one_ne_zero]
  exact mem_interior.mpr ⟨((↑) : ℂ → OnePoint ℂ) ⁻¹'
      interior (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1),
    fun w hw ↦ OnePoint.coe_injective.mem_set_image.mp (interior_subset hw),
    isOpen_interior.preimage OnePoint.continuous_coe, hx⟩

private lemma exists_restrictCircle_of_image_closedBall
    (h : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hD : h '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
      ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) :
    ∃ τ : Circle ≃ₜ Circle,
      ∀ u : Circle, h (u : OnePoint ℂ) = (τ u : OnePoint ℂ) := by
  have hB : h '' (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) =
      ((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1 := by
    rw [← onePoint_interior_closedBall, Homeomorph.image_interior, hD]
  have hS : h '' (((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1) =
      ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 := by
    have heq : ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 =
        (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) \
          (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) := by
      rw [← Set.image_sdiff OnePoint.coe_injective, closedBall_sdiff_ball]
    rw [heq, Set.image_sdiff h.injective, hD, hB]
  let eC : Circle ≃ₜ ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 :=
    (Circle.homeomorphSphere.trans
      (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (sphere (0 : ℂ) 1)))
  let τ : Circle ≃ₜ Circle :=
    (eC.trans ((h.image (((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1)).trans
      (Homeomorph.setCongr hS))).trans eC.symm
  have heC (v : Circle) : (eC v : OnePoint ℂ) = (v : OnePoint ℂ) := by
    change ((Circle.homeomorphSphere v : ℂ) : OnePoint ℂ) = (v : OnePoint ℂ)
    rw [Circle.coe_homeomorphSphere_apply]
  refine ⟨τ, fun u ↦ ?_⟩
  have hmem : h (eC u : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 :=
    hS.subset ⟨(eC u : OnePoint ℂ), (eC u).2, rfl⟩
  have h1 : eC (τ u) = ⟨h (eC u : OnePoint ℂ), hmem⟩ := by
    change eC (eC.symm _) = _
    rw [eC.apply_symm_apply]
    rfl
  rw [← heC (τ u), ← heC u]
  exact (congrArg Subtype.val h1).symm

private lemma restrictClosedBall_of_image_closedBall
    (h : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hD : h '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
      ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) :
    ∃ e : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      ∀ z : closedBall (0 : ℂ) 1, (e z : OnePoint ℂ) = h (z.1 : OnePoint ℂ) := by
  let eD : closedBall (0 : ℂ) 1 ≃ₜ ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (closedBall (0 : ℂ) 1)
  let e : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    (eD.trans ((h.image _).trans (Homeomorph.setCongr hD))).trans eD.symm
  refine ⟨e, fun z ↦ ?_⟩
  have h1 : (eD (e z) : OnePoint ℂ) = h (eD z : OnePoint ℂ) := by
    dsimp only [e]
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, eD.apply_symm_apply]
    rfl
  exact h1

private lemma mem_isotopyIdentitySubgroup_of_fix_sphere_and_disk
    (h : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hD : h '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
      ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)
    (hsph : ∀ z ∈ sphere (0 : ℂ) 1, h (z : OnePoint ℂ) = (z : OnePoint ℂ)) :
    h ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
  obtain ⟨e₁, he₁⟩ := restrictClosedBall_of_image_closedBall h hD
  have he₁_fix : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → e₁ z = z := fun z hz ↦
    Subtype.ext <| OnePoint.coe_injective <|
      (he₁ z).trans (hsph z.1 (mem_sphere_zero_iff_norm.mpr hz))
  obtain ⟨a₁, ha₁_iso, ha₁_inf, ha₁_out, ha₁_in⟩ :=
    mem_isotopyIdentitySubgroup_extend_closedBall e₁ he₁_fix
  let ι : OnePoint ℂ ≃ₜ OnePoint ℂ := OnePoint.unitCircleInversion
  have hι_in_out : ι '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
      (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1)ᶜ := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      simp only [Set.mem_image, Set.mem_compl_iff, not_exists, not_and]
      constructor
      · intro _ z _ hzx; exact OnePoint.coe_ne_infty z hzx
      · intro _
        exact ⟨((0 : ℂ) : OnePoint ℂ), ⟨0, mem_closedBall_self zero_le_one, rfl⟩,
          OnePoint.unitCircleInversion_zero⟩
    | coe w =>
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, hzy⟩ ⟨u, hu, huw⟩
        have hzu : w = u := OnePoint.coe_injective huw.symm
        subst hzu
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hu
        obtain ⟨hz1, hwz⟩ :=
          (OnePoint.unitCircleInversion_coe_eq_coe_iff hw1.le
            (mem_closedBall_zero_iff.mp hz)).mp hzy
        rw [hwz, hz1] at hw1
        linarith
      · intro hnot
        have hw1 : 1 ≤ ‖w‖ := not_lt.mp fun hlt ↦ hnot ⟨w, mem_ball_zero_iff.mpr hlt, rfl⟩
        have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        let z : ℂ := (star w)⁻¹
        have hz1 : ‖z‖ ≤ 1 := by
          rw [norm_inv, norm_star]; exact inv_le_one_of_one_le₀ hw1
        refine ⟨(z : OnePoint ℂ), ⟨z, mem_closedBall_zero_iff.mpr hz1, rfl⟩, ?_⟩
        dsimp only [ι, z]
        rw [OnePoint.unitCircleInversion_coe (inv_ne_zero (star_ne_zero.mpr hw0))]
        simp
  have hB : h '' (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) =
      ((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1 := by
    rw [← onePoint_interior_closedBall, Homeomorph.image_interior, hD]
  have hD' : (ι * h * ι) '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
      ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 := by
    have heq : ι '' (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1)ᶜ =
        ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 := by
      rw [← hι_in_out, ← Set.image_comp]
      ext x; simp [ι]
    rw [mul_assoc, homeomorph_image_mul, homeomorph_image_mul, hι_in_out,
      Homeomorph.image_compl, hB, heq]
  have hsph' : ∀ z ∈ sphere (0 : ℂ) 1, (ι * h * ι) (z : OnePoint ℂ) = (z : OnePoint ℂ) :=
    fun z hz ↦ by
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      rw [Homeomorph.mul_apply, Homeomorph.mul_apply,
        OnePoint.unitCircleInversion_coe_of_norm_eq_one hz1, hsph z hz,
        OnePoint.unitCircleInversion_coe_of_norm_eq_one hz1]
  obtain ⟨e₂, he₂⟩ := restrictClosedBall_of_image_closedBall (ι * h * ι) hD'
  have he₂_fix : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → e₂ z = z := fun z hz ↦
    Subtype.ext <| OnePoint.coe_injective <|
      (he₂ z).trans (hsph' z.1 (mem_sphere_zero_iff_norm.mpr hz))
  obtain ⟨b, hb_iso, hb_inf, hb_out, hb_in⟩ :=
    mem_isotopyIdentitySubgroup_extend_closedBall e₂ he₂_fix
  let a₂ : OnePoint ℂ ≃ₜ OnePoint ℂ := ι * b * ι
  have ha₂_iso : a₂ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
    have hsymm : ι⁻¹ = ι := by
      ext x; exact congrArg (· x) OnePoint.unitCircleInversion_symm
    simpa [a₂, hsymm] using
      (Homeomorph.instNormalIsotopyIdentitySubgroup (OnePoint ℂ)).conj_mem b hb_iso ι
  have ha₂_in : ∀ x ∈ ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1, a₂ x = x := by
    rintro _ ⟨z, hz, rfl⟩
    have hιz : ι (z : OnePoint ℂ) = ∞ ∨
        ∃ w : ℂ, 1 ≤ ‖w‖ ∧ ι (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
      by_cases hz0 : z = 0
      · subst hz0; exact Or.inl OnePoint.unitCircleInversion_zero
      · refine Or.inr ⟨(starRingEnd ℂ z)⁻¹, ?_, OnePoint.unitCircleInversion_coe hz0⟩
        rw [norm_inv, Complex.norm_conj]
        exact (one_le_inv₀ (norm_pos_iff.mpr hz0)).mpr (mem_closedBall_zero_iff.mp hz)
    rw [show a₂ (z : OnePoint ℂ) = ι (b (ι (z : OnePoint ℂ))) from rfl]
    rcases hιz with hinf | ⟨w, hw1, hweq⟩
    · rw [hinf, hb_inf, ← hinf, OnePoint.unitCircleInversion_unitCircleInversion]
    · rw [hweq, hb_out w hw1, ← hweq, OnePoint.unitCircleInversion_unitCircleInversion]
  have ha₂_out : ∀ x ∈ (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)ᶜ, a₂ x = h x := by
    intro x hx
    have hιx : ι x ∈ ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 := by
      have hx' : x ∈ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1)ᶜ := fun hb ↦
        hx (Set.image_mono ball_subset_closedBall hb)
      rw [← hι_in_out] at hx'
      obtain ⟨y, hy, rfl⟩ := hx'
      simpa [ι] using hy
    obtain ⟨z, hz, hzx⟩ := hιx
    rw [show a₂ x = ι (b (ι x)) from rfl, ← hzx, hb_in ⟨z, hz⟩, he₂ ⟨z, hz⟩, hzx]
    simp [ι]
  have ha₁_out_mem : ∀ x ∈ (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)ᶜ, a₁ x = x := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact ha₁_inf
    | coe w =>
      have hw1 : 1 ≤ ‖w‖ := by
        by_contra hlt; push Not at hlt
        exact hx ⟨w, mem_closedBall_zero_iff.mpr hlt.le, rfl⟩
      exact ha₁_out w hw1
  have hmul : a₁ * a₂ = h := Homeomorph.ext fun x ↦ by
    rw [Homeomorph.mul_apply]
    by_cases hx : x ∈ ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [ha₂_in _ ⟨z, hz, rfl⟩, ha₁_in ⟨z, hz⟩, he₁ ⟨z, hz⟩]
    · have hhx : h x ∉ ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 := fun hmem ↦ by
        obtain ⟨y, hy, hyx⟩ := hD ▸ hmem
        exact hx (h.injective hyx ▸ hy)
      rw [ha₂_out x hx, ha₁_out_mem _ hhx]
  rw [← hmul]
  exact mul_mem ha₁_iso ha₂_iso

private lemma image_closedBall_of_norm_preserving (g : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hg_inf : g ∞ = ∞)
    (hg_norm : ∀ z : ℂ, ∃ w : ℂ, ‖w‖ = ‖z‖ ∧ g (z : OnePoint ℂ) = (w : OnePoint ℂ)) :
    g '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
      ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 := by
  ext x; constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨w, hwn, hwg⟩ := hg_norm z
    exact ⟨w, by simpa [hwn] using hz, hwg.symm⟩
  · rintro ⟨z, hz, rfl⟩
    have hsymm : g.symm (z : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 := by
      by_contra hnot
      have hex : g (g.symm (z : OnePoint ℂ)) = (z : OnePoint ℂ) := g.apply_symm_apply _
      generalize hy_eq : g.symm (z : OnePoint ℂ) = y at *
      induction y using OnePoint.rec with
      | infty => exact OnePoint.coe_ne_infty z (hex.symm.trans hg_inf)
      | coe w =>
        obtain ⟨u, hun, hug⟩ := hg_norm w
        have hzu : z = u := OnePoint.coe_injective (hex.symm.trans hug)
        have hw1 : ‖w‖ ≤ 1 := by rw [← hun, ← hzu]; exact mem_closedBall_zero_iff.mp hz
        exact hnot ⟨w, mem_closedBall_zero_iff.mpr hw1, rfl⟩
    exact ⟨g.symm (z : OnePoint ℂ), hsymm, g.apply_symm_apply _⟩

private lemma exists_onePointHomeomorph_straighten_unitDisk
    (f₀ : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hf₀_iso : f₀ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ))
    (hf₀_disk : f₀ '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
      ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)
    {η' : ℝ} (hη' : 0 < η') :
    ∃ g₀ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      g₀ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) ∧
      g₀ ∞ = ∞ ∧
      (∀ z : ℂ, 1 + η' ≤ ‖z‖ → g₀ (z : OnePoint ℂ) = (z : OnePoint ℂ)) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, g₀ (f₀ (z : OnePoint ℂ)) = (z : OnePoint ℂ) := by
  obtain ⟨τ, hτ⟩ := exists_restrictCircle_of_image_closedBall f₀ hf₀_disk
  have horient : Homeomorph.circleOrientationHom τ = 1 := by
    rcases Int.units_eq_one_or (Homeomorph.circleOrientationHom τ) with h1 | hm1
    · exact h1
    · exfalso
      let onePointConj : OnePoint ℂ ≃ₜ OnePoint ℂ := Complex.conjCLE.toHomeomorph.onePointCongr
      let h' : OnePoint ℂ ≃ₜ OnePoint ℂ := onePointConj * f₀
      have hh'_disk : h' '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
          ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 := by
        have hconj_disk : onePointConj '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
            ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 := by
          ext x; simp only [Set.mem_image, onePointConj, Homeomorph.onePointCongr_apply]
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            exact ⟨starRingEnd ℂ z, by simpa using hz, rfl⟩
          · rintro ⟨z, hz, rfl⟩
            exact ⟨(starRingEnd ℂ z : OnePoint ℂ), ⟨starRingEnd ℂ z, by simpa using hz, rfl⟩,
              by simp⟩
        rw [homeomorph_image_mul, hf₀_disk, hconj_disk]
      let τ' : Circle ≃ₜ Circle := Circle.conjHomeomorph * τ
      have hτ' : ∀ u : Circle, h' (u : OnePoint ℂ) = (τ' u : OnePoint ℂ) := fun u ↦ by
        change onePointConj (f₀ (u : OnePoint ℂ)) = _
        rw [hτ u]
        change ((starRingEnd ℂ (τ u : ℂ) : ℂ) : OnePoint ℂ) = _
        rw [Homeomorph.mul_apply, Circle.conjHomeomorph_apply, Circle.coe_inv_eq_conj]
      have horient' : Homeomorph.circleOrientationHom τ' = 1 := by
        rw [show τ' = Circle.conjHomeomorph * τ from rfl, map_mul,
          Homeomorph.circleOrientationHom_conjHomeomorph, hm1]; decide
      obtain ⟨g₁, hg₁_iso, hg₁_inf, -, hg₁_norm, hg₁_sph⟩ :=
        exists_onePointHomeomorph_collar_straighten_sphere τ' horient' zero_lt_one
      let h'' : OnePoint ℂ ≃ₜ OnePoint ℂ := g₁ * h'
      have hh''_disk : h'' '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
          ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 := by
        have hg₁_disk : g₁ '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
            ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 :=
          image_closedBall_of_norm_preserving g₁ hg₁_inf hg₁_norm
        rw [homeomorph_image_mul, hh'_disk, hg₁_disk]
      have hh''_sph : ∀ z ∈ sphere (0 : ℂ) 1, h'' (z : OnePoint ℂ) = (z : OnePoint ℂ) :=
        fun z hz ↦ by
          let u : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
          change g₁ (h' (u : OnePoint ℂ)) = (u : OnePoint ℂ)
          rw [hτ' u, hg₁_sph (τ' u), τ'.symm_apply_apply]
      have hh''_iso : h'' ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) :=
        mem_isotopyIdentitySubgroup_of_fix_sphere_and_disk h'' hh''_disk hh''_sph
      have hconj_iso : onePointConj ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
        have heq : onePointConj = (g₁⁻¹ * h'') * f₀⁻¹ := by dsimp [h'', h']; group
        rw [heq]
        exact mul_mem (mul_mem (inv_mem hg₁_iso) hh''_iso) (inv_mem hf₀_iso)
      exact onePointConj_notMem_isotopyIdentitySubgroup hconj_iso
  obtain ⟨g₁, hg₁_iso, hg₁_inf, hg₁_out, hg₁_norm, hg₁_sph⟩ :=
    exists_onePointHomeomorph_collar_straighten_sphere τ horient hη'
  let h₁ : OnePoint ℂ ≃ₜ OnePoint ℂ := g₁ * f₀
  have hg₁_disk : g₁ '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
      ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 :=
    image_closedBall_of_norm_preserving g₁ hg₁_inf hg₁_norm
  have hh₁_disk : h₁ '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
      ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 := by
    rw [homeomorph_image_mul, hf₀_disk, hg₁_disk]
  have hh₁_sph : ∀ z ∈ sphere (0 : ℂ) 1, h₁ (z : OnePoint ℂ) = (z : OnePoint ℂ) := fun z hz ↦ by
    let u : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
    change g₁ (f₀ (u : OnePoint ℂ)) = (u : OnePoint ℂ)
    rw [hτ u, hg₁_sph (τ u), τ.symm_apply_apply]
  obtain ⟨e, he⟩ := restrictClosedBall_of_image_closedBall h₁ hh₁_disk
  have he_fix : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → e z = z := fun z hz ↦
    Subtype.ext <| OnePoint.coe_injective <|
      (he z).trans (hh₁_sph z.1 (mem_sphere_zero_iff_norm.mpr hz))
  have he_symm_fix : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → e.symm z = z := fun z hz ↦
    e.symm_apply_eq.mpr (he_fix z hz).symm
  obtain ⟨g₂, hg₂_iso, hg₂_inf, hg₂_out, hg₂_in⟩ :=
    mem_isotopyIdentitySubgroup_extend_closedBall e.symm he_symm_fix
  refine ⟨g₂ * g₁, mul_mem hg₂_iso hg₁_iso, ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Homeomorph.mul_apply, hg₁_inf, hg₂_inf]
  · rw [Homeomorph.mul_apply, hg₁_out z hz, hg₂_out z (by linarith)]
  · change g₂ (h₁ (z : OnePoint ℂ)) = (z : OnePoint ℂ)
    rw [← he ⟨z, hz⟩, hg₂_in (e ⟨z, hz⟩), e.symm_apply_apply]

/-- Given `n` pairwise disjoint closed balls `Metric.closedBall (c k) (r k) ⊆ U` in open `U ⊆ ℂ`
and `f ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)` mapping each ball onto itself setwise,
there exists `g ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)` fixing `Uᶜ` and `∞` pointwise
such that `g (f (z : OnePoint ℂ)) = (z : OnePoint ℂ)` for every `z` in every ball. -/
theorem exists_onePointHomeomorph_straighten_disks
    {U : Set ℂ} (hUo : IsOpen U)
    {n : ℕ}
    (c : Fin n → ℂ) (r : Fin n → ℝ)
    (hr : ∀ k, 0 < r k)
    (hB_sub : ∀ k, Metric.closedBall (c k) (r k) ⊆ U)
    (hB_disj : Pairwise fun j k ↦
      Disjoint (Metric.closedBall (c j) (r j)) (Metric.closedBall (c k) (r k)))
    (f : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hf_iso : f ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ))
    (hf_disks : ∀ k : Fin n,
      f '' (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c k) (r k)) =
        ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c k) (r k)) :
    ∃ g : OnePoint ℂ ≃ₜ OnePoint ℂ,
      g ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) ∧
      (∀ z : ℂ, z ∉ U → g (z : OnePoint ℂ) = (z : OnePoint ℂ)) ∧
      g ∞ = ∞ ∧
      ∀ k : Fin n, ∀ z ∈ Metric.closedBall (c k) (r k),
        g (f (z : OnePoint ℂ)) = (z : OnePoint ℂ) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, (Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)).one_mem, fun _ _ ↦ rfl, rfl,
      fun k ↦ Fin.elim0 k⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨δ, hδ_pos, hδ_U, hδ_disj⟩ := exists_pairwise_disjoint_thickening hUo hn_pos
    (fun k ↦ closedBall (c k) (r k)) (fun k ↦ isCompact_closedBall (c k) (r k)) hB_sub hB_disj
  let η : ℝ := δ / 2
  have hη_pos : 0 < η := half_pos hδ_pos
  have hBall_thick : ∀ k : Fin n, closedBall (c k) (r k + η) ⊆
      Metric.thickening δ (closedBall (c k) (r k)) := by
    intro k z hz
    rw [Metric.mem_thickening_iff]
    rw [Metric.mem_closedBall] at hz
    by_cases hzk : dist z (c k) ≤ r k
    · exact ⟨z, mem_closedBall.mpr hzk, by simpa using hδ_pos⟩
    · push Not at hzk
      have hpos : 0 < dist z (c k) := (hr k).trans hzk
      let w : ℂ := c k + ((r k / dist z (c k) : ℝ) : ℂ) * (z - c k)
      have hw_ball : w ∈ closedBall (c k) (r k) := by
        rw [Metric.mem_closedBall, dist_eq_norm, show w - c k =
            ((r k / dist z (c k) : ℝ) : ℂ) * (z - c k) by dsimp [w]; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hr k).le hpos.le),
          ← dist_eq_norm z (c k), div_mul_cancel₀ _ hpos.ne']
      have hzw : dist z w < δ := by
        have hsub : z - w = ((1 - r k / dist z (c k) : ℝ) : ℂ) * (z - c k) := by
          dsimp [w]; push_cast; ring
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr hzk.le)),
          ← dist_eq_norm z (c k), sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
        dsimp [η] at hz
        linarith
      exact ⟨w, hw_ball, hzw⟩
  let V : Fin n → Set (OnePoint ℂ) := fun k ↦
    ((↑) : ℂ → OnePoint ℂ) '' Metric.thickening δ (closedBall (c k) (r k))
  have hV_disj : Pairwise fun j k ↦ Disjoint (V j) (V k) := fun j k hjk ↦
    Set.disjoint_image_of_injective OnePoint.coe_injective (hδ_disj hjk)
  have hg_k : ∀ k : Fin n, ∃ gk : OnePoint ℂ ≃ₜ OnePoint ℂ,
      gk ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) ∧
      (∀ x : OnePoint ℂ, x ∉ V k → gk x = x) ∧
      ∀ z ∈ closedBall (c k) (r k), gk (f (z : OnePoint ℂ)) = (z : OnePoint ℂ) := by
    intro k
    let A : ℂ ≃ₜ ℂ := (Homeomorph.smulOfNeZero (r k) (hr k).ne').trans (Homeomorph.addLeft (c k))
    have hA_apply (z : ℂ) : A z = c k + r k • z := rfl
    have hA_ball (s : ℝ) (hs : 0 ≤ s) : A '' closedBall (0 : ℂ) s = closedBall (c k) (r k * s) := by
      ext w
      simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [dist_eq_norm, hA_apply, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hr k).le]
        exact mul_le_mul_of_nonneg_left hz (hr k).le
      · intro hw
        refine ⟨A.symm w, ?_, A.apply_symm_apply w⟩
        have hsymm : A.symm w = (r k)⁻¹ • (w - c k) := by
          apply A.injective; rw [A.apply_symm_apply, hA_apply, smul_smul,
            mul_inv_cancel₀ (hr k).ne', one_smul, add_sub_cancel]
        rw [hsymm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr k).le),
          ← dist_eq_norm w (c k)]
        rw [inv_mul_le_iff₀ (hr k)]
        exact hw
    have hA_one : A '' closedBall (0 : ℂ) 1 = closedBall (c k) (r k) := by
      simpa using hA_ball 1 zero_le_one
    let f₀ : OnePoint ℂ ≃ₜ OnePoint ℂ := A.onePointCongr.symm * f * A.onePointCongr
    have hf₀_iso : f₀ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
      have heq : f₀ = A.onePointCongr⁻¹ * f * A.onePointCongr := rfl
      rw [heq]
      simpa [mul_assoc] using
        (Homeomorph.instNormalIsotopyIdentitySubgroup (OnePoint ℂ)).conj_mem f hf_iso
          A.onePointCongr⁻¹
    have hA_op (s : ℝ) (hs : 0 ≤ s) :
        A.onePointCongr '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) s) =
          ((↑) : ℂ → OnePoint ℂ) '' closedBall (c k) (r k * s) := by
      rw [← hA_ball s hs, ← Set.image_comp, ← Set.image_comp]
      ext x; simp [Homeomorph.onePointCongr_apply]
    have hA_op_one :
        A.onePointCongr '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
          ((↑) : ℂ → OnePoint ℂ) '' closedBall (c k) (r k) := by
      simpa using hA_op 1 zero_le_one
    have hf₀_disk : f₀ '' (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) =
        ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1 := by
      dsimp only [f₀]
      rw [mul_assoc, homeomorph_image_mul, homeomorph_image_mul, hA_op_one, hf_disks k,
        ← hA_op_one]
      ext x; simp
    let η' : ℝ := η / r k
    have hη' : 0 < η' := div_pos hη_pos (hr k)
    obtain ⟨g₀, hg₀_iso, hg₀_inf, hg₀_out, hg₀_fix⟩ :=
      exists_onePointHomeomorph_straighten_unitDisk f₀ hf₀_iso hf₀_disk hη'
    let gk : OnePoint ℂ ≃ₜ OnePoint ℂ := A.onePointCongr * g₀ * A.onePointCongr.symm
    have hgk_iso : gk ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
      have heq : gk = A.onePointCongr * g₀ * A.onePointCongr⁻¹ := rfl
      rw [heq]
      exact (Homeomorph.instNormalIsotopyIdentitySubgroup (OnePoint ℂ)).conj_mem g₀ hg₀_iso
        A.onePointCongr
    refine ⟨gk, hgk_iso, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · induction x using OnePoint.rec with
      | infty =>
        change A.onePointCongr (g₀ (A.onePointCongr.symm ∞)) = ∞
        have hsymm_inf : A.onePointCongr.symm ∞ = ∞ :=
          A.onePointCongr.symm_apply_eq.mpr (by simp)
        rw [hsymm_inf, hg₀_inf]; simp
      | coe z =>
        have hnot_ball : z ∉ closedBall (c k) (r k + η) := fun hmem ↦
          hx ⟨z, hBall_thick k hmem, rfl⟩
        have hnorm : 1 + η' ≤ ‖A.symm z‖ := by
          have hlt : r k + η < dist z (c k) :=
            not_le.mp fun hle ↦ hnot_ball (mem_closedBall.mpr hle)
          have hsymm : A.symm z = (r k)⁻¹ • (z - c k) := by
            apply A.injective; rw [A.apply_symm_apply, hA_apply, smul_smul,
              mul_inv_cancel₀ (hr k).ne', one_smul, add_sub_cancel]
          rw [hsymm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr k).le),
            ← dist_eq_norm z (c k), inv_mul_eq_div, le_div_iff₀ (hr k)]
          dsimp [η']
          have hmul : (1 + η / r k) * r k = r k + η := by field_simp [(hr k).ne']
          linarith
        have hsymm_coe : A.onePointCongr.symm (z : OnePoint ℂ) = (A.symm z : OnePoint ℂ) :=
          A.onePointCongr.symm_apply_eq.mpr (by simp)
        change A.onePointCongr (g₀ (A.onePointCongr.symm (z : OnePoint ℂ))) = (z : OnePoint ℂ)
        rw [hsymm_coe, hg₀_out _ hnorm]
        simp
    · have hz0 : A.symm z ∈ closedBall (0 : ℂ) 1 := by
        rw [← hA_one] at hz
        obtain ⟨w, hw, hwz⟩ := hz
        rwa [← hwz, A.symm_apply_apply]
      have hf_eq : f (z : OnePoint ℂ) = A.onePointCongr (f₀ (A.symm z : OnePoint ℂ)) := by
        have h1 : A.onePointCongr (A.symm z : OnePoint ℂ) = (z : OnePoint ℂ) := by
          simp
        dsimp only [f₀]
        rw [Homeomorph.mul_apply, Homeomorph.mul_apply, h1, A.onePointCongr.apply_symm_apply]
      change A.onePointCongr (g₀ (A.onePointCongr.symm (f (z : OnePoint ℂ)))) = (z : OnePoint ℂ)
      rw [hf_eq, A.onePointCongr.symm_apply_apply, hg₀_fix _ hz0]
      simp
  choose gk_fn hgk_iso hgk_supp hgk_fix using hg_k
  obtain ⟨g, hg_mem, hg_out, hg_in⟩ := exists_disjoint_support_comp
    (Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)) gk_fn V hgk_iso hV_disj hgk_supp
  have hU_sub : ∀ k, Metric.thickening δ (closedBall (c k) (r k)) ⊆ U := fun k ↦
    (Metric.thickening_mono (show δ ≤ 2 * δ by linarith) _).trans (hδ_U k)
  refine ⟨g, hg_mem, fun z hzU ↦ ?_, ?_, fun k z hz ↦ ?_⟩
  · exact hg_out _ fun k ⟨w, hw, hwz⟩ ↦ hzU (hU_sub k (OnePoint.coe_injective hwz ▸ hw))
  · exact hg_out ∞ fun k ⟨w, _, hw⟩ ↦ OnePoint.coe_ne_infty w hw
  · have hfz : f (z : OnePoint ℂ) ∈ V k := by
      have h1 : f (z : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' closedBall (c k) (r k) :=
        (hf_disks k) ▸ ⟨(z : OnePoint ℂ), ⟨z, hz, rfl⟩, rfl⟩
      exact Set.image_mono (Metric.self_subset_thickening hδ_pos _) h1
    rw [hg_in k _ hfz, hgk_fix k z hz]

end StraightenDisks

end TopologicalSpace
