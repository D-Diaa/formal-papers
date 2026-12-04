module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.CurveOppCollars

import PaperLib.Topology.SurfaceMappingClass.PantsGeodesic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Opposite-Sign Crossing Surgery and Intersection Reduction

Completes the intersection-number reduction step for relative non-separating curve chains on
`TopologicalSpace.HyperbolicSurface g hg` (`2 ≤ g`):

1. `TopologicalSpace.exists_nonSeparatingRel_inter_oppSign`: when the first two crossings
   `cb.j₀` and `cb.j₁` along `β` have opposite crossing signs, constructs two embedded collars
   `e₁, e₂` bounding a pair of pants `P = S_A ∪ S_B` on one side of `A`, applies
   `isConnected_compl_union_of_pants_boundary` to choose a non-separating core curve `γ` disjoint
   from `A` and `F` with `(geodesicSet hg γ ∩ geodesicSet hg β).ncard ≤ k - 2 < k`.
2. `TopologicalSpace.exists_nonSeparatingRel_inter_lt`: combined intersection-number reduction
   dispatching to `exists_nonSeparatingRel_inter_sameSign` or
   `exists_nonSeparatingRel_inter_oppSign`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

section OppSignSurgery

open OppSignCollar

variable {g : ℕ} {hg : 2 ≤ g}
  {F : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
  {α β : EssentialCurveClass (HyperbolicSurface g hg)}

private lemma hosc_sA (cb : CrossingBoxes hg F α β) (i : Fin cb.k) {r ρ : ℝ}
    (hr : |r| ≤ 2 * cb.ε) (hρ : |ρ| ≤ 2 * cb.δ) :
    |cb.sABox i r ρ - cb.sA i| < cb.dA :=
  (cb.hosc i (r, ρ) hr hρ).1

private lemma hosc_sB (cb : CrossingBoxes hg F α β) (i : Fin cb.k) {r ρ : ℝ}
    (hr : |r| ≤ 2 * cb.ε) (hρ : |ρ| ≤ 2 * cb.δ) :
    |cb.sBBox i r ρ - cb.tB i| < cb.dB :=
  (cb.hosc i (r, ρ) hr hρ).2

private lemma isOpenMap_cA (cb : CrossingBoxes hg F α β) :
    IsOpenMap (fun p : ℝ × ℝ ↦ cb.cA p.1 p.2) :=
  (isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap.comp
    (geodesicCoordsHomeo cb.hA).symm.isOpenMap

private lemma isOpenMap_cB (cb : CrossingBoxes hg F α β) :
    IsOpenMap (fun p : ℝ × ℝ ↦ cb.cB p.1 p.2) :=
  (isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap.comp
    (geodesicCoordsHomeo cb.hB).symm.isOpenMap

private def SA (cb : CrossingBoxes hg F α β) : Set (HyperbolicSurface g hg) :=
  (fun p : ℝ × ℝ ↦ cb.cA p.1 p.2) '' {p : ℝ × ℝ | 0 < cb.σ₀ * p.2 ∧ cb.σ₀ * p.2 < cb.ε}

private def Hopp (cb : CrossingBoxes hg F α β) : Set (HyperbolicSurface g hg) :=
  (fun p : ℝ × ℝ ↦ cb.cA p.1 p.2) '' {p : ℝ × ℝ | -cb.ε < cb.σ₀ * p.2 ∧ cb.σ₀ * p.2 < 0}

private def ΩB (cb : CrossingBoxes hg F α β) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.2| < cb.δ ∧
    cb.sBBox cb.j₀ (cb.σ₀ * (cb.ε / 2)) p.2 < p.1 ∧
    p.1 < cb.sBBox cb.j₁ (cb.σ₀ * (cb.ε / 2)) p.2}

private def SB (cb : CrossingBoxes hg F α β) : Set (HyperbolicSurface g hg) :=
  (fun p : ℝ × ℝ ↦ cb.cB p.1 p.2) '' ΩB cb

private lemma SA_mem_iff {cb : CrossingBoxes hg F α β} {x : HyperbolicSurface g hg} :
    x ∈ SA cb ↔ ∃ s r : ℝ, 0 < cb.σ₀ * r ∧ cb.σ₀ * r < cb.ε ∧ cb.cA s r = x := by
  simp [SA, Prod.exists, and_assoc]

private lemma Hopp_mem_iff {cb : CrossingBoxes hg F α β} {x : HyperbolicSurface g hg} :
    x ∈ Hopp cb ↔ ∃ s r : ℝ, -cb.ε < cb.σ₀ * r ∧ cb.σ₀ * r < 0 ∧ cb.cA s r = x := by
  simp [Hopp, Prod.exists, and_assoc]

private lemma abs_lt_2ε_of_σ_mul {cb : CrossingBoxes hg F α β} {r : ℝ}
    (h1 : -cb.ε ≤ cb.σ₀ * r) (h2 : cb.σ₀ * r ≤ cb.ε) : |r| < 2 * cb.ε := by
  have hr : |r| = |cb.σ₀ * r| := by rw [abs_mul, cb.abs_σ₀, one_mul]
  rw [hr]; linarith [abs_le.mpr ⟨h1, h2⟩, cb.hε_pos]

private lemma pants_basic (cb : CrossingBoxes hg F α β) (hopp : cb.sgn cb.j₀ ≠ cb.sgn cb.j₁) :
    IsOpen (SA cb ∪ SB cb) ∧ IsConnected (SA cb ∪ SB cb) ∧
    (SA cb ∪ SB cb) ⊆ (geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ ∧
    IsOpen (Hopp cb) ∧ Hopp cb ⊆ (geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ ∧
    Disjoint (SA cb ∪ SB cb) (Hopp cb) ∧
    geodesicSet hg α ⊆ closure (SA cb ∪ SB cb) ∧ geodesicSet hg α ⊆ closure (Hopp cb) := by
  have hσ₁ : cb.σ₁ = cb.σ₀ := σ₁_eq_of_opp cb hopp
  have hSA_open : IsOpen (SA cb) := isOpenMap_cA cb _ <|
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
      (isOpen_lt (continuous_const.mul continuous_snd) continuous_const)
  have hH_open : IsOpen (Hopp cb) := isOpenMap_cA cb _ <|
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
      (isOpen_lt (continuous_const.mul continuous_snd) continuous_const)
  have hΩB_open : IsOpen (ΩB cb) := by
    have h1 : IsOpen {p : ℝ × ℝ | |p.2| < cb.δ} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have h2 : IsOpen {p : ℝ × ℝ | cb.sBBox cb.j₀ (cb.σ₀ * (cb.ε / 2)) p.2 < p.1} :=
      isOpen_lt ((cb.continuous_sBBox cb.j₀).comp (continuous_const.prodMk continuous_snd))
        continuous_fst
    have h3 : IsOpen {p : ℝ × ℝ | p.1 < cb.sBBox cb.j₁ (cb.σ₀ * (cb.ε / 2)) p.2} :=
      isOpen_lt continuous_fst
        ((cb.continuous_sBBox cb.j₁).comp (continuous_const.prodMk continuous_snd))
    exact h1.inter (h2.inter h3)
  have hSB_open : IsOpen (SB cb) := isOpenMap_cB cb _ hΩB_open
  have hSA_conn : IsConnected (SA cb) := by
    have hstrip : {p : ℝ × ℝ | 0 < cb.σ₀ * p.2 ∧ cb.σ₀ * p.2 < cb.ε} =
        Set.univ ×ˢ ((fun t : ℝ ↦ cb.σ₀ * t) '' Set.Ioo 0 cb.ε) := by
      ext ⟨s, r⟩
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_image,
        Set.mem_Ioo]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨cb.σ₀ * r, ⟨h1, h2⟩, ?_⟩
        rw [← mul_assoc, cb.σ₀_sq, one_mul]
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
        rw [← mul_assoc, cb.σ₀_sq, one_mul]; exact ⟨h1, h2⟩
    rw [SA, hstrip]
    exact (isConnected_univ.prod ((isConnected_Ioo cb.hε_pos).image _
      (continuous_const.mul continuous_id).continuousOn)).image _ cb.continuous_cA.continuousOn
  have hgapB : 4 * cb.dB < cb.tB cb.j₁ - cb.tB cb.j₀ := by
    have h := cb.hdB_gap cb.j₁ cb.j₀ cb.j₀_ne_j₁.symm 0
    rw [Int.cast_zero, zero_mul, add_zero, abs_of_pos (sub_pos.mpr cb.tB_j₀_lt_j₁)] at h; exact h
  have hε2 : |cb.σ₀ * (cb.ε / 2)| ≤ 2 * cb.ε := by
    rw [abs_mul, cb.abs_σ₀, one_mul, abs_of_pos (half_pos cb.hε_pos)]; linarith [cb.hε_pos]
  let smid : ℝ := (cb.tB cb.j₀ + cb.tB cb.j₁) / 2
  have hmid_in : ∀ ρ : ℝ, |ρ| < cb.δ → (smid, ρ) ∈ ΩB cb := fun ρ hρ ↦ by
    have hρ2 : |ρ| ≤ 2 * cb.δ := by linarith [cb.hδ_pos]
    have h0 := hosc_sB cb cb.j₀ hε2 hρ2
    have h1 := hosc_sB cb cb.j₁ hε2 hρ2
    refine ⟨hρ, ?_, ?_⟩
    · change cb.sBBox cb.j₀ (cb.σ₀ * (cb.ε / 2)) ρ < smid
      dsimp only [smid]; linarith [(abs_lt.mp h0).2, hgapB, cb.hdB_pos]
    · change smid < cb.sBBox cb.j₁ (cb.σ₀ * (cb.ε / 2)) ρ
      dsimp only [smid]; linarith [(abs_lt.mp h1).1, hgapB, cb.hdB_pos]
  have hΩB_conn : IsConnected (ΩB cb) := by
    have h0_in : (smid, 0) ∈ ΩB cb := hmid_in 0 (by simp [cb.hδ_pos])
    refine isConnected_iff_connectedSpace.mpr ?_
    have : PathConnectedSpace (ΩB cb) := by
      refine ⟨⟨⟨(smid, 0), h0_in⟩⟩, fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_⟩
      have hto : ∀ a : ΩB cb, Joined a ⟨(smid, 0), h0_in⟩ := fun ⟨a, ha⟩ ↦ by
        have h1 : Joined (⟨a, ha⟩ : ΩB cb) ⟨(smid, a.2), hmid_in a.2 ha.1⟩ := by
          have hm := hmid_in a.2 ha.1
          have hm1 : cb.sBBox cb.j₀ (cb.σ₀ * (cb.ε / 2)) a.2 < smid := hm.2.1
          have hm2 : smid < cb.sBBox cb.j₁ (cb.σ₀ * (cb.ε / 2)) a.2 := hm.2.2
          have hmem1 : ∀ t : I, ((1 - (t : ℝ)) * a.1 + (t : ℝ) * smid, a.2) ∈ ΩB cb := fun t ↦ by
            change |a.2| < cb.δ ∧ cb.sBBox cb.j₀ (cb.σ₀ * (cb.ε / 2)) a.2 <
                (1 - (t : ℝ)) * a.1 + (t : ℝ) * smid ∧
              (1 - (t : ℝ)) * a.1 + (t : ℝ) * smid < cb.sBBox cb.j₁ (cb.σ₀ * (cb.ε / 2)) a.2
            exact ⟨ha.1,
              by linarith [mul_le_mul_of_nonneg_left (min_le_left a.1 smid) (sub_nonneg.mpr t.2.2),
                mul_le_mul_of_nonneg_left (min_le_right a.1 smid) t.2.1, lt_min ha.2.1 hm1],
              by linarith [mul_le_mul_of_nonneg_left (le_max_left a.1 smid) (sub_nonneg.mpr t.2.2),
                mul_le_mul_of_nonneg_left (le_max_right a.1 smid) t.2.1, max_lt ha.2.2 hm2]⟩
          exact ⟨{ toFun := fun t ↦ ⟨((1 - (t : ℝ)) * a.1 + (t : ℝ) * smid, a.2), hmem1 t⟩
                   continuous_toFun := (((continuous_const.sub continuous_subtype_val).mul
                     continuous_const).add (continuous_subtype_val.mul continuous_const)).prodMk
                     continuous_const |>.subtype_mk hmem1
                   source' := Subtype.ext (by simp)
                   target' := Subtype.ext (by simp) }⟩
        have h2 : Joined (⟨(smid, a.2), hmid_in a.2 ha.1⟩ : ΩB cb)
            ⟨(smid, 0), h0_in⟩ := by
          have hmem2 : ∀ t : I, (smid, (1 - (t : ℝ)) * a.2) ∈ ΩB cb := fun t ↦ by
            refine hmid_in _ ?_
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
            exact (mul_le_of_le_one_left (abs_nonneg a.2) (by linarith [t.2.1])).trans_lt ha.1
          exact ⟨{ toFun := fun t ↦ ⟨(smid, (1 - (t : ℝ)) * a.2), hmem2 t⟩
                   continuous_toFun := (continuous_const.prodMk
                     ((continuous_const.sub continuous_subtype_val).mul
                       continuous_const)).subtype_mk hmem2
                   source' := Subtype.ext (by simp)
                   target' := Subtype.ext (by simp) }⟩
        exact h1.trans h2
      exact (hto ⟨p, hp⟩).trans (hto ⟨q, hq⟩).symm
    infer_instance
  have hSB_conn : IsConnected (SB cb) := hΩB_conn.image _ cb.continuous_cB.continuousOn
  have hSASB_inter : (SA cb ∩ SB cb).Nonempty := by
    let p_in := hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ (cb.σ₀ * (3 * cb.ε / 4), 0))
    refine ⟨p_in, ?_, ?_⟩
    · rw [SA_mem_iff]
      refine ⟨cb.sABox cb.j₀ (cb.σ₀ * (3 * cb.ε / 4)) 0, cb.σ₀ * (3 * cb.ε / 4), ?_, ?_,
        (cb.proj_Phi_eq_cA cb.j₀ _ _).symm⟩
      · rw [← mul_assoc, cb.σ₀_sq, one_mul]; linarith [cb.hε_pos]
      · rw [← mul_assoc, cb.σ₀_sq, one_mul]; linarith [cb.hε_pos]
    · refine ⟨(cb.sBBox cb.j₀ (cb.σ₀ * (3 * cb.ε / 4)) 0, 0), ⟨by simp [cb.hδ_pos], ?_, ?_⟩,
        (cb.proj_Phi_eq_cB cb.j₀ _ _).symm⟩
      · exact cb.strictMono_sB_j₀ 0 (by linarith [cb.hε_pos])
      · have hε34 : |cb.σ₀ * (3 * cb.ε / 4)| ≤ 2 * cb.ε := by
          rw [abs_mul, cb.abs_σ₀, one_mul, abs_of_pos (by linarith [cb.hε_pos])]
          linarith [cb.hε_pos]
        have h0δ : |(0 : ℝ)| ≤ 2 * cb.δ := by rw [abs_zero]; linarith [cb.hδ_pos]
        have h0 := hosc_sB cb cb.j₀ hε34 h0δ
        have h1 := hosc_sB cb cb.j₁ hε2 h0δ
        change cb.sBBox cb.j₀ (cb.σ₀ * (3 * cb.ε / 4)) 0 < cb.sBBox cb.j₁ (cb.σ₀ * (cb.ε / 2)) 0
        linarith [(abs_lt.mp h0).2, (abs_lt.mp h1).1, hgapB, cb.hdB_pos]
  have hSA_sub : SA cb ⊆ (geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ := by
    intro x hx
    obtain ⟨s, r, h1, h2, rfl⟩ := SA_mem_iff.mp hx
    have hr_lt := abs_lt_2ε_of_σ_mul (by linarith [cb.hε_pos]) h2.le
    rintro (hxA | hxK)
    · rw [cb.cA_mem_A_iff s hr_lt] at hxA; rw [hxA, mul_zero] at h1; linarith
    · exact cb.hUA_sub (cb.cA_mem_collarA s hr_lt) hxK
  have hSB_sub : SB cb ⊆ (geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ := by
    rintro _ ⟨⟨s, ρ⟩, ⟨hρ, hs0, hs1⟩, rfl⟩
    dsimp only at hρ hs0 hs1
    have hρ_lt : |ρ| < 2 * cb.δ := by linarith [cb.hδ_pos]
    rintro (hxA | hxK)
    · rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def] at hxA
      obtain ⟨_, ⟨sA', rfl⟩, hsA'⟩ := hxA
      have heq : cb.cA sA' 0 = cb.cB s ρ := by
        rw [cb.cA_eq_proj_geodesicCoordInv, geodesicCoordInv_zero]; exact hsA'
      obtain ⟨i, -, ⟨n, hn⟩, -⟩ := cb.cA_eq_cB_box (by simp [cb.hε_pos]) hρ_lt heq
      have h0 := hosc_sB cb cb.j₀ hε2 hρ_lt.le
      have h1 := hosc_sB cb cb.j₁ hε2 hρ_lt.le
      obtain ⟨hi, hn0⟩ := cb.sBBox_in_window_imp_j0_or_j1 (by simp [cb.hε_pos.le]) hρ_lt.le
        (by linarith [(abs_lt.mp h0).1, cb.hdB_pos])
        (by linarith [(abs_lt.mp h1).2, cb.hdB_pos]) hn
      rw [hn0, Int.cast_zero, zero_mul] at hn
      rcases hi with rfl | rfl
      · have hlt := cb.strictMono_sB_j₀ ρ (half_pos cb.hε_pos)
        dsimp only at hlt; simp only [mul_zero] at hlt; linarith
      · have hlt := cb.strictAnti_sB_j₁ ρ (half_pos cb.hε_pos)
        dsimp only at hlt; rw [hσ₁, mul_zero] at hlt; linarith
    · exact cb.hUB_sub (cb.cB_mem_collarB s hρ_lt) hxK
  have hH_sub : Hopp cb ⊆ (geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ := by
    intro x hx
    obtain ⟨s, r, h1, h2, rfl⟩ := Hopp_mem_iff.mp hx
    have hr_lt := abs_lt_2ε_of_σ_mul h1.le (by linarith [cb.hε_pos])
    rintro (hxA | hxK)
    · rw [cb.cA_mem_A_iff s hr_lt] at hxA; rw [hxA, mul_zero] at h2; linarith
    · exact cb.hUA_sub (cb.cA_mem_collarA s hr_lt) hxK
  have hPH_disj : Disjoint (SA cb ∪ SB cb) (Hopp cb) := by
    rw [Set.disjoint_union_left]
    refine ⟨Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_, Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_⟩
    · obtain ⟨s1, r1, h1a, h1b, rfl⟩ := SA_mem_iff.mp hx1
      obtain ⟨s2, r2, h2a, h2b, heq⟩ := Hopp_mem_iff.mp hx2
      have hr1 := abs_lt_2ε_of_σ_mul (by linarith [cb.hε_pos]) h1b.le
      have hr2 := abs_lt_2ε_of_σ_mul h2a.le (by linarith [cb.hε_pos])
      have hreq := ((cb.cA_eq_iff hr1 hr2).mp heq.symm).1
      rw [hreq] at h1a; linarith
    · rcases hx1 with ⟨⟨s, ρ⟩, ⟨hρ, hs0, hs1⟩, rfl⟩
      dsimp only at hρ hs0 hs1
      obtain ⟨s2, r2, h2a, h2b, heq⟩ := Hopp_mem_iff.mp hx2
      have hr2 := abs_lt_2ε_of_σ_mul h2a.le (by linarith [cb.hε_pos])
      have hρ_lt : |ρ| < 2 * cb.δ := by linarith [cb.hδ_pos]
      obtain ⟨i, -, ⟨n, hn⟩, -⟩ := cb.cA_eq_cB_box hr2 hρ_lt heq
      have h0 := hosc_sB cb cb.j₀ hε2 hρ_lt.le
      have h1 := hosc_sB cb cb.j₁ hε2 hρ_lt.le
      obtain ⟨hi, hn0⟩ := cb.sBBox_in_window_imp_j0_or_j1 hr2.le hρ_lt.le
        (by linarith [(abs_lt.mp h0).1, cb.hdB_pos])
        (by linarith [(abs_lt.mp h1).2, cb.hdB_pos]) hn
      rw [hn0, Int.cast_zero, zero_mul] at hn
      have hr2_eq : r2 = cb.σ₀ * (cb.σ₀ * r2) := by rw [← mul_assoc, cb.σ₀_sq, one_mul]
      rcases hi with rfl | rfl
      · have hlt := cb.strictMono_sB_j₀ ρ (by linarith [cb.hε_pos] : cb.σ₀ * r2 < cb.ε / 2)
        dsimp only at hlt; rw [← hr2_eq] at hlt; linarith
      · have hlt := cb.strictAnti_sB_j₁ ρ (by linarith [cb.hε_pos] : cb.σ₀ * r2 < cb.ε / 2)
        dsimp only at hlt; rw [hσ₁, ← hr2_eq] at hlt; linarith
  have hA_cl_dir : ∀ (sgnR : ℝ), sgnR = 1 ∨ sgnR = -1 →
      geodesicSet hg α ⊆ closure ((fun p : ℝ × ℝ ↦ cb.cA p.1 p.2) ''
        {p : ℝ × ℝ | 0 < sgnR * (cb.σ₀ * p.2) ∧ sgnR * (cb.σ₀ * p.2) < cb.ε}) := by
    intro sgnR hsgn x hxA
    rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def] at hxA
    obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := hxA
    have hx_eq : hyperbolicSurfaceProj g hg
        (geodesicLine (hyperbolicAxisFrame g hg (geodesicRep hg α).γ
          (geodesicRep hg α).mem (geodesicRep hg α).ne_one) s) = cb.cA s 0 := by
      rw [cb.cA_eq_proj_geodesicCoordInv, geodesicCoordInv_zero]
    rw [hx_eq, _root_.mem_closure_iff]
    intro U hU hxU
    have htend0 : Tendsto (fun n : ℕ ↦ sgnR * cb.σ₀ * (cb.ε / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ cb.ε / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := sgnR * cb.σ₀)).mul h1
    have hlim : Tendsto (fun n : ℕ ↦ cb.cA s (sgnR * cb.σ₀ * (cb.ε / ((n : ℝ) + 2))))
        atTop (𝓝 (cb.cA s 0)) :=
      (cb.continuous_cA.tendsto (s, 0)).comp (tendsto_const_nhds.prodMk_nhds htend0)
    obtain ⟨n, hnU⟩ := (hlim.eventually (hU.mem_nhds hxU)).exists
    refine ⟨cb.cA s (sgnR * cb.σ₀ * (cb.ε / ((n : ℝ) + 2))), hnU,
      (s, sgnR * cb.σ₀ * (cb.ε / ((n : ℝ) + 2))), ?_, rfl⟩
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < cb.ε / ((n : ℝ) + 2) := div_pos cb.hε_pos (by linarith)
    have hdiv_lt : cb.ε / ((n : ℝ) + 2) < cb.ε :=
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith [cb.hε_pos])
    have hsq : sgnR * (cb.σ₀ * (sgnR * cb.σ₀ * (cb.ε / ((n : ℝ) + 2)))) =
        cb.ε / ((n : ℝ) + 2) := by
      have hs1 : sgnR * sgnR = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      calc _ = (sgnR * sgnR) * (cb.σ₀ * cb.σ₀) * (cb.ε / ((n : ℝ) + 2)) := by ring
        _ = cb.ε / ((n : ℝ) + 2) := by rw [hs1, cb.σ₀_sq, one_mul, one_mul]
    exact ⟨by rw [hsq]; exact hdiv_pos, by rw [hsq]; exact hdiv_lt⟩
  have hA_clP : geodesicSet hg α ⊆ closure (SA cb ∪ SB cb) := by
    refine (hA_cl_dir 1 (Or.inl rfl)).trans ?_
    exact closure_mono (by simp [SA])
  have hA_clH : geodesicSet hg α ⊆ closure (Hopp cb) := by
    refine (hA_cl_dir (-1) (Or.inr rfl)).trans ?_
    refine closure_mono fun x hx ↦ ?_
    rcases hx with ⟨⟨s, r⟩, ⟨h1, h2⟩, rfl⟩
    exact Hopp_mem_iff.mpr ⟨s, r, by linarith, by linarith, rfl⟩
  have hP_conn : IsConnected (SA cb ∪ SB cb) :=
    ⟨hSA_conn.nonempty.mono Set.subset_union_left,
      hSA_conn.isPreconnected.union' hSASB_inter hSB_conn.isPreconnected⟩
  exact ⟨hSA_open.union hSB_open, hP_conn,
    Set.union_subset hSA_sub hSB_sub, hH_open, hH_sub, hPH_disj, hA_clP, hA_clH⟩

private lemma pants_frontier_subset (cb : CrossingBoxes hg F α β)
    (hopp : cb.sgn cb.j₀ ≠ cb.sgn cb.j₁)
    (u0 : Set.Ioo (-(min (cb.ε / 4) (cb.δ / 4))) (min (cb.ε / 4) (cb.δ / 4)))
    (hu0 : u0.1 = 0) :
    frontier (SA cb ∪ SB cb) ∩ (geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ ⊆
      ((fun t : ℝ ↦ P1A cb (min (cb.ε / 4) (cb.δ / 4)) (t, u0)) '' Set.Icc 0 1 ∪
        (fun t : ℝ ↦ P1B cb (min (cb.ε / 4) (cb.δ / 4)) (t, u0)) '' Set.Icc 0 1) ∪
      ((fun t : ℝ ↦ P2A cb (min (cb.ε / 4) (cb.δ / 4)) (t, u0)) '' Set.Icc 0 1 ∪
        (fun t : ℝ ↦ P2B cb (min (cb.ε / 4) (cb.δ / 4)) (t, u0)) '' Set.Icc 0 1) := by
  let η : ℝ := min (cb.ε / 4) (cb.δ / 4)
  let C₁ : Set (HyperbolicSurface g hg) :=
    (fun t : ℝ ↦ P1A cb η (t, u0)) '' Set.Icc 0 1 ∪
      (fun t : ℝ ↦ P1B cb η (t, u0)) '' Set.Icc 0 1
  let C₂ : Set (HyperbolicSurface g hg) :=
    (fun t : ℝ ↦ P2A cb η (t, u0)) '' Set.Icc 0 1 ∪
      (fun t : ℝ ↦ P2B cb η (t, u0)) '' Set.Icc 0 1
  change frontier (SA cb ∪ SB cb) ∩ (geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ ⊆ C₁ ∪ C₂
  intro z ⟨⟨hz_cl, hz_nint⟩, hz_nAK⟩
  have hη : 0 < η := lt_min (by linarith [cb.hε_pos]) (by linarith [cb.hδ_pos])
  have h0_lt : |(0 : ℝ)| < min (cb.ε / 4) (cb.δ / 4) := by rw [abs_zero]; exact hη
  have hσ₁ : cb.σ₁ = cb.σ₀ := σ₁_eq_of_opp cb hopp
  have hτ₁ : cb.τ₁ = cb.τ₀ := τ₁_eq_of_opp cb hopp
  have hP_open : IsOpen (SA cb ∪ SB cb) := (pants_basic cb hopp).1
  have hz_notP : z ∉ SA cb ∪ SB cb := by rwa [hP_open.interior_eq] at hz_nint
  have hgapB : 4 * cb.dB < cb.tB cb.j₁ - cb.tB cb.j₀ := by
    have h := cb.hdB_gap cb.j₁ cb.j₀ cb.j₀_ne_j₁.symm 0
    rw [Int.cast_zero, zero_mul, add_zero, abs_of_pos (sub_pos.mpr cb.tB_j₀_lt_j₁)] at h; exact h
  have hε2 : |cb.σ₀ * (cb.ε / 2)| ≤ 2 * cb.ε := by
    rw [abs_mul, cb.abs_σ₀, one_mul, abs_of_pos (half_pos cb.hε_pos)]; linarith [cb.hε_pos]
  have hε1 : |cb.σ₀ * cb.ε| ≤ 2 * cb.ε := by
    rw [abs_mul, cb.abs_σ₀, one_mul, abs_of_pos cb.hε_pos]; linarith [cb.hε_pos]
  rw [closure_union] at hz_cl
  rcases hz_cl with hz_clA | hz_clB
  · -- `z ∈ closure (SA cb)`
    let KA : Set (ℝ × ℝ) := Set.Icc 0 cb.ℓA ×ˢ ((fun t : ℝ ↦ cb.σ₀ * t) '' Set.Icc 0 cb.ε)
    have hKA_comp : IsCompact ((fun p : ℝ × ℝ ↦ cb.cA p.1 p.2) '' KA) :=
      (isCompact_Icc.prod (isCompact_Icc.image (continuous_const.mul continuous_id))).image
        cb.continuous_cA
    have hSA_sub : SA cb ⊆ (fun p : ℝ × ℝ ↦ cb.cA p.1 p.2) '' KA := by
      rintro _ ⟨⟨s, r⟩, ⟨h1, h2⟩, rfl⟩
      let m : ℤ := ⌊s / cb.ℓA⌋
      refine ⟨(s - (m : ℝ) * cb.ℓA, r), ⟨⟨?_, ?_⟩, ⟨cb.σ₀ * r, ⟨h1.le, h2.le⟩, ?_⟩⟩, ?_⟩
      · have := Int.floor_le (s / cb.ℓA)
        have := (le_div_iff₀ cb.ℓA_pos).mp this; linarith
      · have := Int.lt_floor_add_one (s / cb.ℓA)
        have := (div_lt_iff₀ cb.ℓA_pos).mp this; linarith
      · dsimp only; rw [← mul_assoc, cb.σ₀_sq, one_mul]
      · simpa [sub_eq_add_neg, Int.cast_neg, neg_mul] using cb.cA_add_int s r (-m)
    obtain ⟨⟨s, r⟩, ⟨-, ⟨t, ⟨ht0, ht1⟩, rfl⟩⟩, hzeq⟩ :=
      (hKA_comp.isClosed.closure_subset_iff.mpr hSA_sub) hz_clA
    dsimp only at hzeq
    have ht_eq : t = cb.ε := by
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · exfalso; apply hz_nAK; left
        rw [← hzeq, mul_zero]; exact cb.cA_zero_mem s
      · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
        · rfl
        · exfalso; apply hz_notP; left
          exact SA_mem_iff.mpr ⟨s, cb.σ₀ * t,
            by rw [← mul_assoc, cb.σ₀_sq, one_mul]; exact ht_pos,
            by rw [← mul_assoc, cb.σ₀_sq, one_mul]; exact ht_lt, hzeq⟩
    subst ht_eq
    have hr_eq : cb.σ₀ * cb.ε = rU cb 0 := by simp [rU]
    have h10_pos : |a10 cb 0 - cb.sA cb.j₀| < cb.dA :=
      hosc_sA cb cb.j₀ (abs_rU_lt (cb := cb) h0_lt).le (abs_ρPos_lt (cb := cb) h0_lt).le
    have h11_pos : |a11Raw cb 0 - cb.sA cb.j₁| < cb.dA :=
      hosc_sA cb cb.j₁ (abs_rU_lt (cb := cb) h0_lt).le (abs_ρPos_lt (cb := cb) h0_lt).le
    have h20_pos : |a20 cb 0 - cb.sA cb.j₁| < cb.dA :=
      hosc_sA cb cb.j₁ (abs_rU_lt (cb := cb) h0_lt).le (abs_ρNeg_lt (cb := cb) h0_lt).le
    have h21_pos : |a21Raw cb 0 - cb.sA cb.j₀| < cb.dA :=
      hosc_sA cb cb.j₀ (abs_rU_lt (cb := cb) h0_lt).le (abs_ρNeg_lt (cb := cb) h0_lt).le
    obtain ⟨h1_gt, h1_len, -, -⟩ := cb.sA_arc_bounds cb.j₀_ne_j₁ h10_pos h11_pos
    obtain ⟨h2_gt, h2_len, -, -⟩ := cb.sA_arc_bounds cb.j₀_ne_j₁.symm h20_pos h21_pos
    have h1_pos : 0 < a11 cb 0 - a10 cb 0 := by
      dsimp only [a11]; linarith [cb.hdA_pos]
    have h2_pos : 0 < a21 cb 0 - a20 cb 0 := by
      dsimp only [a21]; linarith [cb.hdA_pos]
    let m : ℤ := ⌊(s - a21Raw cb 0) / cb.ℓA⌋
    let s' : ℝ := s - (m : ℝ) * cb.ℓA
    have hs'_eq : cb.cA s' (cb.σ₀ * cb.ε) = z := by
      have := cb.cA_add_int s (cb.σ₀ * cb.ε) (-m)
      simpa [s', sub_eq_add_neg, Int.cast_neg, neg_mul] using this.trans hzeq
    have hs'_lo : a21Raw cb 0 ≤ s' := by
      have := (le_div_iff₀ cb.ℓA_pos).mp (Int.floor_le ((s - a21Raw cb 0) / cb.ℓA)); linarith
    have hs'_hi : s' < a21Raw cb 0 + cb.ℓA := by
      have := (div_lt_iff₀ cb.ℓA_pos).mp (Int.lt_floor_add_one ((s - a21Raw cb 0) / cb.ℓA))
      linarith
    have hbox0 : ∀ w : ℝ, a21Raw cb 0 < w → w < a10 cb 0 → cb.cA w (cb.σ₀ * cb.ε) ≠ z := by
      intro w hw1 hw2 hwz
      have hcont : ContinuousOn (fun ρ : ℝ ↦ cb.sABox cb.j₀ (cb.σ₀ * cb.ε) (cb.τ₀ * ρ))
          (Set.Icc (-cb.δ) cb.δ) :=
        ((cb.continuous_sABox cb.j₀).comp
          (continuous_const.prodMk (continuous_const.mul continuous_id))).continuousOn
      have hlo : cb.sABox cb.j₀ (cb.σ₀ * cb.ε) (cb.τ₀ * (-cb.δ)) = a21Raw cb 0 := by
        dsimp only [a21Raw, rU, ρNeg]; congr 1; ring
      have hhi : cb.sABox cb.j₀ (cb.σ₀ * cb.ε) (cb.τ₀ * cb.δ) = a10 cb 0 := by
        dsimp only [a10, rU, ρPos]; congr 1; ring
      have hw_mem : w ∈ Set.Icc (cb.sABox cb.j₀ (cb.σ₀ * cb.ε) (cb.τ₀ * (-cb.δ)))
          (cb.sABox cb.j₀ (cb.σ₀ * cb.ε) (cb.τ₀ * cb.δ)) := by
        rw [hlo, hhi]; exact ⟨hw1.le, hw2.le⟩
      obtain ⟨ρ₀, hρ₀Icc, hρ₀eq⟩ := intermediate_value_Icc (by linarith [cb.hδ_pos]) hcont hw_mem
      dsimp only at hρ₀eq
      have hρ₀_lt : |ρ₀| < cb.δ := by
        rw [abs_lt]
        refine ⟨lt_of_le_of_ne hρ₀Icc.1 fun h ↦ ?_, lt_of_le_of_ne hρ₀Icc.2 fun h ↦ ?_⟩
        · rw [← h, hlo] at hρ₀eq; linarith
        · rw [h, hhi] at hρ₀eq; linarith
      apply hz_notP; right
      have hρ_abs : |cb.τ₀ * ρ₀| < cb.δ := by rw [abs_mul, cb.abs_τ₀, one_mul]; exact hρ₀_lt
      refine ⟨(cb.sBBox cb.j₀ (cb.σ₀ * cb.ε) (cb.τ₀ * ρ₀), cb.τ₀ * ρ₀), ⟨hρ_abs, ?_, ?_⟩, ?_⟩
      · exact cb.strictMono_sB_j₀ _ (by linarith [cb.hε_pos])
      · have hρ2 : |cb.τ₀ * ρ₀| ≤ 2 * cb.δ := by linarith [hρ_abs, cb.hδ_pos]
        have h0 := hosc_sB cb cb.j₀ hε1 hρ2
        have h1 := hosc_sB cb cb.j₁ hε2 hρ2
        change cb.sBBox cb.j₀ (cb.σ₀ * cb.ε) (cb.τ₀ * ρ₀) <
          cb.sBBox cb.j₁ (cb.σ₀ * (cb.ε / 2)) (cb.τ₀ * ρ₀)
        linarith [(abs_lt.mp h0).2, (abs_lt.mp h1).1, hgapB, cb.hdB_pos]
      · dsimp only; rw [← cb.proj_Phi_eq_cB, cb.proj_Phi_eq_cA, hρ₀eq]; exact hwz
    have hbox1 : ∀ w : ℝ, a11Raw cb 0 < w → w < a20 cb 0 → cb.cA w (cb.σ₀ * cb.ε) ≠ z := by
      intro w hw1 hw2 hwz
      have hcont : ContinuousOn (fun ρ : ℝ ↦ cb.sABox cb.j₁ (cb.σ₀ * cb.ε) (cb.τ₀ * ρ))
          (Set.Icc (-cb.δ) cb.δ) :=
        ((cb.continuous_sABox cb.j₁).comp
          (continuous_const.prodMk (continuous_const.mul continuous_id))).continuousOn
      have hhi : cb.sABox cb.j₁ (cb.σ₀ * cb.ε) (cb.τ₀ * (-cb.δ)) = a20 cb 0 := by
        dsimp only [a20, rU, ρNeg]; congr 1; ring
      have hlo : cb.sABox cb.j₁ (cb.σ₀ * cb.ε) (cb.τ₀ * cb.δ) = a11Raw cb 0 := by
        dsimp only [a11Raw, rU, ρPos]; congr 1; ring
      have hw_mem : w ∈ Set.Icc (cb.sABox cb.j₁ (cb.σ₀ * cb.ε) (cb.τ₀ * cb.δ))
          (cb.sABox cb.j₁ (cb.σ₀ * cb.ε) (cb.τ₀ * (-cb.δ))) := by
        rw [hlo, hhi]; exact ⟨hw1.le, hw2.le⟩
      obtain ⟨ρ₀, hρ₀Icc, hρ₀eq⟩ := intermediate_value_Icc' (by linarith [cb.hδ_pos]) hcont hw_mem
      dsimp only at hρ₀eq
      have hρ₀_lt : |ρ₀| < cb.δ := by
        rw [abs_lt]
        refine ⟨lt_of_le_of_ne hρ₀Icc.1 fun h ↦ ?_, lt_of_le_of_ne hρ₀Icc.2 fun h ↦ ?_⟩
        · rw [← h, hhi] at hρ₀eq; linarith
        · rw [h, hlo] at hρ₀eq; linarith
      apply hz_notP; right
      have hρ_abs : |cb.τ₀ * ρ₀| < cb.δ := by rw [abs_mul, cb.abs_τ₀, one_mul]; exact hρ₀_lt
      refine ⟨(cb.sBBox cb.j₁ (cb.σ₀ * cb.ε) (cb.τ₀ * ρ₀), cb.τ₀ * ρ₀), ⟨hρ_abs, ?_, ?_⟩, ?_⟩
      · have hρ2 : |cb.τ₀ * ρ₀| ≤ 2 * cb.δ := by linarith [hρ_abs, cb.hδ_pos]
        have h0 := hosc_sB cb cb.j₀ hε2 hρ2
        have h1 := hosc_sB cb cb.j₁ hε1 hρ2
        change cb.sBBox cb.j₀ (cb.σ₀ * (cb.ε / 2)) (cb.τ₀ * ρ₀) <
          cb.sBBox cb.j₁ (cb.σ₀ * cb.ε) (cb.τ₀ * ρ₀)
        linarith [(abs_lt.mp h0).2, (abs_lt.mp h1).1, hgapB, cb.hdB_pos]
      · have hlt := cb.strictAnti_sB_j₁ (cb.τ₀ * ρ₀) (by linarith [cb.hε_pos] : cb.ε / 2 < cb.ε)
        dsimp only at hlt; rwa [hσ₁] at hlt
      · dsimp only; rw [← cb.proj_Phi_eq_cB, cb.proj_Phi_eq_cA, hρ₀eq]; exact hwz
    have hinC1 : ∀ w : ℝ, a10 cb 0 ≤ w → w ≤ a11 cb 0 → cb.cA w (cb.σ₀ * cb.ε) = z → z ∈ C₁ := by
      intro w hw1 hw2 hwz
      left; refine ⟨(w - a10 cb 0) / (a11 cb 0 - a10 cb 0),
        ⟨div_nonneg (sub_nonneg.mpr hw1) h1_pos.le,
          (div_le_one h1_pos).mpr (by linarith)⟩, ?_⟩
      dsimp only [P1A]
      rw [hu0, div_mul_cancel₀ _ h1_pos.ne', add_sub_cancel, ← hr_eq]; exact hwz
    have hinC2 : ∀ w : ℝ, a20 cb 0 ≤ w → w ≤ a21 cb 0 → cb.cA w (cb.σ₀ * cb.ε) = z → z ∈ C₂ := by
      intro w hw1 hw2 hwz
      left; refine ⟨(w - a20 cb 0) / (a21 cb 0 - a20 cb 0),
        ⟨div_nonneg (sub_nonneg.mpr hw1) h2_pos.le,
          (div_le_one h2_pos).mpr (by linarith)⟩, ?_⟩
      dsimp only [P2A]
      rw [hu0, div_mul_cancel₀ _ h2_pos.ne', add_sub_cancel, ← hr_eq]; exact hwz
    have hsA_ne : cb.sA cb.j₀ ≠ cb.sA cb.j₁ := fun h ↦ cb.j₀_ne_j₁ (cb.hsA_inj h)
    have h21_lt_10 : a21Raw cb 0 < a10 cb 0 := by
      have h1 := cb.strictMono_sA_j₀ (cb.σ₀ * cb.ε) (by linarith [cb.hδ_pos] : -cb.δ < cb.δ)
      dsimp only at h1
      have hL : cb.τ₀ * (-cb.δ) = ρNeg cb 0 := by dsimp only [ρNeg]; ring
      have hR : cb.τ₀ * cb.δ = ρPos cb 0 := by dsimp only [ρPos]; ring
      have hU : cb.σ₀ * cb.ε = rU cb 0 := by dsimp only [rU]; ring
      rw [hL, hR, hU] at h1; exact h1
    have h11_lt_20 : a11Raw cb 0 < a20 cb 0 := by
      have h1 := cb.strictAnti_sA_j₁ (cb.σ₀ * cb.ε) (by linarith [cb.hδ_pos] : -cb.δ < cb.δ)
      dsimp only at h1
      rw [hτ₁] at h1
      have hL : cb.τ₀ * (-cb.δ) = ρNeg cb 0 := by dsimp only [ρNeg]; ring
      have hR : cb.τ₀ * cb.δ = ρPos cb 0 := by dsimp only [ρPos]; ring
      have hU : cb.σ₀ * cb.ε = rU cb 0 := by dsimp only [rU]; ring
      rw [hL, hR, hU] at h1; exact h1
    rcases lt_or_gt_of_ne hsA_ne with h01 | h10
    · have ha11_eq : a11 cb 0 = a11Raw cb 0 := by simp only [a11, h01, ↓reduceIte]
      have ha21_eq : a21 cb 0 = a21Raw cb 0 + cb.ℓA := by
        simp only [a21, not_lt.mpr h01.le, ↓reduceIte]
      rcases lt_or_ge s' (a10 cb 0) with hlt1 | hge1
      · rcases eq_or_lt_of_le hs'_lo with heq | hgt
        · right; refine hinC2 (a21Raw cb 0 + cb.ℓA) (by linarith [h2_pos, ha21_eq])
            (by linarith [ha21_eq]) ?_
          simpa using (cb.cA_add_int (a21Raw cb 0) (cb.σ₀ * cb.ε) 1).trans (heq ▸ hs'_eq)
        · exact absurd hs'_eq (hbox0 s' hgt hlt1)
      · rcases le_or_gt s' (a11 cb 0) with hle2 | hgt2
        · exact Or.inl (hinC1 s' hge1 hle2 hs'_eq)
        · rcases lt_or_ge s' (a20 cb 0) with hlt3 | hge3
          · exact absurd hs'_eq (hbox1 s' (by linarith [ha11_eq]) hlt3)
          · exact Or.inr (hinC2 s' hge3 (by linarith [ha21_eq]) hs'_eq)
    · have ha11_eq : a11 cb 0 = a11Raw cb 0 + cb.ℓA := by simp [a11, not_lt.mpr h10.le]
      have ha21_eq : a21 cb 0 = a21Raw cb 0 := by simp [a21, h10]
      rcases lt_or_ge s' (a10 cb 0) with hlt1 | hge1
      · rcases eq_or_lt_of_le hs'_lo with heq | hgt
        · exact Or.inr (hinC2 s' (by linarith [h2_pos, ha21_eq]) (by linarith [ha21_eq]) hs'_eq)
        · exact absurd hs'_eq (hbox0 s' hgt hlt1)
      · rcases le_or_gt s' (a11 cb 0) with hle2 | hgt2
        · exact Or.inl (hinC1 s' hge1 hle2 hs'_eq)
        · rcases lt_or_ge s' (a20 cb 0 + cb.ℓA) with hlt3 | hge3
          · exfalso
            have h2 := hbox1 (s' - cb.ℓA) (by linarith [ha11_eq]) (by linarith)
            apply h2
            simpa [sub_eq_add_neg] using (cb.cA_add_int s' (cb.σ₀ * cb.ε) (-1)).trans hs'_eq
          · right
            refine hinC2 (s' - cb.ℓA) (by linarith) (by linarith [ha21_eq]) ?_
            simpa [sub_eq_add_neg] using (cb.cA_add_int s' (cb.σ₀ * cb.ε) (-1)).trans hs'_eq
  · -- `z ∈ closure (SB cb)`
    let KB : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2| ≤ cb.δ ∧
      cb.sBBox cb.j₀ (cb.σ₀ * (cb.ε / 2)) p.2 ≤ p.1 ∧
      p.1 ≤ cb.sBBox cb.j₁ (cb.σ₀ * (cb.ε / 2)) p.2}
    have hKB_closed : IsClosed KB :=
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).inter <|
        (isClosed_le ((cb.continuous_sBBox cb.j₀).comp (continuous_const.prodMk continuous_snd))
          continuous_fst).inter
        (isClosed_le continuous_fst
          ((cb.continuous_sBBox cb.j₁).comp (continuous_const.prodMk continuous_snd)))
    have hKB_sub : KB ⊆ Set.Icc (cb.tB cb.j₀ - cb.dB) (cb.tB cb.j₁ + cb.dB) ×ˢ
        Set.Icc (-cb.δ) cb.δ := fun ⟨s, ρ⟩ ⟨hρ, hs0, hs1⟩ ↦ by
      dsimp only at hρ hs0 hs1
      have hρ2 : |ρ| ≤ 2 * cb.δ := by linarith [hρ, cb.hδ_pos]
      have h0 := hosc_sB cb cb.j₀ hε2 hρ2
      have h1 := hosc_sB cb cb.j₁ hε2 hρ2
      exact ⟨⟨by linarith [(abs_lt.mp h0).1], by linarith [(abs_lt.mp h1).2]⟩, abs_le.mp hρ⟩
    have hKB_comp : IsCompact ((fun p : ℝ × ℝ ↦ cb.cB p.1 p.2) '' KB) :=
      ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hKB_closed hKB_sub).image
        cb.continuous_cB
    have hSB_sub : SB cb ⊆ (fun p : ℝ × ℝ ↦ cb.cB p.1 p.2) '' KB :=
      Set.image_mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2.le, h3.le⟩
    obtain ⟨⟨s, ρ⟩, ⟨hρ_le, hs0_le, hs1_le⟩, hzeq⟩ :=
      (hKB_comp.isClosed.closure_subset_iff.mpr hSB_sub) hz_clB
    dsimp only at hρ_le hs0_le hs1_le hzeq
    have hs0_lt : cb.sBBox cb.j₀ (cb.σ₀ * (cb.ε / 2)) ρ < s := by
      refine lt_of_le_of_ne hs0_le fun heq ↦ hz_notP (Or.inl (SA_mem_iff.mpr ?_))
      refine ⟨cb.sABox cb.j₀ (cb.σ₀ * (cb.ε / 2)) ρ, cb.σ₀ * (cb.ε / 2),
        by rw [← mul_assoc, cb.σ₀_sq, one_mul]; exact half_pos cb.hε_pos,
        by rw [← mul_assoc, cb.σ₀_sq, one_mul]; linarith [cb.hε_pos], ?_⟩
      rw [← cb.proj_Phi_eq_cA, cb.proj_Phi_eq_cB, heq]; exact hzeq
    have hs1_lt : s < cb.sBBox cb.j₁ (cb.σ₀ * (cb.ε / 2)) ρ := by
      refine lt_of_le_of_ne hs1_le fun heq ↦ hz_notP (Or.inl (SA_mem_iff.mpr ?_))
      refine ⟨cb.sABox cb.j₁ (cb.σ₀ * (cb.ε / 2)) ρ, cb.σ₀ * (cb.ε / 2),
        by rw [← mul_assoc, cb.σ₀_sq, one_mul]; exact half_pos cb.hε_pos,
        by rw [← mul_assoc, cb.σ₀_sq, one_mul]; linarith [cb.hε_pos], ?_⟩
      rw [← cb.proj_Phi_eq_cA, cb.proj_Phi_eq_cB, ← heq]; exact hzeq
    have hρ_eq : |ρ| = cb.δ :=
      le_antisymm hρ_le (not_lt.mp fun hlt ↦ hz_notP (Or.inr ⟨(s, ρ), ⟨hlt, hs0_lt, hs1_lt⟩, hzeq⟩))
    have hs_ge_box0 : cb.sBBox cb.j₀ (cb.σ₀ * cb.ε) ρ ≤ s := by
      by_contra hlt; push Not at hlt
      have hcont : ContinuousOn (fun r : ℝ ↦ cb.sBBox cb.j₀ (cb.σ₀ * r) ρ)
          (Set.Icc (cb.ε / 2) cb.ε) :=
        ((cb.continuous_sBBox cb.j₀).comp
          ((continuous_const.mul continuous_id).prodMk continuous_const)).continuousOn
      obtain ⟨r₀, hr₀Icc, hr₀eq⟩ :=
        intermediate_value_Icc (by linarith [cb.hε_pos]) hcont ⟨hs0_lt.le, hlt.le⟩
      dsimp only at hr₀eq
      have hr₀_lt : r₀ < cb.ε := lt_of_le_of_ne hr₀Icc.2 fun h ↦ by rw [h] at hr₀eq; linarith
      apply hz_notP; left
      refine SA_mem_iff.mpr ⟨cb.sABox cb.j₀ (cb.σ₀ * r₀) ρ, cb.σ₀ * r₀,
        by rw [← mul_assoc, cb.σ₀_sq, one_mul]; linarith [hr₀Icc.1, cb.hε_pos],
        by rw [← mul_assoc, cb.σ₀_sq, one_mul]; exact hr₀_lt, ?_⟩
      rw [← cb.proj_Phi_eq_cA, cb.proj_Phi_eq_cB, hr₀eq]; exact hzeq
    have hs_le_box1 : s ≤ cb.sBBox cb.j₁ (cb.σ₀ * cb.ε) ρ := by
      by_contra hgt; push Not at hgt
      have hcont : ContinuousOn (fun r : ℝ ↦ cb.sBBox cb.j₁ (cb.σ₀ * r) ρ)
          (Set.Icc (cb.ε / 2) cb.ε) :=
        ((cb.continuous_sBBox cb.j₁).comp
          ((continuous_const.mul continuous_id).prodMk continuous_const)).continuousOn
      obtain ⟨r₀, hr₀Icc, hr₀eq⟩ :=
        intermediate_value_Icc' (by linarith [cb.hε_pos]) hcont ⟨hgt.le, hs1_lt.le⟩
      dsimp only at hr₀eq
      have hr₀_lt : r₀ < cb.ε := lt_of_le_of_ne hr₀Icc.2 fun h ↦ by rw [h] at hr₀eq; linarith
      apply hz_notP; left
      refine SA_mem_iff.mpr ⟨cb.sABox cb.j₁ (cb.σ₀ * r₀) ρ, cb.σ₀ * r₀,
        by rw [← mul_assoc, cb.σ₀_sq, one_mul]; linarith [hr₀Icc.1, cb.hε_pos],
        by rw [← mul_assoc, cb.σ₀_sq, one_mul]; exact hr₀_lt, ?_⟩
      rw [← cb.proj_Phi_eq_cA, cb.proj_Phi_eq_cB, hr₀eq]; exact hzeq
    have hρ_cases : ρ = ρPos cb 0 ∨ ρ = ρNeg cb 0 := by
      have h1 : |cb.τ₀ * ρ| = cb.δ := by rw [abs_mul, cb.abs_τ₀, one_mul, hρ_eq]
      rcases eq_or_eq_neg_of_abs_eq h1 with h | h
      · left; dsimp only [ρPos]; rw [add_zero, ← h, ← mul_assoc, cb.τ₀_sq, one_mul]
      · right; dsimp only [ρNeg]; rw [add_zero, ← neg_eq_iff_eq_neg.mpr h]
        calc ρ = (cb.τ₀ * cb.τ₀) * ρ := by rw [cb.τ₀_sq, one_mul]
          _ = -(cb.τ₀ * -(cb.τ₀ * ρ)) := by ring
    have hr0_le : |rU cb 0| ≤ 2 * cb.ε := (abs_rU_lt (cb := cb) h0_lt).le
    rcases hρ_cases with rfl | rfl
    · left; right
      have h0 : |b10 cb 0 - cb.tB cb.j₀| < cb.dB :=
        hosc_sB cb cb.j₀ hr0_le (abs_ρPos_lt (cb := cb) h0_lt).le
      have h1 : |b11 cb 0 - cb.tB cb.j₁| < cb.dB :=
        hosc_sB cb cb.j₁ hr0_le (abs_ρPos_lt (cb := cb) h0_lt).le
      have hpos : 0 < b11 cb 0 - b10 cb 0 := sub_pos.mpr (sB_gap_lt h0 h1).1
      have hs0' : b10 cb 0 ≤ s := by simpa [b10, rU] using hs_ge_box0
      have hs1' : s ≤ b11 cb 0 := by simpa [b11, rU] using hs_le_box1
      refine ⟨(s - b10 cb 0) / (b11 cb 0 - b10 cb 0),
        ⟨div_nonneg (sub_nonneg.mpr hs0') hpos.le, (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
      dsimp only [P1B]; rw [hu0, div_mul_cancel₀ _ hpos.ne', add_sub_cancel]; exact hzeq
    · right; right
      have h0 : |b20 cb 0 - cb.tB cb.j₀| < cb.dB :=
        hosc_sB cb cb.j₀ hr0_le (abs_ρNeg_lt (cb := cb) h0_lt).le
      have h1 : |b21 cb 0 - cb.tB cb.j₁| < cb.dB :=
        hosc_sB cb cb.j₁ hr0_le (abs_ρNeg_lt (cb := cb) h0_lt).le
      have hpos : 0 < b21 cb 0 - b20 cb 0 := sub_pos.mpr (sB_gap_lt h0 h1).1
      have hs0' : b20 cb 0 ≤ s := by simpa [b20, rU] using hs_ge_box0
      have hs1' : s ≤ b21 cb 0 := by simpa [b21, rU] using hs_le_box1
      refine ⟨(b21 cb 0 - s) / (b21 cb 0 - b20 cb 0),
        ⟨div_nonneg (sub_nonneg.mpr hs1') hpos.le, (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
      dsimp only [P2B]; rw [hu0, div_mul_cancel₀ _ hpos.ne', sub_sub_cancel]; exact hzeq

/-- **Opposite-sign crossing reduction**: if the first two crossings `cb.j₀` and `cb.j₁` along `β`
have opposite crossing signs (`cb.sgn cb.j₀ ≠ cb.sgn cb.j₁`), then there exists a curve `γ`
non-separating relative to `F` with `(geodesicSet hg γ ∩ geodesicSet hg α).ncard ≤ 1` and
`(geodesicSet hg γ ∩ geodesicSet hg β).ncard < (geodesicSet hg α ∩ geodesicSet hg β).ncard`. -/
lemma exists_nonSeparatingRel_inter_oppSign {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (cb : CrossingBoxes hg F α β)
    (hK_conn : IsConnected (⋃ E ∈ F, geodesicSet hg E)ᶜ)
    (hα_disj : ∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E))
    (hα_conn : IsConnected (geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ)
    (hαβ_ne : α ≠ β)
    (hopp : cb.sgn cb.j₀ ≠ cb.sgn cb.j₁) :
    ∃ γ : EssentialCurveClass (HyperbolicSurface g hg),
      (∀ E ∈ F, Disjoint (geodesicSet hg γ) (geodesicSet hg E)) ∧
      IsConnected (geodesicSet hg γ ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ ∧
      (geodesicSet hg γ ∩ geodesicSet hg α).ncard ≤ 1 ∧
      (geodesicSet hg γ ∩ geodesicSet hg β).ncard <
        (geodesicSet hg α ∩ geodesicSet hg β).ncard := by
  let η : ℝ := min (cb.ε / 4) (cb.δ / 4)
  have hη : 0 < η := lt_min (by linarith [cb.hε_pos]) (by linarith [cb.hδ_pos])
  have h0_lt : |(0 : ℝ)| < min (cb.ε / 4) (cb.δ / 4) := by rw [abs_zero]; exact hη
  have h0δ : |(0 : ℝ)| ≤ 2 * cb.δ := by rw [abs_zero]; linarith [cb.hδ_pos]
  let u0 : Set.Ioo (-η) η := ⟨0, neg_lt_zero.mpr hη, hη⟩
  have hσ₁ : cb.σ₁ = cb.σ₀ := σ₁_eq_of_opp cb hopp
  have hτ₁ : cb.τ₁ = cb.τ₀ := τ₁_eq_of_opp cb hopp
  let e₁ : Circle × Set.Ioo (-η) η → HyperbolicSurface g hg :=
    glueCollarOfArcs (P1A cb η) (P1B cb η)
  let e₂ : Circle × Set.Ioo (-η) η → HyperbolicSurface g hg :=
    glueCollarOfArcs (P2A cb η) (P2B cb η)
  have he₁_cont : Continuous e₁ :=
    continuous_glueCollarOfArcs (continuous_P1 cb η).1 (continuous_P1 cb η).2
      (fun u ↦ (P1_endpoints cb η u).1) (fun u ↦ (P1_endpoints cb η u).2)
  have he₂_cont : Continuous e₂ :=
    continuous_glueCollarOfArcs (continuous_P2 cb η).1 (continuous_P2 cb η).2
      (fun u ↦ (P2_endpoints cb η u).1) (fun u ↦ (P2_endpoints cb η u).2)
  have he₁_oe : Topology.IsOpenEmbedding e₁ :=
    isOpenEmbedding_of_continuous_injective_collar hg he₁_cont (inj_e1 cb hopp)
  have he₂_oe : Topology.IsOpenEmbedding e₂ :=
    isOpenEmbedding_of_continuous_injective_collar hg he₂_cont (inj_e2 cb hopp)
  set K : Set (HyperbolicSurface g hg) := ⋃ E ∈ F, geodesicSet hg E
  have hK_closed : IsClosed K :=
    F.finite_toSet.isClosed_biUnion fun E _ ↦ isClosed_geodesicSet hg E
  have he₁_disjK : Disjoint (Set.range e₁) K := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨θ, u⟩, rfl⟩ hxK
    by_cases him : 0 ≤ (θ : ℂ).im
    · rw [show e₁ (θ, u) = P1A cb η (circleHalfParam θ, u) from
        glueCollarOfArcs_of_im_nonneg _ _ him] at hxK
      exact cb.hUA_sub (cb.cA_mem_collarA _ (abs_rU_lt (cb := cb) (abs_lt.mpr u.2))) hxK
    · rw [show e₁ (θ, u) = P1B cb η (circleHalfParam θ, u) from
        glueCollarOfArcs_of_im_neg _ _ (not_le.mp him)] at hxK
      exact cb.hUB_sub (cb.cB_mem_collarB _ (abs_ρPos_lt (cb := cb) (abs_lt.mpr u.2))) hxK
  have he₂_disjK : Disjoint (Set.range e₂) K := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨θ, u⟩, rfl⟩ hxK
    by_cases him : 0 ≤ (θ : ℂ).im
    · rw [show e₂ (θ, u) = P2A cb η (circleHalfParam θ, u) from
        glueCollarOfArcs_of_im_nonneg _ _ him] at hxK
      exact cb.hUA_sub (cb.cA_mem_collarA _ (abs_rU_lt (cb := cb) (abs_lt.mpr u.2))) hxK
    · rw [show e₂ (θ, u) = P2B cb η (circleHalfParam θ, u) from
        glueCollarOfArcs_of_im_neg _ _ (not_le.mp him)] at hxK
      exact cb.hUB_sub (cb.cB_mem_collarB _ (abs_ρNeg_lt (cb := cb) (abs_lt.mpr u.2))) hxK
  set C₁ : Set (HyperbolicSurface g hg) := e₁ '' (Set.univ ×ˢ {u0})
  set C₂ : Set (HyperbolicSurface g hg) := e₂ '' (Set.univ ×ˢ {u0})
  have hC₁_eq : C₁ = (fun t : ℝ ↦ P1A cb η (t, u0)) '' Set.Icc 0 1 ∪
      (fun t : ℝ ↦ P1B cb η (t, u0)) '' Set.Icc 0 1 := by
    have h1 : C₁ = (fun θ : Circle ↦ e₁ (θ, u0)) '' Set.univ := by ext x; simp [C₁]
    rw [h1]
    exact image_glueCollarOfArcs_slice (fun u ↦ (P1_endpoints cb η u).1)
      (fun u ↦ (P1_endpoints cb η u).2) u0
  have hC₂_eq : C₂ = (fun t : ℝ ↦ P2A cb η (t, u0)) '' Set.Icc 0 1 ∪
      (fun t : ℝ ↦ P2B cb η (t, u0)) '' Set.Icc 0 1 := by
    have h1 : C₂ = (fun θ : Circle ↦ e₂ (θ, u0)) '' Set.univ := by ext x; simp [C₂]
    rw [h1]
    exact image_glueCollarOfArcs_slice (fun u ↦ (P2_endpoints cb η u).1)
      (fun u ↦ (P2_endpoints cb η u).2) u0
  have hC₁_closed : IsClosed C₁ :=
    ((isCompact_univ.prod isCompact_singleton).image he₁_cont).isClosed
  have hC₂_closed : IsClosed C₂ :=
    ((isCompact_univ.prod isCompact_singleton).image he₂_cont).isClosed
  have hr0_lt : |rU cb 0| < 2 * cb.ε := abs_rU_lt (cb := cb) h0_lt
  have hρp0_lt : |ρPos cb 0| < 2 * cb.δ := abs_ρPos_lt (cb := cb) h0_lt
  have hρn0_lt : |ρNeg cb 0| < 2 * cb.δ := abs_ρNeg_lt (cb := cb) h0_lt
  have hC₁_disjA : Disjoint C₁ (geodesicSet hg α) := by
    rw [hC₁_eq, Set.disjoint_left]
    rintro _ (⟨t, -, rfl⟩ | ⟨t, ht, rfl⟩) hxA
    · dsimp only [P1A, u0] at hxA
      rw [cb.cA_mem_A_iff _ hr0_lt] at hxA
      have hmul := congrArg (cb.σ₀ * ·) hxA
      dsimp only [rU] at hmul
      rw [← mul_assoc, cb.σ₀_sq, one_mul, mul_zero] at hmul; linarith [cb.hε_pos]
    · rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def] at hxA
      obtain ⟨_, ⟨sA', rfl⟩, hsA'⟩ := hxA
      have heq : cb.cA sA' 0 = P1B cb η (t, u0) := by
        rw [cb.cA_eq_proj_geodesicCoordInv, geodesicCoordInv_zero]; exact hsA'
      obtain ⟨i, -, ⟨n, hn⟩, -⟩ := cb.cA_eq_cB_box (by simp [cb.hε_pos]) hρp0_lt heq
      dsimp only [u0] at hn
      have h0 : |b10 cb 0 - cb.tB cb.j₀| < cb.dB := hosc_sB cb cb.j₀ hr0_lt.le hρp0_lt.le
      have h1 : |b11 cb 0 - cb.tB cb.j₁| < cb.dB := hosc_sB cb cb.j₁ hr0_lt.le hρp0_lt.le
      have hpos : 0 < b11 cb 0 - b10 cb 0 := sub_pos.mpr (sB_gap_lt h0 h1).1
      obtain ⟨hi, hn0⟩ := cb.sBBox_in_window_imp_j0_or_j1 (by simp [cb.hε_pos.le]) hρp0_lt.le
        (by linarith [(abs_lt.mp h0).1, mul_nonneg ht.1 hpos.le, cb.hdB_pos])
        (by linarith [(abs_lt.mp h1).2, mul_le_of_le_one_left hpos.le ht.2, cb.hdB_pos]) hn
      rw [hn0, Int.cast_zero, zero_mul] at hn
      rcases hi with rfl | rfl
      · have hlt := cb.strictMono_sB_j₀ (ρPos cb 0) cb.hε_pos
        dsimp only at hlt; simp only [mul_zero] at hlt
        have hle : b10 cb 0 ≤ cb.sBBox cb.j₀ 0 (ρPos cb 0) := by
          linarith [mul_nonneg ht.1 hpos.le]
        dsimp only [b10, rU] at hle; rw [add_zero] at hle; linarith
      · have hlt := cb.strictAnti_sB_j₁ (ρPos cb 0) cb.hε_pos
        dsimp only at hlt; rw [hσ₁, mul_zero] at hlt
        have hle : cb.sBBox cb.j₁ 0 (ρPos cb 0) ≤ b11 cb 0 := by
          linarith [mul_le_of_le_one_left hpos.le ht.2]
        dsimp only [b11, rU] at hle; rw [add_zero] at hle; linarith
  have hC₂_disjA : Disjoint C₂ (geodesicSet hg α) := by
    rw [hC₂_eq, Set.disjoint_left]
    rintro _ (⟨t, -, rfl⟩ | ⟨t, ht, rfl⟩) hxA
    · dsimp only [P2A, u0] at hxA
      rw [cb.cA_mem_A_iff _ hr0_lt] at hxA
      have hmul := congrArg (cb.σ₀ * ·) hxA
      dsimp only [rU] at hmul
      rw [← mul_assoc, cb.σ₀_sq, one_mul, mul_zero] at hmul; linarith [cb.hε_pos]
    · rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def] at hxA
      obtain ⟨_, ⟨sA', rfl⟩, hsA'⟩ := hxA
      have heq : cb.cA sA' 0 = P2B cb η (t, u0) := by
        rw [cb.cA_eq_proj_geodesicCoordInv, geodesicCoordInv_zero]; exact hsA'
      obtain ⟨i, -, ⟨n, hn⟩, -⟩ := cb.cA_eq_cB_box (by simp [cb.hε_pos]) hρn0_lt heq
      dsimp only [u0] at hn
      have h0 : |b20 cb 0 - cb.tB cb.j₀| < cb.dB := hosc_sB cb cb.j₀ hr0_lt.le hρn0_lt.le
      have h1 : |b21 cb 0 - cb.tB cb.j₁| < cb.dB := hosc_sB cb cb.j₁ hr0_lt.le hρn0_lt.le
      have hpos : 0 < b21 cb 0 - b20 cb 0 := sub_pos.mpr (sB_gap_lt h0 h1).1
      obtain ⟨hi, hn0⟩ := cb.sBBox_in_window_imp_j0_or_j1 (by simp [cb.hε_pos.le]) hρn0_lt.le
        (by linarith [(abs_lt.mp h0).1, mul_le_of_le_one_left hpos.le ht.2, cb.hdB_pos])
        (by linarith [(abs_lt.mp h1).2, mul_nonneg ht.1 hpos.le, cb.hdB_pos]) hn
      rw [hn0, Int.cast_zero, zero_mul] at hn
      rcases hi with rfl | rfl
      · have hlt := cb.strictMono_sB_j₀ (ρNeg cb 0) cb.hε_pos
        dsimp only at hlt; simp only [mul_zero] at hlt
        have hle : b20 cb 0 ≤ cb.sBBox cb.j₀ 0 (ρNeg cb 0) := by
          linarith [mul_le_of_le_one_left hpos.le ht.2]
        dsimp only [b20, rU] at hle; rw [add_zero] at hle; linarith
      · have hlt := cb.strictAnti_sB_j₁ (ρNeg cb 0) cb.hε_pos
        dsimp only at hlt; rw [hσ₁, mul_zero] at hlt
        have hle : cb.sBBox cb.j₁ 0 (ρNeg cb 0) ≤ b21 cb 0 := by
          linarith [mul_nonneg ht.1 hpos.le]
        dsimp only [b21, rU] at hle; rw [add_zero] at hle; linarith
  have hC₁_sub : C₁ ⊆ (geodesicSet hg α ∪ K)ᶜ := fun x hx h ↦
    h.elim (Set.disjoint_left.mp hC₁_disjA hx)
      (Set.disjoint_left.mp he₁_disjK (Set.image_subset_range _ _ hx))
  have hC₂_sub : C₂ ⊆ (geodesicSet hg α ∪ K)ᶜ := fun x hx h ↦
    h.elim (Set.disjoint_left.mp hC₂_disjA hx)
      (Set.disjoint_left.mp he₂_disjK (Set.image_subset_range _ _ hx))
  have hC₁_disjP : Disjoint C₁ (SA cb ∪ SB cb) := by
    rw [hC₁_eq, Set.disjoint_left]
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) (hxA | hxB)
    · obtain ⟨s2, r2, h2a, h2b, heq⟩ := SA_mem_iff.mp hxA
      have hr2 := abs_lt_2ε_of_σ_mul (by linarith [cb.hε_pos]) h2b.le
      have hreq := ((cb.cA_eq_iff hr0_lt hr2).mp heq.symm).1
      have hmul := congrArg (cb.σ₀ * ·) hreq
      dsimp only [rU] at hmul; rw [← mul_assoc, cb.σ₀_sq, one_mul, add_zero] at hmul; linarith
    · rcases hxB with ⟨⟨sB, ρ⟩, ⟨hρ, hs0, hs1⟩, heq⟩
      dsimp only at hρ hs0 hs1
      have hρ_lt : |ρ| < 2 * cb.δ := by linarith [cb.hδ_pos]
      obtain ⟨i, ⟨m, hm⟩, ⟨n, hn⟩, -⟩ := cb.cA_eq_cB_box hr0_lt hρ_lt heq.symm
      have hε2 : |cb.σ₀ * (cb.ε / 2)| ≤ 2 * cb.ε := by
        rw [abs_mul, cb.abs_σ₀, one_mul, abs_of_pos (half_pos cb.hε_pos)]; linarith [cb.hε_pos]
      have h0B := hosc_sB cb cb.j₀ hε2 hρ_lt.le
      have h1B := hosc_sB cb cb.j₁ hε2 hρ_lt.le
      obtain ⟨hi, -⟩ := cb.sBBox_in_window_imp_j0_or_j1 hr0_lt.le hρ_lt.le
        (by linarith [(abs_lt.mp h0B).1, cb.hdB_pos])
        (by linarith [(abs_lt.mp h1B).2, cb.hdB_pos]) hn
      have h0A : |a10 cb 0 - cb.sA cb.j₀| < cb.dA := hosc_sA cb cb.j₀ hr0_lt.le hρp0_lt.le
      have h1A : |a11Raw cb 0 - cb.sA cb.j₁| < cb.dA := hosc_sA cb cb.j₁ hr0_lt.le hρp0_lt.le
      obtain ⟨hgt, -, hmiss0, hmiss1⟩ := cb.sA_arc_bounds cb.j₀_ne_j₁ h0A h1A
      have hpos : 0 < a11 cb 0 - a10 cb 0 := by
        dsimp only [a11]; linarith [cb.hdA_pos]
      have hmemA :
          cb.sABox i (rU cb 0) ρ + (m : ℝ) * cb.ℓA ∈ Set.Icc (a10 cb 0) (a11 cb 0) := by
        have : cb.sABox i (rU cb 0) ρ + (m : ℝ) * cb.ℓA =
            a10 cb 0 + t * (a11 cb 0 - a10 cb 0) := by linarith
        rw [this]; exact ⟨by linarith [mul_nonneg ht.1 hpos.le],
          by linarith [mul_le_of_le_one_left hpos.le ht.2]⟩
      have hτρ_abs : |cb.τ₀ * ρ| < cb.δ := by rwa [abs_mul, cb.abs_τ₀, one_mul]
      have hτρ_lt : cb.τ₀ * ρ < cb.δ := (abs_lt.mp hτρ_abs).2
      have hρ_eq : ρ = cb.τ₀ * (cb.τ₀ * ρ) := by rw [← mul_assoc, cb.τ₀_sq, one_mul]
      rcases hi with rfl | rfl
      · have hlt := cb.strictMono_sA_j₀ (rU cb 0) hτρ_lt
        dsimp only at hlt; rw [← hρ_eq] at hlt
        exact hmiss0 _ (hosc_sA cb cb.j₀ hr0_lt.le hρ_lt.le)
          (by simpa [a10, ρPos] using hlt) m hmemA
      · have hlt := cb.strictAnti_sA_j₁ (rU cb 0) hτρ_lt
        dsimp only at hlt; rw [hτ₁, ← hρ_eq] at hlt
        exact hmiss1 _ (hosc_sA cb cb.j₁ hr0_lt.le hρ_lt.le)
          (by simpa [a11Raw, ρPos] using hlt) m hmemA
    · obtain ⟨s2, r2, h2a, h2b, heq⟩ := SA_mem_iff.mp hxA
      have hr2 := abs_lt_2ε_of_σ_mul (by linarith [cb.hε_pos]) h2b.le
      obtain ⟨i, -, ⟨n, hn⟩, -⟩ := cb.cA_eq_cB_box hr2 hρp0_lt heq
      dsimp only [u0] at hn
      have h0 : |b10 cb 0 - cb.tB cb.j₀| < cb.dB := hosc_sB cb cb.j₀ hr0_lt.le hρp0_lt.le
      have h1 : |b11 cb 0 - cb.tB cb.j₁| < cb.dB := hosc_sB cb cb.j₁ hr0_lt.le hρp0_lt.le
      have hpos : 0 < b11 cb 0 - b10 cb 0 := sub_pos.mpr (sB_gap_lt h0 h1).1
      obtain ⟨hi, hn0⟩ := cb.sBBox_in_window_imp_j0_or_j1 hr2.le hρp0_lt.le
        (by linarith [(abs_lt.mp h0).1, mul_nonneg ht.1 hpos.le, cb.hdB_pos])
        (by linarith [(abs_lt.mp h1).2, mul_le_of_le_one_left hpos.le ht.2, cb.hdB_pos]) hn
      rw [hn0, Int.cast_zero, zero_mul] at hn
      have hr2_eq : r2 = cb.σ₀ * (cb.σ₀ * r2) := by rw [← mul_assoc, cb.σ₀_sq, one_mul]
      rcases hi with rfl | rfl
      · have hlt := cb.strictMono_sB_j₀ (ρPos cb 0) h2b
        dsimp only at hlt; rw [← hr2_eq] at hlt
        have hle : b10 cb 0 ≤ cb.sBBox cb.j₀ r2 (ρPos cb 0) := by
          linarith [mul_nonneg ht.1 hpos.le]
        dsimp only [b10, rU] at hle; rw [add_zero] at hle; linarith
      · have hlt := cb.strictAnti_sB_j₁ (ρPos cb 0) h2b
        dsimp only at hlt; rw [hσ₁, ← hr2_eq] at hlt
        have hle : cb.sBBox cb.j₁ r2 (ρPos cb 0) ≤ b11 cb 0 := by
          linarith [mul_le_of_le_one_left hpos.le ht.2]
        dsimp only [b11, rU] at hle; rw [add_zero] at hle; linarith
    · rcases hxB with ⟨⟨sB, ρ⟩, ⟨hρ, -, -⟩, heq⟩
      have hρ_lt : |ρ| < 2 * cb.δ := by linarith [cb.hδ_pos]
      have hρeq := ((cb.cB_eq_iff hρp0_lt hρ_lt).mp heq.symm).1
      rw [← hρeq, ρPos, add_zero, abs_mul, cb.abs_τ₀, one_mul, abs_of_pos cb.hδ_pos] at hρ
      linarith
  have hC₂_disjP : Disjoint C₂ (SA cb ∪ SB cb) := by
    rw [hC₂_eq, Set.disjoint_left]
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) (hxA | hxB)
    · obtain ⟨s2, r2, h2a, h2b, heq⟩ := SA_mem_iff.mp hxA
      have hr2 := abs_lt_2ε_of_σ_mul (by linarith [cb.hε_pos]) h2b.le
      have hreq := ((cb.cA_eq_iff hr0_lt hr2).mp heq.symm).1
      have hmul := congrArg (cb.σ₀ * ·) hreq
      dsimp only [rU] at hmul; rw [← mul_assoc, cb.σ₀_sq, one_mul, add_zero] at hmul; linarith
    · rcases hxB with ⟨⟨sB, ρ⟩, ⟨hρ, hs0, hs1⟩, heq⟩
      dsimp only at hρ hs0 hs1
      have hρ_lt : |ρ| < 2 * cb.δ := by linarith [cb.hδ_pos]
      obtain ⟨i, ⟨m, hm⟩, ⟨n, hn⟩, -⟩ := cb.cA_eq_cB_box hr0_lt hρ_lt heq.symm
      have hε2 : |cb.σ₀ * (cb.ε / 2)| ≤ 2 * cb.ε := by
        rw [abs_mul, cb.abs_σ₀, one_mul, abs_of_pos (half_pos cb.hε_pos)]; linarith [cb.hε_pos]
      have h0B := hosc_sB cb cb.j₀ hε2 hρ_lt.le
      have h1B := hosc_sB cb cb.j₁ hε2 hρ_lt.le
      obtain ⟨hi, -⟩ := cb.sBBox_in_window_imp_j0_or_j1 hr0_lt.le hρ_lt.le
        (by linarith [(abs_lt.mp h0B).1, cb.hdB_pos])
        (by linarith [(abs_lt.mp h1B).2, cb.hdB_pos]) hn
      have h0A : |a20 cb 0 - cb.sA cb.j₁| < cb.dA := hosc_sA cb cb.j₁ hr0_lt.le hρn0_lt.le
      have h1A : |a21Raw cb 0 - cb.sA cb.j₀| < cb.dA := hosc_sA cb cb.j₀ hr0_lt.le hρn0_lt.le
      obtain ⟨hgt, -, hmiss1, hmiss0⟩ := cb.sA_arc_bounds cb.j₀_ne_j₁.symm h0A h1A
      have hpos : 0 < a21 cb 0 - a20 cb 0 := by
        dsimp only [a21]; linarith [cb.hdA_pos]
      have hmemA :
          cb.sABox i (rU cb 0) ρ + (m : ℝ) * cb.ℓA ∈ Set.Icc (a20 cb 0) (a21 cb 0) := by
        have : cb.sABox i (rU cb 0) ρ + (m : ℝ) * cb.ℓA =
            a20 cb 0 + t * (a21 cb 0 - a20 cb 0) := by linarith
        rw [this]; exact ⟨by linarith [mul_nonneg ht.1 hpos.le],
          by linarith [mul_le_of_le_one_left hpos.le ht.2]⟩
      have hτρ_abs : |cb.τ₀ * ρ| < cb.δ := by rwa [abs_mul, cb.abs_τ₀, one_mul]
      have hτρ_gt : -cb.δ < cb.τ₀ * ρ := (abs_lt.mp hτρ_abs).1
      have hρ_eq : ρ = cb.τ₀ * (cb.τ₀ * ρ) := by rw [← mul_assoc, cb.τ₀_sq, one_mul]
      have hL : cb.τ₀ * (-cb.δ) = ρNeg cb 0 := by dsimp only [ρNeg]; ring
      rcases hi with rfl | rfl
      · have hlt := cb.strictMono_sA_j₀ (rU cb 0) hτρ_gt
        dsimp only at hlt; rw [← hρ_eq, hL] at hlt
        exact hmiss0 _ (hosc_sA cb cb.j₀ hr0_lt.le hρ_lt.le) hlt m hmemA
      · have hlt := cb.strictAnti_sA_j₁ (rU cb 0) hτρ_gt
        dsimp only at hlt; rw [hτ₁, ← hρ_eq, hL] at hlt
        exact hmiss1 _ (hosc_sA cb cb.j₁ hr0_lt.le hρ_lt.le) hlt m hmemA
    · obtain ⟨s2, r2, h2a, h2b, heq⟩ := SA_mem_iff.mp hxA
      have hr2 := abs_lt_2ε_of_σ_mul (by linarith [cb.hε_pos]) h2b.le
      obtain ⟨i, -, ⟨n, hn⟩, -⟩ := cb.cA_eq_cB_box hr2 hρn0_lt heq
      dsimp only [u0] at hn
      have h0 : |b20 cb 0 - cb.tB cb.j₀| < cb.dB := hosc_sB cb cb.j₀ hr0_lt.le hρn0_lt.le
      have h1 : |b21 cb 0 - cb.tB cb.j₁| < cb.dB := hosc_sB cb cb.j₁ hr0_lt.le hρn0_lt.le
      have hpos : 0 < b21 cb 0 - b20 cb 0 := sub_pos.mpr (sB_gap_lt h0 h1).1
      obtain ⟨hi, hn0⟩ := cb.sBBox_in_window_imp_j0_or_j1 hr2.le hρn0_lt.le
        (by linarith [(abs_lt.mp h0).1, mul_le_of_le_one_left hpos.le ht.2, cb.hdB_pos])
        (by linarith [(abs_lt.mp h1).2, mul_nonneg ht.1 hpos.le, cb.hdB_pos]) hn
      rw [hn0, Int.cast_zero, zero_mul] at hn
      have hr2_eq : r2 = cb.σ₀ * (cb.σ₀ * r2) := by rw [← mul_assoc, cb.σ₀_sq, one_mul]
      rcases hi with rfl | rfl
      · have hlt := cb.strictMono_sB_j₀ (ρNeg cb 0) h2b
        dsimp only at hlt; rw [← hr2_eq] at hlt
        have hle : b20 cb 0 ≤ cb.sBBox cb.j₀ r2 (ρNeg cb 0) := by
          linarith [mul_le_of_le_one_left hpos.le ht.2]
        dsimp only [b20, rU] at hle; rw [add_zero] at hle; linarith
      · have hlt := cb.strictAnti_sB_j₁ (ρNeg cb 0) h2b
        dsimp only at hlt; rw [hσ₁, ← hr2_eq] at hlt
        have hle : cb.sBBox cb.j₁ r2 (ρNeg cb 0) ≤ b21 cb 0 := by
          linarith [mul_nonneg ht.1 hpos.le]
        dsimp only [b21, rU] at hle; rw [add_zero] at hle; linarith
    · rcases hxB with ⟨⟨sB, ρ⟩, ⟨hρ, -, -⟩, heq⟩
      have hρ_lt : |ρ| < 2 * cb.δ := by linarith [cb.hδ_pos]
      have hρeq := ((cb.cB_eq_iff hρn0_lt hρ_lt).mp heq.symm).1
      rw [← hρeq, ρNeg, add_zero, abs_neg, abs_mul, cb.abs_τ₀, one_mul,
        abs_of_pos cb.hδ_pos] at hρ
      linarith
  let G₁ : Set (HyperbolicSurface g hg) := e₁ '' (Set.univ ×ˢ {u : Set.Ioo (-η) η | 0 < u.1})
  let G₂ : Set (HyperbolicSurface g hg) := e₂ '' (Set.univ ×ˢ {u : Set.Ioo (-η) η | 0 < u.1})
  have hpos_conn : IsConnected {u : Set.Ioo (-η) η | 0 < u.1} := by
    let incl : Set.Ioo (0 : ℝ) η → Set.Ioo (-η) η := fun x ↦ ⟨x.1, by linarith [x.2.1], x.2.2⟩
    have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
    have hincl_range : Set.range incl = {u : Set.Ioo (-η) η | 0 < u.1} := by
      ext u; simp only [Set.mem_range, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx.1,
        fun hu ↦ ⟨u.1, ⟨hu, u.2.2⟩, Subtype.ext rfl⟩⟩
    have : ConnectedSpace (Set.Ioo (0 : ℝ) η) :=
      isConnected_iff_connectedSpace.mp (isConnected_Ioo hη)
    rw [← hincl_range]
    exact isConnected_range hincl_cont
  have hG₁_conn : IsConnected G₁ := (isConnected_univ.prod hpos_conn).image e₁ he₁_cont.continuousOn
  have hG₂_conn : IsConnected G₂ := (isConnected_univ.prod hpos_conn).image e₂ he₂_cont.continuousOn
  have hG₁_sub : G₁ ⊆ (C₁ ∪ K)ᶜ := by
    rintro _ ⟨⟨θ, u⟩, ⟨-, hu⟩, rfl⟩ (hC | hK)
    · rcases hC with ⟨⟨θ', u'⟩, ⟨-, hu'⟩, heq⟩
      have : u' = u := congrArg Prod.snd (he₁_oe.injective heq)
      have h0 : u.1 = 0 := congrArg Subtype.val (this.symm.trans hu')
      linarith [show 0 < u.1 from hu]
    · exact Set.disjoint_left.mp he₁_disjK ⟨(θ, u), rfl⟩ hK
  have hG₂_sub : G₂ ⊆ (C₂ ∪ K)ᶜ := by
    rintro _ ⟨⟨θ, u⟩, ⟨-, hu⟩, rfl⟩ (hC | hK)
    · rcases hC with ⟨⟨θ', u'⟩, ⟨-, hu'⟩, heq⟩
      have : u' = u := congrArg Prod.snd (he₂_oe.injective heq)
      have h0 : u.1 = 0 := congrArg Subtype.val (this.symm.trans hu')
      linarith [show 0 < u.1 from hu]
    · exact Set.disjoint_left.mp he₂_disjK ⟨(θ, u), rfl⟩ hK
  have hN₁_sub : Set.range e₁ ⊆ (SA cb ∪ SB cb) ∪ C₁ ∪ G₁ := by
    rintro _ ⟨⟨θ, u⟩, rfl⟩
    rcases lt_trichotomy u.1 0 with hneg | hzero | hpos
    · left; left
      have hε_lo : cb.ε / 2 < cb.ε + u.1 := by
        linarith [u.2.1, min_le_left (cb.ε / 4) (cb.δ / 4), cb.hε_pos]
      have hε_hi : cb.ε + u.1 < cb.ε := by linarith
      have hδ_lo : 0 < cb.δ + u.1 := by
        linarith [u.2.1, min_le_right (cb.ε / 4) (cb.δ / 4), cb.hδ_pos]
      have hδ_hi : cb.δ + u.1 < cb.δ := by linarith
      by_cases him : 0 ≤ (θ : ℂ).im
      · rw [show e₁ (θ, u) = P1A cb η (circleHalfParam θ, u) from
          glueCollarOfArcs_of_im_nonneg _ _ him]
        left; exact SA_mem_iff.mpr ⟨_, rU cb u.1,
          by dsimp only [rU]; rw [← mul_assoc, cb.σ₀_sq, one_mul]; linarith [cb.hε_pos],
          by dsimp only [rU]; rw [← mul_assoc, cb.σ₀_sq, one_mul]; exact hε_hi, rfl⟩
      · rw [show e₁ (θ, u) = P1B cb η (circleHalfParam θ, u) from
          glueCollarOfArcs_of_im_neg _ _ (not_le.mp him)]
        right
        have ht := circleHalfParam_mem_Icc θ
        have h0 : |b10 cb u.1 - cb.tB cb.j₀| < cb.dB :=
          hosc_sB cb cb.j₀ (abs_rU_lt (cb := cb) (abs_lt.mpr u.2)).le
            (abs_ρPos_lt (cb := cb) (abs_lt.mpr u.2)).le
        have h1 : |b11 cb u.1 - cb.tB cb.j₁| < cb.dB :=
          hosc_sB cb cb.j₁ (abs_rU_lt (cb := cb) (abs_lt.mpr u.2)).le
            (abs_ρPos_lt (cb := cb) (abs_lt.mpr u.2)).le
        have hposB : 0 < b11 cb u.1 - b10 cb u.1 := sub_pos.mpr (sB_gap_lt h0 h1).1
        refine ⟨(_, ρPos cb u.1), ⟨?_, ?_, ?_⟩, rfl⟩
        · rw [ρPos, abs_mul, cb.abs_τ₀, one_mul, abs_of_pos hδ_lo]; exact hδ_hi
        · have hlt : cb.sBBox cb.j₀ (cb.σ₀ * (cb.ε / 2)) (ρPos cb u.1) < b10 cb u.1 :=
            cb.strictMono_sB_j₀ (ρPos cb u.1) hε_lo
          linarith [mul_nonneg ht.1 hposB.le]
        · have hlt : b11 cb u.1 < cb.sBBox cb.j₁ (cb.σ₀ * (cb.ε / 2)) (ρPos cb u.1) := by
            have h := cb.strictAnti_sB_j₁ (ρPos cb u.1) hε_lo
            dsimp only at h; rwa [hσ₁] at h
          linarith [mul_le_of_le_one_left hposB.le ht.2]
    · left; right; exact ⟨(θ, u), ⟨trivial, Subtype.ext hzero⟩, rfl⟩
    · right; exact ⟨(θ, u), ⟨trivial, hpos⟩, rfl⟩
  have hN₂_sub : Set.range e₂ ⊆ (SA cb ∪ SB cb) ∪ C₂ ∪ G₂ := by
    rintro _ ⟨⟨θ, u⟩, rfl⟩
    rcases lt_trichotomy u.1 0 with hneg | hzero | hpos
    · left; left
      have hε_lo : cb.ε / 2 < cb.ε + u.1 := by
        linarith [u.2.1, min_le_left (cb.ε / 4) (cb.δ / 4), cb.hε_pos]
      have hε_hi : cb.ε + u.1 < cb.ε := by linarith
      have hδ_lo : 0 < cb.δ + u.1 := by
        linarith [u.2.1, min_le_right (cb.ε / 4) (cb.δ / 4), cb.hδ_pos]
      have hδ_hi : cb.δ + u.1 < cb.δ := by linarith
      by_cases him : 0 ≤ (θ : ℂ).im
      · rw [show e₂ (θ, u) = P2A cb η (circleHalfParam θ, u) from
          glueCollarOfArcs_of_im_nonneg _ _ him]
        left; exact SA_mem_iff.mpr ⟨_, rU cb u.1,
          by dsimp only [rU]; rw [← mul_assoc, cb.σ₀_sq, one_mul]; linarith [cb.hε_pos],
          by dsimp only [rU]; rw [← mul_assoc, cb.σ₀_sq, one_mul]; exact hε_hi, rfl⟩
      · rw [show e₂ (θ, u) = P2B cb η (circleHalfParam θ, u) from
          glueCollarOfArcs_of_im_neg _ _ (not_le.mp him)]
        right
        have ht := circleHalfParam_mem_Icc θ
        have h0 : |b20 cb u.1 - cb.tB cb.j₀| < cb.dB :=
          hosc_sB cb cb.j₀ (abs_rU_lt (cb := cb) (abs_lt.mpr u.2)).le
            (abs_ρNeg_lt (cb := cb) (abs_lt.mpr u.2)).le
        have h1 : |b21 cb u.1 - cb.tB cb.j₁| < cb.dB :=
          hosc_sB cb cb.j₁ (abs_rU_lt (cb := cb) (abs_lt.mpr u.2)).le
            (abs_ρNeg_lt (cb := cb) (abs_lt.mpr u.2)).le
        have hposB : 0 < b21 cb u.1 - b20 cb u.1 := sub_pos.mpr (sB_gap_lt h0 h1).1
        refine ⟨(_, ρNeg cb u.1), ⟨?_, ?_, ?_⟩, rfl⟩
        · rw [ρNeg, abs_neg, abs_mul, cb.abs_τ₀, one_mul, abs_of_pos hδ_lo]; exact hδ_hi
        · have hlt : cb.sBBox cb.j₀ (cb.σ₀ * (cb.ε / 2)) (ρNeg cb u.1) < b20 cb u.1 :=
            cb.strictMono_sB_j₀ (ρNeg cb u.1) hε_lo
          linarith [mul_le_of_le_one_left hposB.le ht.2]
        · have hlt : b21 cb u.1 < cb.sBBox cb.j₁ (cb.σ₀ * (cb.ε / 2)) (ρNeg cb u.1) := by
            have h := cb.strictAnti_sB_j₁ (ρNeg cb u.1) hε_lo
            dsimp only at h; rwa [hσ₁] at h
          linarith [mul_nonneg ht.1 hposB.le]
    · left; right; exact ⟨(θ, u), ⟨trivial, Subtype.ext hzero⟩, rfl⟩
    · right; exact ⟨(θ, u), ⟨trivial, hpos⟩, rfl⟩
  obtain ⟨hP_open, hP_conn, hP_sub, hH_open, hH_sub, hPH_disj, hA_clP, hA_clH⟩ :=
    pants_basic cb hopp
  have hA_conn : IsConnected (geodesicSet hg α) := by
    obtain ⟨eA⟩ := (geodesicSet_isEssential hg α).1
    have hrg : (Subtype.val ∘ eA) '' Set.univ = geodesicSet hg α := by
      ext x; simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (eA u).2,
        fun hx ↦ ⟨eA.symm ⟨x, hx⟩, congrArg Subtype.val (eA.apply_symm_apply _)⟩⟩
    exact hrg ▸ isConnected_univ.image _ (continuous_subtype_val.comp eA.continuous).continuousOn
  have hfrP : frontier (SA cb ∪ SB cb) ∩ (geodesicSet hg α ∪ K)ᶜ ⊆ C₁ ∪ C₂ := by
    rw [hC₁_eq, hC₂_eq]; exact pants_frontier_subset cb hopp u0 rfl
  have hdisj_or := isConnected_compl_union_of_pants_boundary hK_closed hK_conn hα_conn hA_conn
    (Set.disjoint_iUnion₂_right.mpr hα_disj) hP_open hP_conn hP_sub hH_open hH_sub hPH_disj
    hA_clP hA_clH hC₁_closed hC₂_closed hC₁_sub hC₂_sub hC₁_disjP hC₂_disjP hfrP
    he₁_oe.isOpen_range (Set.image_subset_range _ _) hN₁_sub hG₁_conn hG₁_sub
    he₂_oe.isOpen_range (Set.image_subset_range _ _) hN₂_sub hG₂_conn hG₂_sub
  have hfinish : ∀ {e : Circle × Set.Ioo (-η) η → HyperbolicSurface g hg},
      Topology.IsOpenEmbedding e → Disjoint (Set.range e) K →
      Disjoint (e '' (Set.univ ×ˢ {u0})) (geodesicSet hg α) →
      IsConnected (e '' (Set.univ ×ˢ {u0}) ∪ K)ᶜ →
      (e '' (Set.univ ×ˢ {u0}) ∩ geodesicSet hg β).encard ≤ ((cb.k - 2 : ℕ) : ℕ∞) →
      ∃ γ : EssentialCurveClass (HyperbolicSurface g hg),
        (∀ E ∈ F, Disjoint (geodesicSet hg γ) (geodesicSet hg E)) ∧
        IsConnected (geodesicSet hg γ ∪ K)ᶜ ∧
        (geodesicSet hg γ ∩ geodesicSet hg α).ncard ≤ 1 ∧
        (geodesicSet hg γ ∩ geodesicSet hg β).ncard <
          (geodesicSet hg α ∩ geodesicSet hg β).ncard := by
    intro e he_oe he_disjK hC_disjA hC_conn hCB_le
    obtain ⟨hC_ess, hγ_disjF, hγ_conn⟩ :=
      exists_dual_and_nonSeparatingRel_of_openCollar hg F hK_conn hη he_oe he_disjK hC_disjA hC_conn
    set γ : EssentialCurveClass (HyperbolicSurface g hg) := EssentialCurveClass.mk _ hC_ess
    have hγ_ne_α : γ ≠ α := by
      intro hγα
      have h1 : (cb.k : ℕ∞) ≤ ((cb.k - 2 : ℕ) : ℕ∞) := by
        calc (cb.k : ℕ∞)
            = (geodesicSet hg α ∩ geodesicSet hg β).encard := by
              rw [cb.hk_eq, (finite_inter_geodesicSet hg hαβ_ne).cast_ncard_eq]
          _ = geomIntersectionNum α β :=
              (geomIntersectionNum_eq_encard_geodesicSet hg hαβ_ne).symm
          _ = geomIntersectionNum γ β := by rw [hγα]
          _ ≤ (e '' (Set.univ ×ˢ {u0}) ∩ geodesicSet hg β).encard :=
              geomIntersectionNum_le_encard rfl (mk_geodesicSet hg β)
          _ ≤ ((cb.k - 2 : ℕ) : ℕ∞) := hCB_le
      have h2 : cb.k ≤ cb.k - 2 := by exact_mod_cast h1
      have hk := cb.hk_ge; omega
    have hγ_ne_β : γ ≠ β := by
      intro hγβ
      have h1 : (cb.k : ℕ∞) ≤ 0 := by
        calc (cb.k : ℕ∞)
            = (geodesicSet hg β ∩ geodesicSet hg α).encard := by
              rw [Set.inter_comm, cb.hk_eq, (finite_inter_geodesicSet hg hαβ_ne).cast_ncard_eq]
          _ = geomIntersectionNum β α :=
              (geomIntersectionNum_eq_encard_geodesicSet hg hαβ_ne.symm).symm
          _ = geomIntersectionNum γ α := by rw [hγβ]
          _ ≤ (e '' (Set.univ ×ˢ {u0}) ∩ geodesicSet hg α).encard :=
              geomIntersectionNum_le_encard rfl (mk_geodesicSet hg α)
          _ = 0 := by rw [hC_disjA.inter_eq, Set.encard_empty]
      have h2 : cb.k ≤ 0 := by exact_mod_cast h1
      have hk := cb.hk_ge; omega
    have hγα_le : (geodesicSet hg γ ∩ geodesicSet hg α).ncard ≤ 1 := by
      have h0 : (geodesicSet hg γ ∩ geodesicSet hg α).encard = 0 := by
        refine le_antisymm ?_ bot_le
        calc (geodesicSet hg γ ∩ geodesicSet hg α).encard
            = geomIntersectionNum γ α :=
              (geomIntersectionNum_eq_encard_geodesicSet hg hγ_ne_α).symm
          _ ≤ (e '' (Set.univ ×ˢ {u0}) ∩ geodesicSet hg α).encard :=
              geomIntersectionNum_le_encard rfl (mk_geodesicSet hg α)
          _ = 0 := by rw [hC_disjA.inter_eq, Set.encard_empty]
      rw [Set.encard_eq_zero.mp h0, Set.ncard_empty]; omega
    have hγβ_lt : (geodesicSet hg γ ∩ geodesicSet hg β).ncard <
        (geodesicSet hg α ∩ geodesicSet hg β).ncard := by
      have henc : (geodesicSet hg γ ∩ geodesicSet hg β).encard ≤ ((cb.k - 2 : ℕ) : ℕ∞) := by
        calc (geodesicSet hg γ ∩ geodesicSet hg β).encard
            = geomIntersectionNum γ β :=
              (geomIntersectionNum_eq_encard_geodesicSet hg hγ_ne_β).symm
          _ ≤ (e '' (Set.univ ×ˢ {u0}) ∩ geodesicSet hg β).encard :=
              geomIntersectionNum_le_encard rfl (mk_geodesicSet hg β)
          _ ≤ ((cb.k - 2 : ℕ) : ℕ∞) := hCB_le
      rw [← cb.hk_eq]
      have hle : (geodesicSet hg γ ∩ geodesicSet hg β).ncard ≤ cb.k - 2 := by
        have := (finite_inter_geodesicSet hg hγ_ne_β).cast_ncard_eq ▸ henc
        exact_mod_cast this
      have hk := cb.hk_ge; omega
    exact ⟨γ, hγ_disjF, hγ_conn, hγα_le, hγβ_lt⟩
  rcases hdisj_or with hC₁_conn | hC₂_conn
  · refine hfinish he₁_oe he₁_disjK hC₁_disjA hC₁_conn ?_
    have hsub : C₁ ∩ geodesicSet hg β ⊆
        ((fun s : ℝ ↦ cb.cA s (rU cb 0)) '' Set.Icc (a10 cb 0) (a11 cb 0)) ∩
          geodesicSet hg β := by
      rw [hC₁_eq]
      rintro _ ⟨⟨t, ht, rfl⟩ | ⟨t, -, rfl⟩, hxB⟩
      · have h0A : |a10 cb 0 - cb.sA cb.j₀| < cb.dA := hosc_sA cb cb.j₀ hr0_lt.le hρp0_lt.le
        have h1A : |a11Raw cb 0 - cb.sA cb.j₁| < cb.dA := hosc_sA cb cb.j₁ hr0_lt.le hρp0_lt.le
        obtain ⟨hgt, -, -, -⟩ := cb.sA_arc_bounds cb.j₀_ne_j₁ h0A h1A
        have hpos : 0 < a11 cb 0 - a10 cb 0 := by
          dsimp only [a11]; linarith [cb.hdA_pos]
        exact ⟨⟨a10 cb 0 + t * (a11 cb 0 - a10 cb 0),
          ⟨by linarith [mul_nonneg ht.1 hpos.le],
            by linarith [mul_le_of_le_one_left hpos.le ht.2]⟩, rfl⟩, hxB⟩
      · exfalso; dsimp only [P1B, u0] at hxB
        rw [cb.cB_mem_B_iff _ hρp0_lt] at hxB
        have hmul := congrArg (cb.τ₀ * ·) hxB
        dsimp only [ρPos] at hmul; rw [← mul_assoc, cb.τ₀_sq, one_mul, mul_zero] at hmul
        linarith [cb.hδ_pos]
    have h0A : |a10 cb 0 - cb.sA cb.j₀| < cb.dA := hosc_sA cb cb.j₀ hr0_lt.le hρp0_lt.le
    have h1A : |a11Raw cb 0 - cb.sA cb.j₁| < cb.dA := hosc_sA cb cb.j₁ hr0_lt.le hρp0_lt.le
    obtain ⟨-, -, hmiss0, hmiss1⟩ := cb.sA_arc_bounds cb.j₀_ne_j₁ h0A h1A
    refine (Set.encard_le_encard hsub).trans (cb.cA_inter_B_encard_le hr0_lt ?_ ?_)
    · exact hmiss0 _ (hosc_sA cb cb.j₀ hr0_lt.le h0δ)
        (by simpa [a10, ρPos] using cb.strictMono_sA_j₀ (rU cb 0) cb.hδ_pos)
    · exact hmiss1 _ (hosc_sA cb cb.j₁ hr0_lt.le h0δ)
        (by
          have h := cb.strictAnti_sA_j₁ (rU cb 0) cb.hδ_pos
          dsimp only at h; rw [hτ₁] at h; simpa [a11Raw, ρPos] using h)
  · refine hfinish he₂_oe he₂_disjK hC₂_disjA hC₂_conn ?_
    have hsub : C₂ ∩ geodesicSet hg β ⊆
        ((fun s : ℝ ↦ cb.cA s (rU cb 0)) '' Set.Icc (a20 cb 0) (a21 cb 0)) ∩
          geodesicSet hg β := by
      rw [hC₂_eq]
      rintro _ ⟨⟨t, ht, rfl⟩ | ⟨t, -, rfl⟩, hxB⟩
      · have h0A : |a20 cb 0 - cb.sA cb.j₁| < cb.dA := hosc_sA cb cb.j₁ hr0_lt.le hρn0_lt.le
        have h1A : |a21Raw cb 0 - cb.sA cb.j₀| < cb.dA := hosc_sA cb cb.j₀ hr0_lt.le hρn0_lt.le
        obtain ⟨hgt, -, -, -⟩ := cb.sA_arc_bounds cb.j₀_ne_j₁.symm h0A h1A
        have hpos : 0 < a21 cb 0 - a20 cb 0 := by
          dsimp only [a21]; linarith [cb.hdA_pos]
        exact ⟨⟨a20 cb 0 + t * (a21 cb 0 - a20 cb 0),
          ⟨by linarith [mul_nonneg ht.1 hpos.le],
            by linarith [mul_le_of_le_one_left hpos.le ht.2]⟩, rfl⟩, hxB⟩
      · exfalso; dsimp only [P2B, u0] at hxB
        rw [cb.cB_mem_B_iff _ hρn0_lt] at hxB
        have hmul := congrArg (cb.τ₀ * ·) hxB
        dsimp only [ρNeg] at hmul
        have h1 : cb.τ₀ * -(cb.τ₀ * (cb.δ + 0)) = -cb.δ := by
          calc _ = -(cb.τ₀ * cb.τ₀) * cb.δ := by ring
            _ = -cb.δ := by rw [cb.τ₀_sq]; ring
        rw [h1, mul_zero] at hmul; linarith [cb.hδ_pos]
    have h0A : |a20 cb 0 - cb.sA cb.j₁| < cb.dA := hosc_sA cb cb.j₁ hr0_lt.le hρn0_lt.le
    have h1A : |a21Raw cb 0 - cb.sA cb.j₀| < cb.dA := hosc_sA cb cb.j₀ hr0_lt.le hρn0_lt.le
    obtain ⟨-, -, hmiss1, hmiss0⟩ := cb.sA_arc_bounds cb.j₀_ne_j₁.symm h0A h1A
    refine (Set.encard_le_encard hsub).trans (cb.cA_inter_B_encard_le hr0_lt ?_ ?_)
    · exact hmiss0 _ (hosc_sA cb cb.j₀ hr0_lt.le h0δ)
        (by
          have h := cb.strictMono_sA_j₀ (rU cb 0) (neg_lt_zero.mpr cb.hδ_pos)
          have hL : cb.τ₀ * -cb.δ = ρNeg cb 0 := by dsimp only [ρNeg]; ring
          simpa [a21Raw, hL] using h)
    · exact hmiss1 _ (hosc_sA cb cb.j₁ hr0_lt.le h0δ)
        (by
          have h := cb.strictAnti_sA_j₁ (rU cb 0) (neg_lt_zero.mpr cb.hδ_pos)
          dsimp only at h; rw [hτ₁] at h
          have hL : cb.τ₀ * -cb.δ = ρNeg cb 0 := by dsimp only [ρNeg]; ring
          simpa [a20, hL] using h)

/-- **Geodesic intersection-number reduction for relative non-separating curves**: given distinct
essential curve classes `α, β` on `HyperbolicSurface g hg` (`2 ≤ g`) disjoint from a finite curve
system `F` with `(⋃ E ∈ F, geodesicSet hg E)ᶜ` and
`(geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ` connected and
`2 ≤ (geodesicSet hg α ∩ geodesicSet hg β).ncard`, there exists an essential curve class `γ`
disjoint from `F` with `(geodesicSet hg γ ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ` connected,
`(geodesicSet hg γ ∩ geodesicSet hg α).ncard ≤ 1`, and
`(geodesicSet hg γ ∩ geodesicSet hg β).ncard < (geodesicSet hg α ∩ geodesicSet hg β).ncard`. -/
theorem exists_nonSeparatingRel_inter_lt {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    (hK_conn : IsConnected (⋃ E ∈ F, geodesicSet hg E)ᶜ)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hα_disj : ∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E))
    (hβ_disj : ∀ E ∈ F, Disjoint (geodesicSet hg β) (geodesicSet hg E))
    (hα_conn : IsConnected (geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ)
    (hαβ_ne : α ≠ β)
    (hk_ge : 2 ≤ (geodesicSet hg α ∩ geodesicSet hg β).ncard) :
    ∃ γ : EssentialCurveClass (HyperbolicSurface g hg),
      (∀ E ∈ F, Disjoint (geodesicSet hg γ) (geodesicSet hg E)) ∧
      IsConnected (geodesicSet hg γ ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ ∧
      (geodesicSet hg γ ∩ geodesicSet hg α).ncard ≤ 1 ∧
      (geodesicSet hg γ ∩ geodesicSet hg β).ncard <
        (geodesicSet hg α ∩ geodesicSet hg β).ncard := by
  obtain ⟨cb⟩ := exists_crossingBoxes hg F hαβ_ne hα_disj hβ_disj hk_ge
  by_cases hsame : cb.sgn cb.j₀ = cb.sgn cb.j₁
  · exact exists_nonSeparatingRel_inter_sameSign hg F cb hK_conn hα_disj hsame
  · exact exists_nonSeparatingRel_inter_oppSign hg F cb hK_conn hα_disj hα_conn hαβ_ne hsame

end OppSignSurgery

end TopologicalSpace
