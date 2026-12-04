module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.CurveChainBoxes

import PaperLib.Topology.SurfaceMappingClass.PantsGeodesic
import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistArcRemoval
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistCollarCrossing

/-!
# Geodesic Intersection Surgery for Relative Non-Separating Curve Chains

Geometric and point-set topological surgery lemmas supporting the Curve-Chain Transitivity and
Orientation-Reversal Theorems on `TopologicalSpace.HyperbolicSurface g hg` (`2 ≤ g`):

1. `TopologicalSpace.isConnected_compl_union_of_pants_boundary`: pair-of-pants non-separation
   criterion inside a connected open complement `Kᶜ`.
2. `TopologicalSpace.exists_nonSeparatingRel_inter_sameSign`: intersection-number reduction in the
   same-sign adjacent-crossing case (`cb.sgn cb.j₀ = cb.sgn cb.j₁`).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Pair-of-Pants Non-Separation Criterion -/

section PantsNonSeparation

/-- **Pair-of-pants non-separation lemma**: inside a connected open set `Kᶜ`, suppose `A` is closed
and connected with `(A ∪ K)ᶜ` connected. Suppose `P` is a connected open region in `(A ∪ K)ᶜ`,
`H_opp` is a connected open region in `(A ∪ K)ᶜ` disjoint from `P`, with `A ⊆ closure P` and
`A ⊆ closure H_opp`. Suppose `C₁, C₂ ⊆ Kᶜ \ A` are closed curves with open collars `N₁, N₂ ⊆ Kᶜ`
such that `frontier P ∩ (A ∪ K)ᶜ ⊆ C₁ ∪ C₂`, and for each `i ∈ {1, 2}`, `Nᵢ ⊆ P ∪ Cᵢ ∪ Gᵢ` where
`Gᵢ ⊆ (Cᵢ ∪ K)ᶜ` is connected. Then at least one of `(C₁ ∪ K)ᶜ`, `(C₂ ∪ K)ᶜ` is connected. -/
theorem isConnected_compl_union_of_pants_boundary {X : Type*} [TopologicalSpace X]
    {K A P H_opp C₁ C₂ N₁ N₂ G₁ G₂ : Set X}
    (hK_closed : IsClosed K)
    (hK_conn : IsConnected Kᶜ) (hAK_conn : IsConnected (A ∪ K)ᶜ)
    (hA_conn : IsConnected A) (hA_disjK : Disjoint A K)
    (hP_open : IsOpen P) (hP_conn : IsConnected P) (hP_sub : P ⊆ (A ∪ K)ᶜ)
    (hH_open : IsOpen H_opp) (hH_sub : H_opp ⊆ (A ∪ K)ᶜ) (hPH_disj : Disjoint P H_opp)
    (hA_clP : A ⊆ closure P) (hA_clH : A ⊆ closure H_opp)
    (hC₁_closed : IsClosed C₁) (hC₂_closed : IsClosed C₂)
    (hC₁_sub : C₁ ⊆ (A ∪ K)ᶜ) (hC₂_sub : C₂ ⊆ (A ∪ K)ᶜ)
    (hC₁_disjP : Disjoint C₁ P) (hC₂_disjP : Disjoint C₂ P)
    (hfrP : frontier P ∩ (A ∪ K)ᶜ ⊆ C₁ ∪ C₂)
    (hN₁_open : IsOpen N₁) (hC₁_N₁ : C₁ ⊆ N₁) (hN₁_sub : N₁ ⊆ P ∪ C₁ ∪ G₁)
    (hG₁_conn : IsConnected G₁) (hG₁_sub : G₁ ⊆ (C₁ ∪ K)ᶜ)
    (hN₂_open : IsOpen N₂) (hC₂_N₂ : C₂ ⊆ N₂) (hN₂_sub : N₂ ⊆ P ∪ C₂ ∪ G₂)
    (hG₂_conn : IsConnected G₂) (hG₂_sub : G₂ ⊆ (C₂ ∪ K)ᶜ) :
    IsConnected (C₁ ∪ K)ᶜ ∨ IsConnected (C₂ ∪ K)ᶜ := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hnc₁, hnc₂⟩
  have hsep : ∀ {C N G : Set X}, IsClosed C → C ⊆ (A ∪ K)ᶜ → Disjoint C P →
      IsOpen N → C ⊆ N → N ⊆ P ∪ C ∪ G → IsConnected G → G ⊆ (C ∪ K)ᶜ →
      ¬ IsConnected (C ∪ K)ᶜ →
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V = (C ∪ K)ᶜ ∧
        P ⊆ U ∧ A ⊆ U ∧ G ⊆ V := by
    intro C N G hC_cl hC_sub hC_djP hN_o hCN hN_sub hG_c hG_sub hnc
    have hP_subCK : P ⊆ (C ∪ K)ᶜ := fun x hxP hCK ↦
      hCK.elim (fun hC ↦ Set.disjoint_left.mp hC_djP hC hxP)
        (fun hK ↦ hP_sub hxP (Or.inr hK))
    have hCK_ne : (C ∪ K)ᶜ.Nonempty := hP_conn.nonempty.mono hP_subCK
    have hCK_open : IsOpen (C ∪ K)ᶜ := (hC_cl.union hK_closed).isOpen_compl
    have hnp : ¬ IsPreconnected (C ∪ K)ᶜ := fun h ↦ hnc ⟨hCK_ne, h⟩
    simp only [IsPreconnected, not_forall, Set.not_nonempty_iff_eq_empty] at hnp
    obtain ⟨U₀, V₀, hU₀_o, hV₀_o, hcov₀, hneU₀, hneV₀, hdisj₀⟩ := hnp
    let U₁ : Set X := U₀ ∩ (C ∪ K)ᶜ
    let V₁ : Set X := V₀ ∩ (C ∪ K)ᶜ
    have hU₁_o : IsOpen U₁ := hU₀_o.inter hCK_open
    have hV₁_o : IsOpen V₁ := hV₀_o.inter hCK_open
    have hUV₁_disj : Disjoint U₁ V₁ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have : x ∈ (C ∪ K)ᶜ ∩ (U₀ ∩ V₀) := ⟨hx1.2, hx1.1, hx2.1⟩
      rw [hdisj₀] at this; exact this
    have hUV₁_eq : U₁ ∪ V₁ = (C ∪ K)ᶜ := by
      ext x; constructor
      · rintro (h | h) <;> exact h.2
      · intro hx; rcases hcov₀ hx with h1 | h2
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨h2, hx⟩
    have hneU₁ : U₁.Nonempty :=
      hneU₀.mono (show (C ∪ K)ᶜ ∩ U₀ ⊆ U₁ from fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1⟩)
    have hneV₁ : V₁.Nonempty :=
      hneV₀.mono (show (C ∪ K)ᶜ ∩ V₀ ⊆ V₁ from fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1⟩)
    have hconn_side : ∀ {S : Set X} {U V : Set X}, IsConnected S → IsOpen U → IsOpen V →
        Disjoint U V → S ⊆ U ∪ V → S ⊆ U ∨ S ⊆ V := by
      intro S U V hSc hUo hVo hdj hsub
      by_cases h1 : (S ∩ U).Nonempty
      · by_cases h2 : (S ∩ V).Nonempty
        · obtain ⟨y, -, hy1, hy2⟩ := hSc.isPreconnected U V hUo hVo hsub h1 h2
          exact absurd hy2 (Set.disjoint_left.mp hdj hy1)
        · exact Or.inl fun x hx ↦ (hsub hx).resolve_right fun h ↦ h2 ⟨x, hx, h⟩
      · exact Or.inr fun x hx ↦ (hsub hx).resolve_left fun h ↦ h1 ⟨x, hx, h⟩
    have hfinish : ∀ (U V : Set X), IsOpen U → IsOpen V → Disjoint U V → U ∪ V = (C ∪ K)ᶜ →
        V.Nonempty → P ⊆ U →
        ∃ U' V' : Set X, IsOpen U' ∧ IsOpen V' ∧ Disjoint U' V' ∧ U' ∪ V' = (C ∪ K)ᶜ ∧
          P ⊆ U' ∧ A ⊆ U' ∧ G ⊆ V' := by
      intro U V hUo hVo hdj huv hVne hPU
      have hA_subCK : A ⊆ (C ∪ K)ᶜ := fun x hxA hCK ↦
        hCK.elim (fun hC ↦ hC_sub hC (Or.inl hxA)) (Set.disjoint_left.mp hA_disjK hxA)
      have hAU : A ⊆ U :=
        (hconn_side hA_conn hUo hVo hdj (huv.symm ▸ hA_subCK)).resolve_right fun hAV ↦ by
          obtain ⟨x, hxA⟩ := hA_conn.nonempty
          obtain ⟨y, hyV, hyP⟩ := _root_.mem_closure_iff.mp (hA_clP hxA) V hVo (hAV hxA)
          exact Set.disjoint_left.mp hdj (hPU hyP) hyV
      have hGV : G ⊆ V :=
        (hconn_side hG_c hUo hVo hdj (huv.symm ▸ hG_sub)).resolve_left fun hGU ↦ by
          have hUN_open : IsOpen (U ∪ N) := hUo.union hN_o
          have hUN_disjV : Disjoint (U ∪ N) V := by
            rw [Set.disjoint_union_left]
            refine ⟨hdj, Set.disjoint_left.mpr fun x hxN hxV ↦ ?_⟩
            rcases hN_sub hxN with (hxP | hxC) | hxG
            · exact Set.disjoint_left.mp hdj (hPU hxP) hxV
            · have hxCK : x ∈ (C ∪ K)ᶜ := huv ▸ Or.inr hxV
              exact hxCK (Or.inl hxC)
            · exact Set.disjoint_left.mp hdj (hGU hxG) hxV
          have hcovK : Kᶜ ⊆ (U ∪ N) ∪ V := fun x hxK ↦ by
            by_cases hxC : x ∈ C
            · exact Or.inl (Or.inr (hCN hxC))
            · have hxCK : x ∈ (C ∪ K)ᶜ := fun h ↦ h.elim hxC hxK
              rcases (huv ▸ hxCK : x ∈ U ∪ V) with hU | hV
              · exact Or.inl (Or.inl hU)
              · exact Or.inr hV
          have hne1K : (Kᶜ ∩ (U ∪ N)).Nonempty := by
            obtain ⟨x, hxP⟩ := hP_conn.nonempty
            exact ⟨x, fun hK ↦ hP_sub hxP (Or.inr hK), Or.inl (hPU hxP)⟩
          have hne2K : (Kᶜ ∩ V).Nonempty := by
            obtain ⟨x, hxV⟩ := hVne
            have hxCK : x ∈ (C ∪ K)ᶜ := huv ▸ Or.inr hxV
            exact ⟨x, fun hK ↦ hxCK (Or.inr hK), hxV⟩
          obtain ⟨y, -, hy1, hy2⟩ :=
            hK_conn.isPreconnected (U ∪ N) V hUN_open hVo hcovK hne1K hne2K
          exact Set.disjoint_left.mp hUN_disjV hy1 hy2
      exact ⟨U, V, hUo, hVo, hdj, huv, hPU, hAU, hGV⟩
    rcases hconn_side hP_conn hU₁_o hV₁_o hUV₁_disj (hUV₁_eq.symm ▸ hP_subCK) with hP1 | hP2
    · exact hfinish U₁ V₁ hU₁_o hV₁_o hUV₁_disj hUV₁_eq hneV₁ hP1
    · exact hfinish V₁ U₁ hV₁_o hU₁_o hUV₁_disj.symm
        (by rw [Set.union_comm]; exact hUV₁_eq) hneU₁ hP2
  obtain ⟨U₁, V₁, hU₁_o, hV₁_o, hUV₁_disj, hUV₁_eq, hPU₁, hAU₁, hG₁V₁⟩ :=
    hsep hC₁_closed hC₁_sub hC₁_disjP hN₁_open hC₁_N₁ hN₁_sub hG₁_conn hG₁_sub hnc₁
  obtain ⟨U₂, V₂, hU₂_o, hV₂_o, hUV₂_disj, hUV₂_eq, hPU₂, hAU₂, hG₂V₂⟩ :=
    hsep hC₂_closed hC₂_sub hC₂_disjP hN₂_open hC₂_N₂ hN₂_sub hG₂_conn hG₂_sub hnc₂
  let M : Set X := (U₁ ∩ U₂) \ closure P
  have hM_open : IsOpen M := (hU₁_o.inter hU₂_o).sdiff isClosed_closure
  have hM_ne : ((A ∪ K)ᶜ ∩ M).Nonempty := by
    obtain ⟨a, haA⟩ := hA_conn.nonempty
    obtain ⟨x, hxU, hxH⟩ := _root_.mem_closure_iff.mp (hA_clH haA) (U₁ ∩ U₂)
      (hU₁_o.inter hU₂_o) ⟨hAU₁ haA, hAU₂ haA⟩
    have hx_not_clP : x ∉ closure P := fun hcl ↦ by
      obtain ⟨y, hyH, hyP⟩ := _root_.mem_closure_iff.mp hcl H_opp hH_open hxH
      exact Set.disjoint_left.mp hPH_disj hyP hyH
    exact ⟨x, hH_sub hxH, hxU, hx_not_clP⟩
  have hP_compl : ((A ∪ K)ᶜ ∩ (closure M)ᶜ).Nonempty := by
    obtain ⟨p, hpP⟩ := hP_conn.nonempty
    refine ⟨p, hP_sub hpP, fun hcl ↦ ?_⟩
    obtain ⟨y, hyP, hyM⟩ := _root_.mem_closure_iff.mp hcl P hP_open hpP
    exact hyM.2 (subset_closure hyP)
  have hclM_sub : closure M ∩ (A ∪ K)ᶜ ⊆ M := by
    intro z ⟨hz_cl, hzAK⟩
    have hz_not_C₁ : z ∉ C₁ := fun hzC₁ ↦ by
      obtain ⟨y, hyN₁, hyM⟩ := _root_.mem_closure_iff.mp hz_cl N₁ hN₁_open (hC₁_N₁ hzC₁)
      rcases hN₁_sub hyN₁ with (hyP | hyC₁) | hyG₁
      · exact hyM.2 (subset_closure hyP)
      · exact (hUV₁_eq ▸ Or.inl hyM.1.1 : y ∈ (C₁ ∪ K)ᶜ) (Or.inl hyC₁)
      · exact Set.disjoint_left.mp hUV₁_disj hyM.1.1 (hG₁V₁ hyG₁)
    have hz_not_C₂ : z ∉ C₂ := fun hzC₂ ↦ by
      obtain ⟨y, hyN₂, hyM⟩ := _root_.mem_closure_iff.mp hz_cl N₂ hN₂_open (hC₂_N₂ hzC₂)
      rcases hN₂_sub hyN₂ with (hyP | hyC₂) | hyG₂
      · exact hyM.2 (subset_closure hyP)
      · exact (hUV₂_eq ▸ Or.inl hyM.1.2 : y ∈ (C₂ ∪ K)ᶜ) (Or.inl hyC₂)
      · exact Set.disjoint_left.mp hUV₂_disj hyM.1.2 (hG₂V₂ hyG₂)
    have hz_not_clP : z ∉ closure P := by
      intro hz_clP
      by_cases hzP : z ∈ P
      · obtain ⟨y, hyP, hyM⟩ := _root_.mem_closure_iff.mp hz_cl P hP_open hzP
        exact hyM.2 (subset_closure hyP)
      · have hz_fr : z ∈ frontier P ∩ (A ∪ K)ᶜ :=
          ⟨⟨hz_clP, by rwa [hP_open.interior_eq]⟩, hzAK⟩
        rcases hfrP hz_fr with hzC₁ | hzC₂
        · exact hz_not_C₁ hzC₁
        · exact hz_not_C₂ hzC₂
    have hzU₁ : z ∈ U₁ := by
      have hzCK₁ : z ∈ (C₁ ∪ K)ᶜ := fun h ↦ h.elim hz_not_C₁ fun hK ↦ hzAK (Or.inr hK)
      rcases (hUV₁_eq ▸ hzCK₁ : z ∈ U₁ ∪ V₁) with hU | hV
      · exact hU
      · obtain ⟨y, hyV, hyM⟩ := _root_.mem_closure_iff.mp hz_cl V₁ hV₁_o hV
        exact absurd hyV (Set.disjoint_left.mp hUV₁_disj hyM.1.1)
    have hzU₂ : z ∈ U₂ := by
      have hzCK₂ : z ∈ (C₂ ∪ K)ᶜ := fun h ↦ h.elim hz_not_C₂ fun hK ↦ hzAK (Or.inr hK)
      rcases (hUV₂_eq ▸ hzCK₂ : z ∈ U₂ ∪ V₂) with hU | hV
      · exact hU
      · obtain ⟨y, hyV, hyM⟩ := _root_.mem_closure_iff.mp hz_cl V₂ hV₂_o hV
        exact absurd hyV (Set.disjoint_left.mp hUV₂_disj hyM.1.2)
    exact ⟨⟨hzU₁, hzU₂⟩, hz_not_clP⟩
  have hcov_AK : (A ∪ K)ᶜ ⊆ M ∪ (closure M)ᶜ := fun z hz ↦ by
    by_cases hcl : z ∈ closure M
    · exact Or.inl (hclM_sub ⟨hcl, hz⟩)
    · exact Or.inr hcl
  obtain ⟨y, -, hyM, hyncl⟩ :=
    hAK_conn.isPreconnected M (closure M)ᶜ hM_open isClosed_closure.isOpen_compl
      hcov_AK hM_ne hP_compl
  exact hyncl (subset_closure hyM)

end PantsNonSeparation

/-! ### Section 2: Same-Sign Crossing Surgery -/

section SurgeryCases

/-- **Same-sign crossing reduction**: if the first two crossings `cb.j₀` and `cb.j₁` along `β`
have equal crossing signs (`cb.sgn cb.j₀ = cb.sgn cb.j₁`), then there exists a curve `γ`
non-separating relative to `F` with `(geodesicSet hg γ ∩ geodesicSet hg α).ncard ≤ 1` and
`(geodesicSet hg γ ∩ geodesicSet hg β).ncard < (geodesicSet hg α ∩ geodesicSet hg β).ncard`. -/
lemma exists_nonSeparatingRel_inter_sameSign {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (cb : CrossingBoxes hg F α β)
    (hK_conn : IsConnected (⋃ E ∈ F, geodesicSet hg E)ᶜ)
    (hα_disj : ∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E))
    (hsame : cb.sgn cb.j₀ = cb.sgn cb.j₁) :
    ∃ γ : EssentialCurveClass (HyperbolicSurface g hg),
      (∀ E ∈ F, Disjoint (geodesicSet hg γ) (geodesicSet hg E)) ∧
      IsConnected (geodesicSet hg γ ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ ∧
      (geodesicSet hg γ ∩ geodesicSet hg α).ncard ≤ 1 ∧
      (geodesicSet hg γ ∩ geodesicSet hg β).ncard <
        (geodesicSet hg α ∩ geodesicSet hg β).ncard := by
  have hσ_eq : cb.σ₁ = -cb.σ₀ := by
    rw [cb.σ₁_def, cb.σ₀_def, ← hsame]; split_ifs <;> norm_num
  have hτ_eq : cb.τ₁ = -cb.τ₀ := by
    rw [cb.τ₁_def, cb.τ₀_def, ← hsame]; split_ifs <;> norm_num
  let r₀ : ℝ := cb.σ₀ * cb.ε
  let r₁ : ℝ := -cb.σ₀ * cb.ε
  let ρ₀ : ℝ := cb.τ₀ * cb.δ
  let ρ₁ : ℝ := -cb.τ₀ * cb.δ
  have hr₀_abs : |r₀| = cb.ε := by simp [r₀, abs_mul, cb.abs_σ₀, abs_of_pos cb.hε_pos]
  have hr₁_abs : |r₁| = cb.ε := by simp [r₁, abs_mul, cb.abs_σ₀, abs_of_pos cb.hε_pos]
  have hρ₀_abs : |ρ₀| = cb.δ := by simp [ρ₀, abs_mul, cb.abs_τ₀, abs_of_pos cb.hδ_pos]
  have hρ₁_abs : |ρ₁| = cb.δ := by simp [ρ₁, abs_mul, cb.abs_τ₀, abs_of_pos cb.hδ_pos]
  have hr₁_σ₁ : r₁ = cb.σ₁ * cb.ε := by rw [hσ_eq]
  have hρ₁_τ₁ : ρ₁ = cb.τ₁ * cb.δ := by rw [hτ_eq]
  have hr₀_lt : |r₀| < 2 * cb.ε := by linarith [hr₀_abs, cb.hε_pos]
  have hr₁_lt : |r₁| < 2 * cb.ε := by linarith [hr₁_abs, cb.hε_pos]
  have hρ₀_lt : |ρ₀| < 2 * cb.δ := by linarith [hρ₀_abs, cb.hδ_pos]
  have hρ₁_lt : |ρ₁| < 2 * cb.δ := by linarith [hρ₁_abs, cb.hδ_pos]
  -- Coordinate endpoints for the 4-segment surgery loop.
  let sB0 : ℝ := cb.sBBox cb.j₀ r₀ ρ₀
  let sB1 : ℝ := cb.sBBox cb.j₁ r₁ ρ₀
  have hoscB0 : |sB0 - cb.tB cb.j₀| < cb.dB :=
    (cb.hosc cb.j₀ (r₀, ρ₀) hr₀_lt.le hρ₀_lt.le).2
  have hoscB1 : |sB1 - cb.tB cb.j₁| < cb.dB :=
    (cb.hosc cb.j₁ (r₁, ρ₀) hr₁_lt.le hρ₀_lt.le).2
  have hgapB : 4 * cb.dB < cb.tB cb.j₁ - cb.tB cb.j₀ := by
    have h := cb.hdB_gap cb.j₁ cb.j₀ cb.j₀_ne_j₁.symm 0
    rw [Int.cast_zero, zero_mul, add_zero, abs_of_pos (sub_pos.mpr cb.tB_j₀_lt_j₁)] at h
    exact h
  have hsB_lt : sB0 < sB1 := by
    linarith [(abs_lt.mp hoscB0).2, (abs_lt.mp hoscB1).1, hgapB, cb.hdB_pos]
  have hsB_len : sB1 - sB0 < cb.ℓB := by
    have ht0 : cb.tB cb.j₀ ∈ Set.Ico 0 cb.ℓB := cb.htB_Ico cb.j₀
    have ht1 : cb.tB cb.j₁ ∈ Set.Ico 0 cb.ℓB := cb.htB_Ico cb.j₁
    have hgapB1 : 4 * cb.dB < cb.ℓB - (cb.tB cb.j₁ - cb.tB cb.j₀) := by
      have h := cb.hdB_gap cb.j₁ cb.j₀ cb.j₀_ne_j₁.symm (-1)
      have hneg : cb.tB cb.j₁ - cb.tB cb.j₀ + ((-1 : ℤ) : ℝ) * cb.ℓB < 0 := by
        push_cast; linarith [ht0.1, ht1.2]
      rw [abs_of_neg hneg] at h; push_cast at h; linarith
    linarith [(abs_lt.mp hoscB0).1, (abs_lt.mp hoscB1).2, hgapB1, cb.hdB_pos]
  let sA0 : ℝ := cb.sABox cb.j₀ r₁ ρ₀
  let sA1_raw : ℝ := cb.sABox cb.j₁ r₁ ρ₁
  let sA1 : ℝ := if cb.sA cb.j₀ < cb.sA cb.j₁ then sA1_raw else sA1_raw + cb.ℓA
  have hoscA0 : |sA0 - cb.sA cb.j₀| < cb.dA :=
    (cb.hosc cb.j₀ (r₁, ρ₀) hr₁_lt.le hρ₀_lt.le).1
  have hoscA1 : |sA1_raw - cb.sA cb.j₁| < cb.dA :=
    (cb.hosc cb.j₁ (r₁, ρ₁) hr₁_lt.le hρ₁_lt.le).1
  have hbounds := cb.sA_arc_bounds cb.j₀_ne_j₁ hoscA0 hoscA1
  have hsA_gt : 2 * cb.dA < sA1 - sA0 := hbounds.1
  have hsA_lt_len : sA1 - sA0 < cb.ℓA - 2 * cb.dA := hbounds.2.1
  have hmissA0 : ∀ z : ℝ, |z - cb.sA cb.j₀| < cb.dA → z < sA0 →
      ∀ m : ℤ, z + (m : ℝ) * cb.ℓA ∉ Set.Icc sA0 sA1 := hbounds.2.2.1
  have hmissA1 : ∀ w : ℝ, |w - cb.sA cb.j₁| < cb.dA → sA1_raw < w →
      ∀ m : ℤ, w + (m : ℝ) * cb.ℓA ∉ Set.Icc sA0 sA1 := hbounds.2.2.2
  have hsA_lt : sA0 < sA1 := by linarith [cb.hdA_pos]
  have hsA_len : sA1 - sA0 < cb.ℓA := by linarith [cb.hdA_pos]
  have hcA_sA1 : cb.cA sA1 r₁ = hyperbolicSurfaceProj g hg (cb.Φ cb.j₁ (r₁, ρ₁)) := by
    rw [cb.proj_Phi_eq_cA cb.j₁ r₁ ρ₁]
    dsimp only [sA1, sA1_raw]
    split_ifs
    · rfl
    · simpa using cb.cA_add_int (cb.sABox cb.j₁ r₁ ρ₁) r₁ 1
  have hab_r : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |t * r₀| < 2 * cb.ε := fun t ht0 ht1 ↦ by
    rw [abs_mul, abs_of_nonneg ht0, hr₀_abs]
    linarith [mul_le_of_le_one_left cb.hε_pos.le ht1, cb.hε_pos]
  have hab_r₁ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |(1 - t) * r₁| < 2 * cb.ε := fun t ht0 ht1 ↦ by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), hr₁_abs]
    linarith [mul_le_of_le_one_left cb.hε_pos.le (by linarith : 1 - t ≤ 1), cb.hε_pos]
  have hab_ρ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |(1 - 2 * t) * ρ₀| < 2 * cb.δ := fun t ht0 ht1 ↦ by
    rw [abs_mul, hρ₀_abs]
    have hle1 : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [mul_le_of_le_one_left cb.hδ_pos.le hle1, cb.hδ_pos]
  have hwinB : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      cb.tB cb.j₀ - 2 * cb.dB < sB0 + t * (sB1 - sB0) ∧
        sB0 + t * (sB1 - sB0) < cb.tB cb.j₁ + 2 * cb.dB := fun t ht0 ht1 ↦ by
    have h0 : sB0 ≤ sB0 + t * (sB1 - sB0) := by
      linarith [mul_nonneg ht0 (sub_pos.mpr hsB_lt).le]
    have h1 : sB0 + t * (sB1 - sB0) ≤ sB1 := by
      linarith [mul_le_of_le_one_left (sub_pos.mpr hsB_lt).le ht1]
    exact ⟨by linarith [(abs_lt.mp hoscB0).1, cb.hdB_pos],
      by linarith [(abs_lt.mp hoscB1).2, cb.hdB_pos]⟩
  have hIccA : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → sA1 - t * (sA1 - sA0) ∈ Set.Icc sA0 sA1 :=
    fun t ht0 ht1 ↦ ⟨by linarith [mul_le_of_le_one_left (sub_pos.mpr hsA_lt).le ht1],
      by linarith [mul_nonneg ht0 (sub_pos.mpr hsA_lt).le]⟩
  -- Five smooth path segments forming `P₁ = seg4b.trans seg1` and
  -- `P₂ = seg2.trans (seg3.trans seg4a)`.
  let p0 : HyperbolicSurface g hg := hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ (0, ρ₀))
  let p1 : HyperbolicSurface g hg := hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ (r₀, ρ₀))
  let p2 : HyperbolicSurface g hg := hyperbolicSurfaceProj g hg (cb.Φ cb.j₁ (r₁, ρ₀))
  let p3 : HyperbolicSurface g hg := hyperbolicSurfaceProj g hg (cb.Φ cb.j₁ (r₁, ρ₁))
  let p4 : HyperbolicSurface g hg := hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ (r₁, ρ₀))
  let seg4b : Path p0 p1 :=
    { toFun := fun t ↦ hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ ((t : ℝ) * r₀, ρ₀))
      continuous_toFun := (isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp <|
        (cb.Φ cb.j₀).continuous.comp <|
          (continuous_subtype_val.mul continuous_const).prodMk continuous_const
      source' := by simp [p0]
      target' := by simp [p1] }
  let seg1 : Path p1 p2 :=
    { toFun := fun t ↦ cb.cB (sB0 + (t : ℝ) * (sB1 - sB0)) ρ₀
      continuous_toFun := cb.continuous_cB.comp <|
        (continuous_const.add (continuous_subtype_val.mul continuous_const)).prodMk continuous_const
      source' := by simp [p1, sB0, cb.proj_Phi_eq_cB]
      target' := by simp [p2, sB1, cb.proj_Phi_eq_cB] }
  let seg2 : Path p2 p3 :=
    { toFun := fun t ↦ hyperbolicSurfaceProj g hg (cb.Φ cb.j₁ (r₁, (1 - 2 * (t : ℝ)) * ρ₀))
      continuous_toFun := (isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp <|
        (cb.Φ cb.j₁).continuous.comp <| continuous_const.prodMk <|
          (continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul continuous_const
      source' := by simp [p2]
      target' := by
        change hyperbolicSurfaceProj g hg (cb.Φ cb.j₁ (r₁, (1 - 2 * (1 : ℝ)) * ρ₀)) = p3
        rw [show (1 - 2 * (1 : ℝ)) * ρ₀ = ρ₁ by dsimp only [ρ₀, ρ₁]; ring] }
  let seg3 : Path p3 p4 :=
    { toFun := fun t ↦ cb.cA (sA1 - (t : ℝ) * (sA1 - sA0)) r₁
      continuous_toFun := cb.continuous_cA.comp <|
        (continuous_const.sub (continuous_subtype_val.mul continuous_const)).prodMk continuous_const
      source' := by simp [p3, hcA_sA1]
      target' := by simp [p4, sA0, cb.proj_Phi_eq_cA] }
  let seg4a : Path p4 p0 :=
    { toFun := fun t ↦ hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ ((1 - (t : ℝ)) * r₁, ρ₀))
      continuous_toFun := (isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp <|
        (cb.Φ cb.j₀).continuous.comp <|
          ((continuous_const.sub continuous_subtype_val).mul continuous_const).prodMk
            continuous_const
      source' := by simp [p4]
      target' := by simp [p0] }
  -- Injectivity of each segment.
  have h4b_inj : Function.Injective seg4b := fun u v h ↦ by
    have hA := (cb.proj_Phi_eq_cA cb.j₀ _ _).symm.trans (h.trans (cb.proj_Phi_eq_cA cb.j₀ _ _))
    have hu : |(u : ℝ) * r₀| < 2 * cb.ε := by
      rw [abs_mul, abs_of_nonneg u.2.1, hr₀_abs]
      linarith [mul_le_of_le_one_left cb.hε_pos.le u.2.2, cb.hε_pos]
    have hv : |(v : ℝ) * r₀| < 2 * cb.ε := by
      rw [abs_mul, abs_of_nonneg v.2.1, hr₀_abs]
      linarith [mul_le_of_le_one_left cb.hε_pos.le v.2.2, cb.hε_pos]
    have heq := ((cb.cA_eq_iff hu hv).mp hA).1
    have hr₀_ne : r₀ ≠ 0 := by intro h0; rw [h0, abs_zero] at hr₀_abs; linarith [cb.hε_pos]
    exact Subtype.ext (mul_right_cancel₀ hr₀_ne heq)
  have h4a_inj : Function.Injective seg4a := fun u v h ↦ by
    have hA := (cb.proj_Phi_eq_cA cb.j₀ _ _).symm.trans (h.trans (cb.proj_Phi_eq_cA cb.j₀ _ _))
    have hu : |(1 - (u : ℝ)) * r₁| < 2 * cb.ε := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.2.2), hr₁_abs]
      linarith [mul_le_of_le_one_left cb.hε_pos.le (by linarith [u.2.1] : 1 - (u : ℝ) ≤ 1),
        cb.hε_pos]
    have hv : |(1 - (v : ℝ)) * r₁| < 2 * cb.ε := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr v.2.2), hr₁_abs]
      linarith [mul_le_of_le_one_left cb.hε_pos.le (by linarith [v.2.1] : 1 - (v : ℝ) ≤ 1),
        cb.hε_pos]
    have heq := ((cb.cA_eq_iff hu hv).mp hA).1
    have hr₁_ne : r₁ ≠ 0 := by intro h0; rw [h0, abs_zero] at hr₁_abs; linarith [cb.hε_pos]
    exact Subtype.ext (by linarith [mul_right_cancel₀ hr₁_ne heq])
  have h1_inj : Function.Injective seg1 := fun u v h ↦ by
    obtain ⟨-, m, hm⟩ := (cb.cB_eq_iff hρ₀_lt hρ₀_lt).mp h
    have hmul : ((u : ℝ) - (v : ℝ)) * (sB1 - sB0) = (m : ℝ) * cb.ℓB := by linarith
    have hm0 : m = 0 := by
      by_contra hne
      have hge : cb.ℓB ≤ |(m : ℝ) * cb.ℓB| := by
        rw [abs_mul, abs_of_pos cb.ℓB_pos]
        have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        exact le_mul_of_one_le_left cb.ℓB_pos.le this
      have hlt : |((u : ℝ) - (v : ℝ)) * (sB1 - sB0)| < cb.ℓB := by
        rw [abs_mul, abs_of_pos (sub_pos.mpr hsB_lt)]
        have huv : |(u : ℝ) - (v : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [u.2.1, v.2.2],
          by linarith [u.2.2, v.2.1]⟩
        exact (mul_le_of_le_one_left (sub_pos.mpr hsB_lt).le huv).trans_lt hsB_len
      linarith [hmul ▸ hlt]
    rw [hm0, Int.cast_zero, zero_mul] at hmul
    exact Subtype.ext (by
      have := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hsB_lt.ne')
      linarith)
  have h2_inj : Function.Injective seg2 := fun u v h ↦ by
    have hB := (cb.proj_Phi_eq_cB cb.j₁ _ _).symm.trans (h.trans (cb.proj_Phi_eq_cB cb.j₁ _ _))
    have hu : |(1 - 2 * (u : ℝ)) * ρ₀| < 2 * cb.δ := by
      rw [abs_mul, hρ₀_abs]
      have : |1 - 2 * (u : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [u.2.2], by linarith [u.2.1]⟩
      linarith [mul_le_of_le_one_left cb.hδ_pos.le this, cb.hδ_pos]
    have hv : |(1 - 2 * (v : ℝ)) * ρ₀| < 2 * cb.δ := by
      rw [abs_mul, hρ₀_abs]
      have : |1 - 2 * (v : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [v.2.2], by linarith [v.2.1]⟩
      linarith [mul_le_of_le_one_left cb.hδ_pos.le this, cb.hδ_pos]
    have heq := ((cb.cB_eq_iff hu hv).mp hB).1
    have hρ₀_ne : ρ₀ ≠ 0 := by intro h0; rw [h0, abs_zero] at hρ₀_abs; linarith [cb.hδ_pos]
    exact Subtype.ext (by linarith [mul_right_cancel₀ hρ₀_ne heq])
  have h3_inj : Function.Injective seg3 := fun u v h ↦ by
    obtain ⟨-, m, hm⟩ := (cb.cA_eq_iff hr₁_lt hr₁_lt).mp h
    have hmul : ((v : ℝ) - (u : ℝ)) * (sA1 - sA0) = (m : ℝ) * cb.ℓA := by linarith
    have hm0 : m = 0 := by
      by_contra hne
      have hge : cb.ℓA ≤ |(m : ℝ) * cb.ℓA| := by
        rw [abs_mul, abs_of_pos cb.ℓA_pos]
        have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        exact le_mul_of_one_le_left cb.ℓA_pos.le this
      have hlt : |((v : ℝ) - (u : ℝ)) * (sA1 - sA0)| < cb.ℓA := by
        rw [abs_mul, abs_of_pos (sub_pos.mpr hsA_lt)]
        have huv : |(v : ℝ) - (u : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [v.2.1, u.2.2],
          by linarith [v.2.2, u.2.1]⟩
        exact (mul_le_of_le_one_left (sub_pos.mpr hsA_lt).le huv).trans_lt hsA_len
      linarith [hmul ▸ hlt]
    rw [hm0, Int.cast_zero, zero_mul] at hmul
    exact Subtype.ext (by
      have := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hsA_lt.ne')
      linarith)
  -- Pairwise intersections of the 5 segments.
  have h4b_1 : Set.range seg4b ∩ Set.range seg1 = {p1} := by
    ext x; constructor
    · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
      have hB : cb.cB (cb.sBBox cb.j₀ ((u : ℝ) * r₀) ρ₀) ρ₀ =
          cb.cB (sB0 + (v : ℝ) * (sB1 - sB0)) ρ₀ := (cb.proj_Phi_eq_cB cb.j₀ _ _).symm.trans hv.symm
      obtain ⟨-, n, hn⟩ := (cb.cB_eq_iff hρ₀_lt hρ₀_lt).mp hB
      have hu_abs : |(u : ℝ) * r₀| ≤ 2 * cb.ε := (hab_r u u.2.1 u.2.2).le
      obtain ⟨hs_lo, hs_hi⟩ := hwinB v v.2.1 v.2.2
      have hn' : sB0 + (v : ℝ) * (sB1 - sB0) - cb.sBBox cb.j₀ ((u : ℝ) * r₀) ρ₀ =
          ((-n : ℤ) : ℝ) * cb.ℓB := by push_cast; linarith
      have hn0 : (-n : ℤ) = 0 :=
        (cb.sBBox_in_window_imp_j0_or_j1 hu_abs hρ₀_lt.le hs_lo hs_hi hn').2
      have hseq : cb.sBBox cb.j₀ (cb.σ₀ * ((u : ℝ) * cb.ε)) ρ₀ =
          sB0 + (v : ℝ) * (sB1 - sB0) := by
        rw [show cb.σ₀ * ((u : ℝ) * cb.ε) = (u : ℝ) * r₀ by dsimp only [r₀]; ring]
        rw [hn0, Int.cast_zero, zero_mul] at hn'; linarith
      have hle : cb.sBBox cb.j₀ (cb.σ₀ * ((u : ℝ) * cb.ε)) ρ₀ ≤ sB0 :=
        (cb.strictMono_sB_j₀ ρ₀).monotone (mul_le_of_le_one_left cb.hε_pos.le u.2.2)
      have hv_nonneg : 0 ≤ (v : ℝ) * (sB1 - sB0) := mul_nonneg v.2.1 (sub_pos.mpr hsB_lt).le
      have hv_mul0 : (v : ℝ) * (sB1 - sB0) = 0 := by linarith
      have hv0 : (v : ℝ) = 0 := (mul_eq_zero.mp hv_mul0).resolve_right (sub_ne_zero.mpr hsB_lt.ne')
      have hu1 : (u : ℝ) = 1 := by
        have hlt_eq : cb.sBBox cb.j₀ (cb.σ₀ * ((u : ℝ) * cb.ε)) ρ₀ =
            cb.sBBox cb.j₀ (cb.σ₀ * cb.ε) ρ₀ := by linarith
        have := (cb.strictMono_sB_j₀ ρ₀).injective hlt_eq
        exact mul_right_cancel₀ cb.hε_pos.ne' (by linarith)
      simp [seg4b, hu1, p1]
    · rintro rfl; exact ⟨⟨1, seg4b.target⟩, ⟨0, seg1.source⟩⟩
  have h3_4a : Set.range seg3 ∩ Set.range seg4a = {p4} := by
    ext x; constructor
    · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
      have hA : cb.cA (sA1 - (u : ℝ) * (sA1 - sA0)) r₁ =
          cb.cA (cb.sABox cb.j₀ ((1 - (v : ℝ)) * r₁) ρ₀) ((1 - (v : ℝ)) * r₁) :=
        hv.symm.trans (cb.proj_Phi_eq_cA cb.j₀ _ _)
      have hr_eq := ((cb.cA_eq_iff hr₁_lt (hab_r₁ v v.2.1 v.2.2)).mp hA).1
      have hr₁_ne : r₁ ≠ 0 := by intro h0; rw [h0, abs_zero] at hr₁_abs; linarith [cb.hε_pos]
      have hv0 : (v : ℝ) = 0 := by
        have : (1 - (v : ℝ)) * r₁ = 1 * r₁ := by linarith
        linarith [mul_right_cancel₀ hr₁_ne this]
      have hv' : v = 0 := Subtype.ext hv0
      rw [← hv, hv', seg4a.source]; rfl
    · rintro rfl; exact ⟨⟨1, seg3.target⟩, ⟨0, seg4a.source⟩⟩
  have h2_3 : Set.range seg2 ∩ Set.range seg3 = {p3} := by
    ext x; constructor
    · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
      have hA : cb.cA (cb.sABox cb.j₁ r₁ ((1 - 2 * (u : ℝ)) * ρ₀)) r₁ =
          cb.cA (sA1 - (v : ℝ) * (sA1 - sA0)) r₁ := (cb.proj_Phi_eq_cA cb.j₁ _ _).symm.trans hv.symm
      obtain ⟨-, m, hm⟩ := (cb.cA_eq_iff hr₁_lt hr₁_lt).mp hA
      have hu_ρ : |(1 - 2 * (u : ℝ)) * ρ₀| ≤ 2 * cb.δ := (hab_ρ u u.2.1 u.2.2).le
      have hoscU := (cb.hosc cb.j₁ (r₁, (1 - 2 * (u : ℝ)) * ρ₀) hr₁_lt.le hu_ρ).1
      have hmemIcc : cb.sABox cb.j₁ r₁ ((1 - 2 * (u : ℝ)) * ρ₀) + ((-m : ℤ) : ℝ) * cb.ℓA ∈
          Set.Icc sA0 sA1 := by
        have heq : cb.sABox cb.j₁ r₁ ((1 - 2 * (u : ℝ)) * ρ₀) + ((-m : ℤ) : ℝ) * cb.ℓA =
            sA1 - (v : ℝ) * (sA1 - sA0) := by push_cast; linarith
        rw [heq]; exact hIccA v v.2.1 v.2.2
      have hu1 : (u : ℝ) = 1 := by
        by_contra hne
        have hlt1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hne
        have hgt : sA1_raw < cb.sABox cb.j₁ r₁ ((1 - 2 * (u : ℝ)) * ρ₀) := by
          have heq1 : (1 - 2 * (u : ℝ)) * ρ₀ = cb.τ₁ * ((2 * (u : ℝ) - 1) * cb.δ) := by
            dsimp only [ρ₀]; rw [hτ_eq]; ring
          rw [heq1, show sA1_raw = cb.sABox cb.j₁ r₁ (cb.τ₁ * cb.δ) by rw [← hρ₁_τ₁]]
          exact cb.strictAnti_sA_j₁ r₁ (by nlinarith [cb.hδ_pos])
        exact hmissA1 _ hoscU hgt (-m) hmemIcc
      have hu' : u = 1 := Subtype.ext hu1
      rw [hu', seg2.target]; rfl
    · rintro rfl; exact ⟨⟨1, seg2.target⟩, ⟨0, seg3.source⟩⟩
  have h2_4a : Disjoint (Set.range seg2) (Set.range seg4a) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have hu_ρ := hab_ρ u u.2.1 u.2.2
    have hv_r := hab_r₁ v v.2.1 v.2.2
    have hB := (cb.proj_Phi_eq_cB cb.j₁ _ _).symm.trans
      (hv.symm.trans (cb.proj_Phi_eq_cB cb.j₀ _ _))
    obtain ⟨-, m, hm⟩ := (cb.cB_eq_iff hu_ρ hρ₀_lt).mp hB
    have hosc1 := (cb.hosc cb.j₁ (r₁, (1 - 2 * (u : ℝ)) * ρ₀) hr₁_lt.le hu_ρ.le).2
    have hosc0 := (cb.hosc cb.j₀ ((1 - (v : ℝ)) * r₁, ρ₀) hv_r.le hρ₀_lt.le).2
    have hgap := cb.hdB_gap cb.j₁ cb.j₀ cb.j₀_ne_j₁.symm (-m)
    have h1 : |cb.tB cb.j₁ - cb.tB cb.j₀ + ((-m : ℤ) : ℝ) * cb.ℓB| < 2 * cb.dB := by
      have heq : cb.tB cb.j₁ - cb.tB cb.j₀ + ((-m : ℤ) : ℝ) * cb.ℓB =
          (cb.tB cb.j₁ - cb.sBBox cb.j₁ r₁ ((1 - 2 * (u : ℝ)) * ρ₀)) +
          (cb.sBBox cb.j₀ ((1 - (v : ℝ)) * r₁) ρ₀ - cb.tB cb.j₀) := by push_cast; linarith
      rw [heq]
      calc |_ + _| ≤ |cb.tB cb.j₁ - cb.sBBox cb.j₁ r₁ ((1 - 2 * (u : ℝ)) * ρ₀)| +
            |cb.sBBox cb.j₀ ((1 - (v : ℝ)) * r₁) ρ₀ - cb.tB cb.j₀| := abs_add_le _ _
        _ < cb.dB + cb.dB := add_lt_add (by rwa [abs_sub_comm]) hosc0
        _ = 2 * cb.dB := by ring
    linarith [cb.hdB_pos]
  -- Assemble `P₁ = seg4b.trans seg1`, `P₂ = seg2.trans (seg3.trans seg4a)` and check
  -- `P₁ ∩ P₂ = {p0, p2}`.
  let P₁ : Path p0 p2 := seg4b.trans seg1
  let P₂ : Path p2 p0 := seg2.trans (seg3.trans seg4a)
  have hP₁_inj : Function.Injective P₁ :=
    TauCeti.injective_path_trans_of_inter_singleton h4b_inj h1_inj h4b_1
  have h34a_inj : Function.Injective (seg3.trans seg4a) :=
    TauCeti.injective_path_trans_of_inter_singleton h3_inj h4a_inj h3_4a
  have h2_34a : Set.range seg2 ∩ Set.range (seg3.trans seg4a) = {p3} := by
    rw [Path.trans_range, Set.inter_union_distrib_left, h2_3, h2_4a.inter_eq, Set.union_empty]
  have hP₂_inj : Function.Injective P₂ :=
    TauCeti.injective_path_trans_of_inter_singleton h2_inj h34a_inj h2_34a
  have hP₁_P₂ : Set.range P₁ ∩ Set.range P₂ = {p0, p2} := by
    have h4b_2 : Disjoint (Set.range seg4b) (Set.range seg2) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      have hu_r := hab_r u u.2.1 u.2.2
      have hv_ρ := hab_ρ v v.2.1 v.2.2
      have hB := (cb.proj_Phi_eq_cB cb.j₀ _ _).symm.trans
        (hv.symm.trans (cb.proj_Phi_eq_cB cb.j₁ _ _))
      obtain ⟨-, m, hm⟩ := (cb.cB_eq_iff hρ₀_lt hv_ρ).mp hB
      have hosc0 := (cb.hosc cb.j₀ ((u : ℝ) * r₀, ρ₀) hu_r.le hρ₀_lt.le).2
      have hosc1 := (cb.hosc cb.j₁ (r₁, (1 - 2 * (v : ℝ)) * ρ₀) hr₁_lt.le hv_ρ.le).2
      have hgap := cb.hdB_gap cb.j₀ cb.j₁ cb.j₀_ne_j₁ (-m)
      have h1 : |cb.tB cb.j₀ - cb.tB cb.j₁ + ((-m : ℤ) : ℝ) * cb.ℓB| < 2 * cb.dB := by
        have heq : cb.tB cb.j₀ - cb.tB cb.j₁ + ((-m : ℤ) : ℝ) * cb.ℓB =
            (cb.tB cb.j₀ - cb.sBBox cb.j₀ ((u : ℝ) * r₀) ρ₀) +
            (cb.sBBox cb.j₁ r₁ ((1 - 2 * (v : ℝ)) * ρ₀) - cb.tB cb.j₁) := by push_cast; linarith
        rw [heq]
        calc |_ + _| ≤ |cb.tB cb.j₀ - cb.sBBox cb.j₀ ((u : ℝ) * r₀) ρ₀| +
              |cb.sBBox cb.j₁ r₁ ((1 - 2 * (v : ℝ)) * ρ₀) - cb.tB cb.j₁| := abs_add_le _ _
          _ < cb.dB + cb.dB := add_lt_add (by rwa [abs_sub_comm]) hosc1
          _ = 2 * cb.dB := by ring
      linarith [cb.hdB_pos]
    have h4b_3 : Disjoint (Set.range seg4b) (Set.range seg3) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      have hA := (cb.proj_Phi_eq_cA cb.j₀ _ _).symm.trans hv.symm
      have hr_eq := ((cb.cA_eq_iff (hab_r u u.2.1 u.2.2) hr₁_lt).mp hA).1
      have hmul := congrArg (cb.σ₀ * ·) hr_eq
      dsimp only [r₀, r₁] at hmul
      have hsq : cb.σ₀ * ((u : ℝ) * (cb.σ₀ * cb.ε)) = (u : ℝ) * cb.ε := by
        calc cb.σ₀ * ((u : ℝ) * (cb.σ₀ * cb.ε)) = (cb.σ₀ * cb.σ₀) * ((u : ℝ) * cb.ε) := by ring
          _ = (u : ℝ) * cb.ε := by rw [cb.σ₀_sq, one_mul]
      have hsq' : cb.σ₀ * (-cb.σ₀ * cb.ε) = -cb.ε := by
        calc cb.σ₀ * (-cb.σ₀ * cb.ε) = -(cb.σ₀ * cb.σ₀) * cb.ε := by ring
          _ = -cb.ε := by rw [cb.σ₀_sq]; ring
      rw [hsq, hsq'] at hmul
      have hnonneg : 0 ≤ (u : ℝ) * cb.ε := mul_nonneg u.2.1 cb.hε_pos.le
      linarith [cb.hε_pos]
    have h4b_4a : Set.range seg4b ∩ Set.range seg4a = {p0} := by
      ext x; constructor
      · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
        have hA := (cb.proj_Phi_eq_cA cb.j₀ _ _).symm.trans
          (hv.symm.trans (cb.proj_Phi_eq_cA cb.j₀ _ _))
        have hr_eq := ((cb.cA_eq_iff (hab_r u u.2.1 u.2.2) (hab_r₁ v v.2.1 v.2.2)).mp hA).1
        have hmul := congrArg (cb.σ₀ * ·) hr_eq
        dsimp only [r₀, r₁] at hmul
        have h1 : cb.σ₀ * ((u : ℝ) * (cb.σ₀ * cb.ε)) = (u : ℝ) * cb.ε := by
          calc _ = (cb.σ₀ * cb.σ₀) * ((u : ℝ) * cb.ε) := by ring
            _ = (u : ℝ) * cb.ε := by rw [cb.σ₀_sq, one_mul]
        have h2 : cb.σ₀ * ((1 - (v : ℝ)) * (-cb.σ₀ * cb.ε)) = -((1 - (v : ℝ)) * cb.ε) := by
          calc _ = -(cb.σ₀ * cb.σ₀) * ((1 - (v : ℝ)) * cb.ε) := by ring
            _ = -((1 - (v : ℝ)) * cb.ε) := by rw [cb.σ₀_sq]; ring
        rw [h1, h2] at hmul
        have h1v : 0 ≤ (1 - (v : ℝ)) * cb.ε := mul_nonneg (sub_nonneg.mpr v.2.2) cb.hε_pos.le
        have huε : (u : ℝ) * cb.ε = 0 := by linarith [mul_nonneg u.2.1 cb.hε_pos.le]
        have hu0 : (u : ℝ) = 0 := (mul_eq_zero.mp huε).resolve_right cb.hε_pos.ne'
        simp [seg4b, hu0, p0]
      · rintro rfl; exact ⟨⟨0, seg4b.source⟩, ⟨1, seg4a.target⟩⟩
    have h1_2 : Set.range seg1 ∩ Set.range seg2 = {p2} := by
      ext x; constructor
      · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
        have hB := hv.symm.trans (cb.proj_Phi_eq_cB cb.j₁ _ _)
        have hρ_eq := ((cb.cB_eq_iff hρ₀_lt (hab_ρ v v.2.1 v.2.2)).mp hB).1
        have hρ₀_ne : ρ₀ ≠ 0 := by intro h0; rw [h0, abs_zero] at hρ₀_abs; linarith [cb.hδ_pos]
        have hv0 : (v : ℝ) = 0 := by
          have : (1 - 2 * (v : ℝ)) * ρ₀ = 1 * ρ₀ := by linarith
          linarith [mul_right_cancel₀ hρ₀_ne this]
        have hv' : v = 0 := Subtype.ext hv0
        rw [← hv, hv', seg2.source]; rfl
      · rintro rfl; exact ⟨⟨1, seg1.target⟩, ⟨0, seg2.source⟩⟩
    have h1_3 : Disjoint (Set.range seg1) (Set.range seg3) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      obtain ⟨i, ⟨m, hm⟩, ⟨n, hn⟩, -⟩ := cb.cA_eq_cB_box hr₁_lt hρ₀_lt hv
      obtain ⟨hs_lo, hs_hi⟩ := hwinB u u.2.1 u.2.2
      obtain ⟨hi, hn0⟩ := cb.sBBox_in_window_imp_j0_or_j1 hr₁_lt.le hρ₀_lt.le hs_lo hs_hi hn
      rw [hn0, Int.cast_zero, zero_mul] at hn
      rcases hi with rfl | rfl
      · have hlt : cb.sBBox cb.j₀ r₁ ρ₀ < sB0 := by
          rw [show r₁ = cb.σ₀ * (-cb.ε) by dsimp only [r₁]; ring]
          exact cb.strictMono_sB_j₀ ρ₀ (by linarith [cb.hε_pos])
        have hnonneg : 0 ≤ (u : ℝ) * (sB1 - sB0) := mul_nonneg u.2.1 (sub_pos.mpr hsB_lt).le
        linarith
      · have hgt : sA1_raw < cb.sABox cb.j₁ r₁ ρ₀ := by
          rw [show sA1_raw = cb.sABox cb.j₁ r₁ (cb.τ₁ * cb.δ) by rw [← hρ₁_τ₁],
            show ρ₀ = cb.τ₁ * (-cb.δ) by dsimp only [ρ₀]; rw [hτ_eq]; ring]
          exact cb.strictAnti_sA_j₁ r₁ (by linarith [cb.hδ_pos])
        have hosc10 := (cb.hosc cb.j₁ (r₁, ρ₀) hr₁_lt.le hρ₀_lt.le).1
        have hmemIcc : cb.sABox cb.j₁ r₁ ρ₀ + (m : ℝ) * cb.ℓA ∈ Set.Icc sA0 sA1 := by
          have : cb.sABox cb.j₁ r₁ ρ₀ + (m : ℝ) * cb.ℓA = sA1 - (v : ℝ) * (sA1 - sA0) := by
            linarith
          rw [this]; exact hIccA v v.2.1 v.2.2
        exact hmissA1 _ hosc10 hgt m hmemIcc
    have h1_4a : Disjoint (Set.range seg1) (Set.range seg4a) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      have hB := hv.symm.trans (cb.proj_Phi_eq_cB cb.j₀ _ _)
      obtain ⟨-, n, hn⟩ := (cb.cB_eq_iff hρ₀_lt hρ₀_lt).mp hB
      have hv_r : |(1 - (v : ℝ)) * r₁| ≤ 2 * cb.ε := (hab_r₁ v v.2.1 v.2.2).le
      obtain ⟨hs_lo, hs_hi⟩ := hwinB u u.2.1 u.2.2
      have hn0 : n = 0 :=
        (cb.sBBox_in_window_imp_j0_or_j1 hv_r hρ₀_lt.le hs_lo hs_hi hn).2
      rw [hn0, Int.cast_zero, zero_mul] at hn
      have hlt : cb.sBBox cb.j₀ ((1 - (v : ℝ)) * r₁) ρ₀ < sB0 := by
        rw [show (1 - (v : ℝ)) * r₁ = cb.σ₀ * (-((1 - (v : ℝ)) * cb.ε)) by dsimp only [r₁]; ring]
        exact cb.strictMono_sB_j₀ ρ₀ (by linarith [mul_nonneg (sub_nonneg.mpr v.2.2) cb.hε_pos.le,
          cb.hε_pos])
      have hnonneg : 0 ≤ (u : ℝ) * (sB1 - sB0) := mul_nonneg u.2.1 (sub_pos.mpr hsB_lt).le
      linarith
    ext x
    simp only [P₁, P₂, Path.trans_range, Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h4b | h1, h2 | h3 | h4a⟩
      · exact False.elim (Set.disjoint_left.mp h4b_2 h4b h2)
      · exact False.elim (Set.disjoint_left.mp h4b_3 h4b h3)
      · left; exact Set.mem_singleton_iff.mp (h4b_4a ▸ ⟨h4b, h4a⟩)
      · right; exact Set.mem_singleton_iff.mp (h1_2 ▸ ⟨h1, h2⟩)
      · exact False.elim (Set.disjoint_left.mp h1_3 h1 h3)
      · exact False.elim (Set.disjoint_left.mp h1_4a h1 h4a)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨0, seg4b.source⟩, Or.inr (Or.inr ⟨1, seg4a.target⟩)⟩
      · exact ⟨Or.inr ⟨1, seg1.target⟩, Or.inl ⟨0, seg2.source⟩⟩
  let f : C(Circle, HyperbolicSurface g hg) := loopToCircle (P₁.trans P₂)
  have hf_inj : Function.Injective f := injective_loopToCircle_of_paths hP₁_inj hP₂_inj hP₁_P₂
  have hf_rg : Set.range f =
      Set.range seg4b ∪ Set.range seg1 ∪ Set.range seg2 ∪ Set.range seg3 ∪ Set.range seg4a := by
    simp only [f, range_loopToCircle, P₁, P₂, Path.trans_range, Set.union_assoc]
  -- `Set.range f ⊆ Kᶜ`, `Set.range f ∩ A = {p0}`, and `(Set.range f ∩ B).encard ≤ k - 1`.
  have hf_disjK : Disjoint (Set.range f) (⋃ E ∈ F, geodesicSet hg E) := by
    rw [Set.disjoint_left]
    intro x hx hxK
    rw [hf_rg] at hx
    rcases hx with (((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩) | ⟨u, rfl⟩) | ⟨u, rfl⟩
    · change hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ ((u : ℝ) * r₀, ρ₀)) ∈ _ at hxK
      exact cb.hUB_sub (cb.proj_Phi_eq_cB cb.j₀ _ _ ▸ cb.cB_mem_collarB _ hρ₀_lt) hxK
    · change cb.cB (sB0 + (u : ℝ) * (sB1 - sB0)) ρ₀ ∈ _ at hxK
      exact cb.hUB_sub (cb.cB_mem_collarB _ hρ₀_lt) hxK
    · change hyperbolicSurfaceProj g hg (cb.Φ cb.j₁ (r₁, (1 - 2 * (u : ℝ)) * ρ₀)) ∈ _ at hxK
      exact cb.hUA_sub (cb.proj_Phi_eq_cA cb.j₁ _ _ ▸ cb.cA_mem_collarA _ hr₁_lt) hxK
    · change cb.cA (sA1 - (u : ℝ) * (sA1 - sA0)) r₁ ∈ _ at hxK
      exact cb.hUA_sub (cb.cA_mem_collarA _ hr₁_lt) hxK
    · change hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ ((1 - (u : ℝ)) * r₁, ρ₀)) ∈ _ at hxK
      exact cb.hUB_sub (cb.proj_Phi_eq_cB cb.j₀ _ _ ▸ cb.cB_mem_collarB _ hρ₀_lt) hxK
  have hf1 : f 1 = p0 := by
    rw [show (1 : Circle) = Circle.exp (2 * Real.pi * 0) by simp,
      loopToCircle_apply_exp_of_mem_Icc _ ⟨le_rfl, zero_le_one⟩]
    exact (P₁.trans P₂).source
  have hf_interA : Set.range f ∩ geodesicSet hg α = {f 1} := by
    rw [hf1]
    ext x; constructor
    · rintro ⟨hxf, hxA⟩
      rw [hf_rg] at hxf
      rcases hxf with (((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩) | ⟨u, rfl⟩) | ⟨u, rfl⟩
      · change hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ ((u : ℝ) * r₀, ρ₀)) ∈ geodesicSet hg α
          at hxA
        rw [cb.proj_Phi_eq_cA cb.j₀, cb.cA_mem_A_iff _ (hab_r u u.2.1 u.2.2)] at hxA
        have hr₀_ne : r₀ ≠ 0 := by intro h0; rw [h0, abs_zero] at hr₀_abs; linarith [cb.hε_pos]
        have hu0 : (u : ℝ) = 0 := (mul_eq_zero.mp hxA).resolve_right hr₀_ne
        change hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ ((u : ℝ) * r₀, ρ₀)) ∈ {p0}
        rw [hu0, zero_mul]; rfl
      · exfalso
        change cb.cB (sB0 + (u : ℝ) * (sB1 - sB0)) ρ₀ ∈ geodesicSet hg α at hxA
        rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def] at hxA
        obtain ⟨_, ⟨sA', rfl⟩, hsA'⟩ := hxA
        have heq : cb.cA sA' 0 = cb.cB (sB0 + (u : ℝ) * (sB1 - sB0)) ρ₀ := by
          rw [cb.cA_eq_proj_geodesicCoordInv, geodesicCoordInv_zero]; exact hsA'
        obtain ⟨i, -, ⟨n, hn⟩, -⟩ := cb.cA_eq_cB_box (by simp [cb.hε_pos]) hρ₀_lt heq
        obtain ⟨hs_lo, hs_hi⟩ := hwinB u u.2.1 u.2.2
        obtain ⟨hi, hn0⟩ := cb.sBBox_in_window_imp_j0_or_j1
          (by simp [cb.hε_pos.le]) hρ₀_lt.le hs_lo hs_hi hn
        rw [hn0, Int.cast_zero, zero_mul] at hn
        rcases hi with rfl | rfl
        · have hlt : cb.sBBox cb.j₀ 0 ρ₀ < sB0 := by
            simpa [r₀] using cb.strictMono_sB_j₀ ρ₀ cb.hε_pos
          have hnonneg : 0 ≤ (u : ℝ) * (sB1 - sB0) := mul_nonneg u.2.1 (sub_pos.mpr hsB_lt).le
          linarith
        · have hgt : sB1 < cb.sBBox cb.j₁ 0 ρ₀ := by
            simpa [sB1, hr₁_σ₁] using cb.strictAnti_sB_j₁ ρ₀ cb.hε_pos
          have hle1 : sB0 + (u : ℝ) * (sB1 - sB0) ≤ sB1 := by
            linarith [mul_le_of_le_one_left (sub_pos.mpr hsB_lt).le u.2.2]
          linarith
      · exfalso
        change hyperbolicSurfaceProj g hg (cb.Φ cb.j₁ (r₁, (1 - 2 * (u : ℝ)) * ρ₀)) ∈
          geodesicSet hg α at hxA
        rw [cb.proj_Phi_eq_cA cb.j₁, cb.cA_mem_A_iff _ hr₁_lt] at hxA
        rw [hxA, abs_zero] at hr₁_abs; linarith [cb.hε_pos]
      · exfalso
        change cb.cA (sA1 - (u : ℝ) * (sA1 - sA0)) r₁ ∈ geodesicSet hg α at hxA
        rw [cb.cA_mem_A_iff _ hr₁_lt] at hxA
        rw [hxA, abs_zero] at hr₁_abs; linarith [cb.hε_pos]
      · change hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ ((1 - (u : ℝ)) * r₁, ρ₀)) ∈
          geodesicSet hg α at hxA
        rw [cb.proj_Phi_eq_cA cb.j₀, cb.cA_mem_A_iff _ (hab_r₁ u u.2.1 u.2.2)] at hxA
        have hr₁_ne : r₁ ≠ 0 := by intro h0; rw [h0, abs_zero] at hr₁_abs; linarith [cb.hε_pos]
        have hu1 : (u : ℝ) = 1 := by linarith [(mul_eq_zero.mp hxA).resolve_right hr₁_ne]
        change hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ ((1 - (u : ℝ)) * r₁, ρ₀)) ∈ {p0}
        rw [hu1, sub_self, zero_mul]; rfl
    · rintro rfl
      refine ⟨⟨1, hf1⟩, ?_⟩
      rw [show p0 = cb.cA (cb.sABox cb.j₀ 0 ρ₀) 0 from cb.proj_Phi_eq_cA cb.j₀ 0 ρ₀]
      exact cb.cA_zero_mem _
  -- Apply `exists_essential_and_inter_eq_one_of_collar_crossing` with the `2ε`-collar of `A`.
  set rA := geodesicRep hg α
  let φA : Circle × Set.Ioo (-(2 * cb.ε)) (2 * cb.ε) → HyperbolicSurface g hg := fun q ↦
    annularCoverProj hg rA.γ rA.mem rA.ne_one
      ((annularCoverHomeo hg rA.γ rA.mem rA.ne_one).symm (q.1, q.2.1))
  have hφA_oe : Topology.IsOpenEmbedding φA := by
    let eA := annularCoverHomeo hg rA.γ rA.mem rA.ne_one
    let incl : Circle × Set.Ioo (-(2 * cb.ε)) (2 * cb.ε) → Circle × ℝ := fun q ↦ (q.1, q.2.1)
    let toSub : Circle × Set.Ioo (-(2 * cb.ε)) (2 * cb.ε) →
        ↥(eA ⁻¹' (Set.univ ×ˢ Set.Ioo (-(2 * cb.ε)) (2 * cb.ε))) :=
      fun q ↦ ⟨eA.symm (q.1, q.2.1), by simp [eA, q.2.2]⟩
    have htoSub_oe : Topology.IsOpenEmbedding toSub := by
      refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
      · exact (eA.symm.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      · intro q₁ q₂ h
        have h1 := congrArg (fun x ↦ eA x.1) h
        simp only [toSub, Homeomorph.apply_symm_apply] at h1
        exact Prod.ext (congrArg (Prod.fst : Circle × ℝ → Circle) h1)
          (Subtype.ext (congrArg (Prod.snd : Circle × ℝ → ℝ) h1))
      · intro W hW
        have hW' : IsOpen (incl '' W) :=
          (Topology.IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal).isOpenMap W hW
        rw [isOpen_induced_iff]
        refine ⟨eA.symm '' (incl '' W), eA.symm.isOpenMap _ hW', ?_⟩
        ext ⟨z, hz⟩
        constructor
        · rintro ⟨_, ⟨q, hqW, rfl⟩, hq⟩
          exact ⟨q, hqW, Subtype.ext hq⟩
        · rintro ⟨q, hqW, hq⟩
          exact ⟨incl q, ⟨q, hqW, rfl⟩, congrArg Subtype.val hq⟩
    exact cb.hembA.comp htoSub_oe
  have hmem_φA : ∀ (s r : ℝ) (hr : |r| < 2 * cb.ε),
      cb.cA s r = φA (Circle.exp (2 * Real.pi * (s / cb.ℓA)), ⟨r, abs_lt.mp hr⟩) := fun s r hr ↦ by
    dsimp only [φA]
    rw [cb.cA_eq_proj_geodesicCoordInv]
    have h1 := annularCoverHomeo_apply_geodesicCoord hg rA.mem rA.ne_one
      (geodesicCoordInv cb.hA (s, r))
    rw [geodesicCoordS_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at h1
    have h2 : (annularCoverHomeo hg rA.γ rA.mem rA.ne_one).symm
        (Circle.exp (2 * Real.pi * (s / cb.ℓA)), r) =
        annularCoverQuot hg rA.γ rA.mem rA.ne_one (geodesicCoordInv cb.hA (s, r)) := by
      rw [← h1, Homeomorph.symm_apply_apply]
    rw [h2]; rfl
  obtain ⟨hf_ess, hγ_ne_α, hcard_γα⟩ :=
    exists_essential_and_inter_eq_one_of_collar_crossing hg α (by linarith [cb.hε_pos])
      (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 / 16 : ℝ) < 1 / 2)
      hφA_oe hf_inj (u₀ := 1) (cb.sgn cb.j₀) hf_interA
      (fun t ht ↦ by
        simp only [one_mul]
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, by linarith [ht.2]⟩
        rw [loopToCircle_apply_exp_of_mem_Icc _ ht_Icc, Path.trans_apply,
          dite_eq_left (by change t ≤ 1 / 2; linarith [ht.2]), Path.trans_apply,
          dite_eq_left (by change 2 * t ≤ 1 / 2; linarith [ht.2])]
        change hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ (2 * (2 * t) * r₀, ρ₀)) ∈ _
        rw [cb.proj_Phi_eq_cA cb.j₀]
        have hr_abs : |2 * (2 * t) * r₀| < 2 * cb.ε :=
          hab_r (2 * (2 * t)) (by linarith [ht.1]) (by linarith [ht.2])
        rw [hmem_φA _ _ hr_abs]
        refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
        change if cb.sgn cb.j₀ then 0 < 2 * (2 * t) * r₀ else 2 * (2 * t) * r₀ < 0
        have ht4 : 0 < 2 * (2 * t) := by linarith [ht.1]
        dsimp only [r₀]; rw [cb.σ₀_def]
        split_ifs
        · exact mul_pos ht4 (by linarith [cb.hε_pos])
        · exact mul_neg_of_pos_of_neg ht4 (by linarith [cb.hε_pos]))
      (fun t ht ↦ by
        simp only [one_mul]
        have hexp : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * (t + 1)) :=
          circleExp2Pi_eq_iff.mpr ⟨-1, by push_cast; ring⟩
        have ht1_Icc : t + 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [hexp, loopToCircle_apply_exp_of_mem_Icc _ ht1_Icc, Path.trans_apply,
          dite_eq_right (by change ¬ (t + 1 ≤ 1 / 2); linarith [ht.1]), Path.trans_apply,
          dite_eq_right (by change ¬ (2 * (t + 1) - 1 ≤ 1 / 2); linarith [ht.1]), Path.trans_apply,
          dite_eq_right (by change ¬ (2 * (2 * (t + 1) - 1) - 1 ≤ 1 / 2); linarith [ht.1])]
        change hyperbolicSurfaceProj g hg
          (cb.Φ cb.j₀ ((1 - (2 * (2 * (2 * (t + 1) - 1) - 1) - 1)) * r₁, ρ₀)) ∈ _
        rw [cb.proj_Phi_eq_cA cb.j₀]
        have hcoef : 1 - (2 * (2 * (2 * (t + 1) - 1) - 1) - 1) = -8 * t := by ring
        rw [hcoef]
        have hr_abs : |-8 * t * r₁| < 2 * cb.ε := by
          rw [show -8 * t * r₁ = (1 - (1 + 8 * t)) * r₁ by ring]
          exact hab_r₁ (1 + 8 * t) (by linarith [ht.1]) (by linarith [ht.2])
        rw [hmem_φA _ _ hr_abs]
        refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
        change if cb.sgn cb.j₀ then -8 * t * r₁ < 0 else 0 < -8 * t * r₁
        have ht8 : 0 < -8 * t := by linarith [ht.2]
        dsimp only [r₁]; rw [cb.σ₀_def]
        split_ifs
        · exact mul_neg_of_pos_of_neg ht8 (by linarith [cb.hε_pos])
        · exact mul_pos ht8 (by linarith [cb.hε_pos]))
  set γ : EssentialCurveClass (HyperbolicSurface g hg) :=
    EssentialCurveClass.mk (Set.range f) hf_ess
  have hγ_disjF : ∀ E ∈ F, Disjoint (geodesicSet hg γ) (geodesicSet hg E) := by
    intro E hEF
    have hγ_ne_E : γ ≠ E := fun hEq ↦ by
      have h1 := hα_disj E hEF
      rw [hEq, h1.symm.inter_eq, Set.ncard_empty] at hcard_γα; omega
    have henc0 : (geodesicSet hg γ ∩ geodesicSet hg E).encard = 0 := by
      refine le_antisymm ?_ bot_le
      calc (geodesicSet hg γ ∩ geodesicSet hg E).encard
          = geomIntersectionNum γ E := (geomIntersectionNum_eq_encard_geodesicSet hg hγ_ne_E).symm
        _ ≤ (Set.range f ∩ geodesicSet hg E).encard :=
            geomIntersectionNum_le_encard rfl (mk_geodesicSet hg E)
        _ = 0 := by
            rw [(hf_disjK.mono_right (Set.subset_biUnion_of_mem hEF)).inter_eq, Set.encard_empty]
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.encard_eq_zero.mp henc0)
  have hγ_conn : IsConnected (geodesicSet hg γ ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ :=
    isNonSeparatingRel_of_inter_eq_one hg F hK_conn hγ_disjF hα_disj hcard_γα
  have hγ_ne_β : γ ≠ β := fun hEq ↦ by
    have hk := cb.hk_ge
    rw [cb.hk_eq, Set.inter_comm, ← hEq, hcard_γα] at hk; omega
  -- Bound `(Set.range f ∩ B).encard ≤ (k - 1 : ℕ)`.
  have hf_interB_sub : Set.range f ∩ geodesicSet hg β ⊆
      {hyperbolicSurfaceProj g hg (cb.Φ cb.j₁ (r₁, 0))} ∪
      (((fun s : ℝ ↦ cb.cA s r₁) '' Set.Icc sA0 sA1) ∩ geodesicSet hg β) := by
    rintro x ⟨hxf, hxB⟩
    rw [hf_rg] at hxf
    rcases hxf with (((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩) | ⟨u, rfl⟩) | ⟨u, rfl⟩
    · exfalso
      change hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ ((u : ℝ) * r₀, ρ₀)) ∈ geodesicSet hg β
        at hxB
      rw [cb.proj_Phi_eq_cB cb.j₀, cb.cB_mem_B_iff _ hρ₀_lt] at hxB
      rw [hxB, abs_zero] at hρ₀_abs; linarith [cb.hδ_pos]
    · exfalso
      change cb.cB (sB0 + (u : ℝ) * (sB1 - sB0)) ρ₀ ∈ geodesicSet hg β at hxB
      rw [cb.cB_mem_B_iff _ hρ₀_lt] at hxB
      rw [hxB, abs_zero] at hρ₀_abs; linarith [cb.hδ_pos]
    · left
      change hyperbolicSurfaceProj g hg (cb.Φ cb.j₁ (r₁, (1 - 2 * (u : ℝ)) * ρ₀)) ∈
        geodesicSet hg β at hxB
      rw [cb.proj_Phi_eq_cB cb.j₁, cb.cB_mem_B_iff _ (hab_ρ u u.2.1 u.2.2)] at hxB
      change hyperbolicSurfaceProj g hg (cb.Φ cb.j₁ (r₁, (1 - 2 * (u : ℝ)) * ρ₀)) ∈
        {hyperbolicSurfaceProj g hg (cb.Φ cb.j₁ (r₁, 0))}
      rw [hxB]; rfl
    · right
      refine ⟨⟨sA1 - (u : ℝ) * (sA1 - sA0), hIccA u u.2.1 u.2.2, rfl⟩, hxB⟩
    · exfalso
      change hyperbolicSurfaceProj g hg (cb.Φ cb.j₀ ((1 - (u : ℝ)) * r₁, ρ₀)) ∈
        geodesicSet hg β at hxB
      rw [cb.proj_Phi_eq_cB cb.j₀, cb.cB_mem_B_iff _ hρ₀_lt] at hxB
      rw [hxB, abs_zero] at hρ₀_abs; linarith [cb.hδ_pos]
  have hseg3_B : (((fun s : ℝ ↦ cb.cA s r₁) '' Set.Icc sA0 sA1) ∩ geodesicSet hg β).encard ≤
      ((cb.k - 2 : ℕ) : ℕ∞) := by
    refine cb.cA_inter_B_encard_le hr₁_lt ?_ ?_
    · exact hmissA0 _ (cb.hosc cb.j₀ (r₁, 0) hr₁_lt.le (by simp [cb.hδ_pos.le])).1
        (by simpa [sA0, ρ₀] using cb.strictMono_sA_j₀ r₁ cb.hδ_pos)
    · exact hmissA1 _ (cb.hosc cb.j₁ (r₁, 0) hr₁_lt.le (by simp [cb.hδ_pos.le])).1
        (by simpa [sA1_raw, hρ₁_τ₁] using cb.strictAnti_sA_j₁ r₁ cb.hδ_pos)
  have henc_γβ : (geodesicSet hg γ ∩ geodesicSet hg β).encard ≤ ((cb.k - 1 : ℕ) : ℕ∞) := by
    calc (geodesicSet hg γ ∩ geodesicSet hg β).encard
        = geomIntersectionNum γ β := (geomIntersectionNum_eq_encard_geodesicSet hg hγ_ne_β).symm
      _ ≤ (Set.range f ∩ geodesicSet hg β).encard :=
          geomIntersectionNum_le_encard rfl (mk_geodesicSet hg β)
      _ ≤ ({hyperbolicSurfaceProj g hg (cb.Φ cb.j₁ (r₁, 0))} ∪
            (((fun s : ℝ ↦ cb.cA s r₁) '' Set.Icc sA0 sA1) ∩ geodesicSet hg β)).encard :=
          Set.encard_le_encard hf_interB_sub
      _ ≤ ({hyperbolicSurfaceProj g hg (cb.Φ cb.j₁ (r₁, 0))} : Set _).encard +
            (((fun s : ℝ ↦ cb.cA s r₁) '' Set.Icc sA0 sA1) ∩ geodesicSet hg β).encard :=
          Set.encard_union_le _ _
      _ ≤ (1 : ℕ∞) + ((cb.k - 2 : ℕ) : ℕ∞) := by
          rw [Set.encard_singleton]; exact add_le_add le_rfl hseg3_B
      _ = ((cb.k - 1 : ℕ) : ℕ∞) := by
          have hk := cb.hk_ge; norm_cast; omega
  have hncard_γβ : (geodesicSet hg γ ∩ geodesicSet hg β).ncard <
      (geodesicSet hg α ∩ geodesicSet hg β).ncard := by
    rw [← cb.hk_eq]
    have hfin := finite_inter_geodesicSet hg hγ_ne_β
    have hle : (geodesicSet hg γ ∩ geodesicSet hg β).ncard ≤ cb.k - 1 := by
      have := hfin.cast_ncard_eq ▸ henc_γβ
      exact_mod_cast this
    have hk := cb.hk_ge; omega
  exact ⟨γ, hγ_disjF, hγ_conn, hcard_γα.le, hncard_γβ⟩

end SurgeryCases

end TopologicalSpace
