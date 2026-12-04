module

public import PaperLib.Combinatorics.AbstractCubeComplex.CubeHyperplanes

/-!
# Flag-No-Square Thickenings of CAT(0) Locally 5-Large Cube Complexes

This module establishes the flag-no-square property (`IsFlagNoSquare`) for Osajda thickenings
`X.osajdaThickening` and `α`-thickenings `X.thickening α` under `X.toSquareComplex.IsCATZero` (or
`IsSimplyConnected`) and `X.IsLocallyFiveLarge`, together with bounded hypercube complexes and
sharpness / `[Nontrivial]` witnesses.

## Main declarations

- **Osajda thickening chordal `4`-cycles & flag-no-square**:
  `AbstractCubeComplex.osajdaThickening_hasChordalFourCycles_of_isSimplyConnected`,
  `AbstractCubeComplex.osajdaThickening_hasChordalFourCycles_of_isCATZero`,
  `AbstractCubeComplex.osajdaThickening_isFlagNoSquare_of_isSimplyConnected`,
  `AbstractCubeComplex.osajdaThickening_isFlagNoSquare_of_isCATZero`.
- **`α`-thickening inheritance**:
  `AbstractCubeComplex.isFlag_thickening_of_osajda`,
  `AbstractCubeComplex.hasChordalFourCycles_thickening_of_osajda`,
  `AbstractCubeComplex.isFlagNoSquare_thickening_of_osajda`.
- **Witnesses**:
  `AbstractCubeComplex.boundedHypercubeComplex`,
  `AbstractCubeComplex.mem_boundedHypercubeComplex_iff`,
  `AbstractCubeComplex.isCATZero_boundedHypercubeComplex`,
  `AbstractCubeComplex.hypercubeCubeComplex`,
  `AbstractCubeComplex.osajdaThickening_isFlagNoSquare_hypercubeCubeComplex`,
  `AbstractCubeComplex.skeletonTwoCubeFour`,
  `AbstractCubeComplex.skeletonTwoCubeFour_isCATZero_not_isFlagNoSquare`.
-/

public section

noncomputable section

open Finset Set AbstractSimplicialComplex
open PaperLib (SquareComplex)

namespace AbstractCubeComplex

/-! ### 1. Chordal 4-Cycles and Flag-No-Square for `osajdaThickening` -/

section OsajdaFlagNoSquare
variable {V : Type*} {X : AbstractCubeComplex V}

/-- Under `IsSimplyConnected` on `X.toSquareComplex` and `X.IsLocallyFiveLarge`, the
`1`-skeleton of `X.osajdaThickening` has chordal `4`-cycles. -/
theorem osajdaThickening_hasChordalFourCycles_of_isSimplyConnected
    (hSC : X.toSquareComplex.IsSimplyConnected) (h5 : X.IsLocallyFiveLarge) :
    X.osajdaThickening.oneSkeleton.HasChordalFourCycles := by
  classical
  have hEmb := isEmbeddedSquares_toSquareComplex X
  have hNoSh := noSharedConsecutiveEdges_toSquareComplex X
  have hCube := h5.threeSquareCyclesSpanCube_toSquareComplex
  have hMed : PaperLib.SimpleGraph.IsMedianGraph X.oneSkeleton := by
    simpa only [X.toSquareComplex_oneSkeleton] using
      SquareComplex.isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube
  have hFlag := PaperLib.AbstractCubeComplex.osajdaThickening_isFlag_of_isSimplyConnected hSC
    fun v ↦ (isLocallyFiveLarge_iff.mp h5 v).isFlag
  have go : ∀ n : ℕ, ∀ v₀ v₁ v₂ v₃ : V,
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      X.cubicalAdj v₀ v₁ → X.cubicalAdj v₁ v₂ → X.cubicalAdj v₂ v₃ → X.cubicalAdj v₃ v₀ →
      ¬ X.cubicalAdj v₀ v₂ → ¬ X.cubicalAdj v₁ v₃ →
      X.oneSkeleton.dist v₀ v₁ + X.oneSkeleton.dist v₁ v₂ +
        X.oneSkeleton.dist v₂ v₃ + X.oneSkeleton.dist v₃ v₀ ≤ n → False := by
    intro n
    induction n with
    | zero =>
      intro v₀ v₁ v₂ v₃ h01 _ _ _ _ _ _ _ _ _ _ _ hle
      have hdpos : 0 < X.oneSkeleton.dist v₀ v₁ := by
        by_contra h0
        have hd0 : X.oneSkeleton.dist v₀ v₁ = 0 := by omega
        have hreach : X.oneSkeleton.Reachable v₀ v₁ := by
          rw [← X.toSquareComplex_oneSkeleton]; exact hSC.1 v₀ v₁
        exact h01 (hreach.dist_eq_zero_iff.mp hd0)
      omega
    | succ n ih =>
      intro v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 c01 c12 c23 c30 nc02 nc13 hle
      have hex_H : ∃ H₁ H₂ : X.toSquareComplex.Hyperplane, H₁ ≠ H₂ ∧
          H₁ ∈ X.toSquareComplex.hyperplaneDiff v₀ v₀ v₂ ∧
          H₂ ∈ X.toSquareComplex.hyperplaneDiff v₀ v₀ v₂ ∧
          ¬ HyperplaneCrosses X H₁ H₂ := by
        by_contra hall
        push Not at hall
        exact nc02 ((cubicalAdj_iff_forall_hyperplaneCrosses hSC h5).mpr
          fun H₁ h1 H₂ h2 hne ↦ hall H₁ H₂ hne h1 h2)
      obtain ⟨H₁, H₂, hH12, hH1_02, hH2_02, hncH⟩ := hex_H
      let Φ := X.toSquareComplex.hyperplaneEmbed v₀
      have h0_all : ∀ K, Φ v₀ K = false := SquareComplex.hyperplaneEmbed_self hSC v₀
      have h2_H1 : Φ v₂ H₁ = true := by
        have : Φ v₀ H₁ ≠ Φ v₂ H₁ := hH1_02
        rw [h0_all H₁] at this; exact Bool.eq_true_of_not_eq_false this.symm
      have h2_H2 : Φ v₂ H₂ = true := by
        have : Φ v₀ H₂ ≠ Φ v₂ H₂ := hH2_02
        rw [h0_all H₂] at this; exact Bool.eq_true_of_not_eq_false this.symm
      have h1_diff : Φ v₁ H₁ ≠ Φ v₁ H₂ := by
        by_contra heq
        cases h1 : Φ v₁ H₁
        · exact hncH (hyperplaneCrosses_of_cubicalAdj hSC hCube v₀ c12 hH12
            (by change Φ v₁ H₁ ≠ Φ v₂ H₁; rw [h1, h2_H1]; decide)
            (by change Φ v₁ H₂ ≠ Φ v₂ H₂; rw [← heq, h1, h2_H2]; decide))
        · exact hncH (hyperplaneCrosses_of_cubicalAdj hSC hCube v₀ c01 hH12
            (by change Φ v₀ H₁ ≠ Φ v₁ H₁; rw [h0_all H₁, h1]; decide)
            (by change Φ v₀ H₂ ≠ Φ v₁ H₂; rw [h0_all H₂, ← heq, h1]; decide))
      have h3_diff : Φ v₃ H₁ ≠ Φ v₃ H₂ := by
        by_contra heq
        cases h3 : Φ v₃ H₁
        · exact hncH (hyperplaneCrosses_of_cubicalAdj hSC hCube v₀ c23 hH12
            (by change Φ v₂ H₁ ≠ Φ v₃ H₁; rw [h2_H1, h3]; decide)
            (by change Φ v₂ H₂ ≠ Φ v₃ H₂; rw [h2_H2, ← heq, h3]; decide))
        · exact hncH (hyperplaneCrosses_of_cubicalAdj hSC hCube v₀ c30 hH12
            (by change Φ v₃ H₁ ≠ Φ v₀ H₁; rw [h0_all H₁, h3]; decide)
            (by change Φ v₃ H₂ ≠ Φ v₀ H₂; rw [h0_all H₂, ← heq, h3]; decide))
      have h13_eq : Φ v₁ H₁ = Φ v₃ H₁ := by
        by_contra hne
        exact hncH (hyperplaneCrosses_of_fourQuadrants hSC hCube v₀ hH12
          ⟨v₀, h0_all H₁, h0_all H₂⟩
          (by cases h : Φ v₁ H₁
              · exact ⟨v₁, h, Bool.eq_true_of_not_eq_false (by rw [← h]; exact h1_diff.symm)⟩
              · have h3f : Φ v₃ H₁ = false :=
                  Bool.eq_false_iff.mpr fun hc ↦ hne (h.trans hc.symm)
                exact ⟨v₃, h3f, Bool.eq_true_of_not_eq_false fun hc ↦ h3_diff (h3f.trans hc.symm)⟩)
          (by cases h : Φ v₁ H₁
              · have h3t : Φ v₃ H₁ = true :=
                  Bool.eq_true_of_not_eq_false fun hc ↦ hne (h.trans hc.symm)
                exact ⟨v₃, h3t, Bool.eq_false_iff.mpr fun hc ↦ h3_diff (h3t.trans hc.symm)⟩
              · exact ⟨v₁, h, Bool.eq_false_iff.mpr (by rw [← h]; exact h1_diff.symm)⟩)
          ⟨v₂, h2_H1, h2_H2⟩)
      let m := hMed.median v₀ v₁ v₃
      have hm_med := hMed.isMedian_median v₀ v₁ v₃
      have hm_eq := hyperplaneEmbed_median_apply hSC hCube hMed v₀ v₀ v₁ v₃
      have hm_ne_0 : m ≠ v₀ := by
        intro heq
        have hK : ∀ K, Φ v₀ K = Φ m K := fun K ↦ congrArg (fun x ↦ Φ x K) heq.symm
        cases h1 : Φ v₁ H₁
        · have h2 : Φ v₁ H₂ = true :=
            Bool.eq_true_of_not_eq_false (by rw [← h1]; exact h1_diff.symm)
          have h3 : Φ v₃ H₂ = true := Bool.eq_true_of_not_eq_false fun hc ↦
            h3_diff ((h13_eq.symm.trans h1).trans hc.symm)
          have hmH := hK H₂
          have hm2 : Φ m H₂ = Bool.median3 (Φ v₀ H₂) (Φ v₁ H₂) (Φ v₃ H₂) := hm_eq H₂
          rw [h0_all H₂, hm2, h0_all H₂, h2, h3] at hmH; cases hmH
        · have hmH := hK H₁
          have hm1 : Φ m H₁ = Bool.median3 (Φ v₀ H₁) (Φ v₁ H₁) (Φ v₃ H₁) := hm_eq H₁
          rw [h0_all H₁, hm1, h0_all H₁, h1, ← h13_eq, h1] at hmH; cases hmH
      obtain ⟨σ₀₁, hσ₀₁, hv0_01, hv1_01⟩ := c01
      obtain ⟨σ₃₀, hσ₃₀, hv3_30, hv0_30⟩ := c30
      have hm_01 : m ∈ σ₀₁ := PaperLib.AbstractCubeComplex.isGeodesicallyConvex_cube
        hσ₀₁ hSC hCube hv0_01 hv1_01 (hMed.connected _ _) (hMed.connected _ _) hm_med.1
      have hm_30 : m ∈ σ₃₀ := PaperLib.AbstractCubeComplex.isGeodesicallyConvex_cube
        hσ₃₀ hSC hCube hv0_30 hv3_30 (hMed.connected _ _) (hMed.connected _ _)
        (by simpa only [SimpleGraph.dist_comm, add_comm] using hm_med.2.2)
      have hm0 : X.cubicalAdj m v₀ := ⟨σ₀₁, hσ₀₁, hm_01, hv0_01⟩
      have hm1 : X.cubicalAdj m v₁ := ⟨σ₀₁, hσ₀₁, hm_01, hv1_01⟩
      have hm3 : X.cubicalAdj m v₃ := ⟨σ₃₀, hσ₃₀, hm_30, hv3_30⟩
      have hm_ne_1 : m ≠ v₁ := fun h ↦ nc13 ⟨σ₃₀, hσ₃₀, h ▸ hm_30, hv3_30⟩
      have hm_ne_3 : m ≠ v₃ := fun h ↦ nc13 ⟨σ₀₁, hσ₀₁, hv1_01, h ▸ hm_01⟩
      have hm_ne_2 : m ≠ v₂ := fun h ↦ nc02 ⟨σ₀₁, hσ₀₁, hv0_01, h ▸ hm_01⟩
      by_cases hm2 : X.cubicalAdj m v₂
      · have ex_cube_pair : ∀ x y : V, X.cubicalAdj m x → X.cubicalAdj x y → X.cubicalAdj m y →
            ∃ ρ ∈ X, m ∈ ρ ∧ x ∈ ρ ∧ y ∈ ρ := fun x y hmx hxy hmy ↦ by
          have hmem : ({m, x, y} : Finset V) ∈ X.osajdaThickening := by
            refine AbstractSimplicialComplex.isFlag_iff.mp hFlag
              (Finset.insert_nonempty _ _) fun τ hτ hτc ↦ ?_
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hτc
            have ha := hτ (Finset.mem_insert_self a {b})
            have hb := hτ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            have hcub : ∀ p q : V, (p = m ∨ p = x ∨ p = y) → (q = m ∨ q = x ∨ q = y) →
                X.cubicalAdj p q := by
              intro p q hp hq
              have self_c : ∀ z : V, X.cubicalAdj z z := fun z ↦ ⟨{z}, X.singleton_mem z, by simp⟩
              have sym_c : ∀ {p q : V}, X.cubicalAdj p q → X.cubicalAdj q p :=
                fun ⟨σ, hσ, hp', hq'⟩ ↦ ⟨σ, hσ, hq', hp'⟩
              rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
              · exact self_c _
              · exact hmx
              · exact hmy
              · exact sym_c hmx
              · exact self_c _
              · exact hxy
              · exact sym_c hmy
              · exact sym_c hxy
              · exact self_c _
            obtain ⟨σ, hσ, ha', hb'⟩ := hcub a b ha hb
            exact mem_osajdaThickening_iff.mpr ⟨Finset.insert_nonempty _ _, σ, hσ,
              Finset.insert_subset_iff.mpr ⟨ha', Finset.singleton_subset_iff.mpr hb'⟩⟩
          obtain ⟨_, ρ, hρ, hsub⟩ := mem_osajdaThickening_iff.mp hmem
          exact ⟨ρ, hρ, hsub (by simp), hsub (by simp), hsub (by simp)⟩
        obtain ⟨ρ₀₁, hρ₀₁, hm_ρ01, hv0_ρ01, hv1_ρ01⟩ :=
          ex_cube_pair v₀ v₁ hm0 ⟨σ₀₁, hσ₀₁, hv0_01, hv1_01⟩ hm1
        obtain ⟨ρ₁₂, hρ₁₂, hm_ρ12, hv1_ρ12, hv2_ρ12⟩ := ex_cube_pair v₁ v₂ hm1 c12 hm2
        obtain ⟨ρ₂₃, hρ₂₃, hm_ρ23, hv2_ρ23, hv3_ρ23⟩ := ex_cube_pair v₂ v₃ hm2 c23 hm3
        obtain ⟨ρ₃₀, hρ₃₀, hm_ρ30, hv3_ρ30, hv0_ρ30⟩ :=
          ex_cube_pair v₃ v₀ hm3 ⟨σ₃₀, hσ₃₀, hv3_30, hv0_30⟩ hm0
        let τ₀ := (X.minCube (Finset.insert_nonempty m {v₀})
          ⟨ρ₀₁, hρ₀₁, Finset.insert_subset_iff.mpr
            ⟨hm_ρ01, Finset.singleton_subset_iff.mpr hv0_ρ01⟩⟩).1
        let τ₁ := (X.minCube (Finset.insert_nonempty m {v₁})
          ⟨ρ₀₁, hρ₀₁, Finset.insert_subset_iff.mpr
            ⟨hm_ρ01, Finset.singleton_subset_iff.mpr hv1_ρ01⟩⟩).1
        let τ₂ := (X.minCube (Finset.insert_nonempty m {v₂})
          ⟨ρ₁₂, hρ₁₂, Finset.insert_subset_iff.mpr
            ⟨hm_ρ12, Finset.singleton_subset_iff.mpr hv2_ρ12⟩⟩).1
        let τ₃ := (X.minCube (Finset.insert_nonempty m {v₃})
          ⟨ρ₂₃, hρ₂₃, Finset.insert_subset_iff.mpr
            ⟨hm_ρ23, Finset.singleton_subset_iff.mpr hv3_ρ23⟩⟩).1
        have hτ0X : τ₀ ∈ X := (X.minCube _ _).2
        have hτ1X : τ₁ ∈ X := (X.minCube _ _).2
        have hτ2X : τ₂ ∈ X := (X.minCube _ _).2
        have hτ3X : τ₃ ∈ X := (X.minCube _ _).2
        have hmτ0 : m ∈ τ₀ := subset_minCube _ _ (Finset.mem_insert_self m {v₀})
        have hmτ1 : m ∈ τ₁ := subset_minCube _ _ (Finset.mem_insert_self m {v₁})
        have hmτ2 : m ∈ τ₂ := subset_minCube _ _ (Finset.mem_insert_self m {v₂})
        have hmτ3 : m ∈ τ₃ := subset_minCube _ _ (Finset.mem_insert_self m {v₃})
        have hvτ0 : v₀ ∈ τ₀ :=
          subset_minCube _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))
        have hvτ1 : v₁ ∈ τ₁ :=
          subset_minCube _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁))
        have hvτ2 : v₂ ∈ τ₂ :=
          subset_minCube _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
        have hvτ3 : v₃ ∈ τ₃ :=
          subset_minCube _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₃))
        have hN_pair : ∀ {a b : { w : V // X.oneSkeleton.Adj m w }} {τa τb ρ : Finset V},
            a ∈ τa.subtype (X.oneSkeleton.Adj m) → b ∈ τb.subtype (X.oneSkeleton.Adj m) →
            τa ⊆ ρ → τb ⊆ ρ → ρ ∈ X → m ∈ ρ → a ≠ b →
            (X.vertexLink m).oneSkeleton.Adj a b := fun {a b τa τb ρ} ha hb hta htb hρ hmρ hab ↦ by
          refine AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab,
            mem_vertexLink_iff.mpr ⟨Finset.insert_nonempty _ _, ρ, hρ, ?_⟩⟩
          simp only [Finset.insert_subset_iff, Finset.image_subset_iff, Finset.mem_insert,
            Finset.mem_singleton, forall_eq_or_imp, forall_eq]
          exact ⟨hmρ, hta (Finset.mem_subtype.mp ha), htb (Finset.mem_subtype.mp hb)⟩
        have find_non_adj : ∀ {vA vB : V} {τA τB : Finset V}
            (hτAX : τA ∈ X) (hτBX : τB ∈ X) (hmA : m ∈ τA) (hmB : m ∈ τB)
            (hvA : vA ∈ τA) (hvB : vB ∈ τB) (hm_ne_A : m ≠ vA) (hm_ne_B : m ≠ vB)
            (hnc : ¬ X.cubicalAdj vA vB),
            ∃ a ∈ τA.subtype (X.oneSkeleton.Adj m), ∃ b ∈ τB.subtype (X.oneSkeleton.Adj m),
              a ≠ b ∧ ¬ (X.vertexLink m).oneSkeleton.Adj a b := by
          intro vA vB τA τB hτAX hτBX hmA hmB hvA hvB hm_ne_A hm_ne_B hnc
          by_contra hall; push Not at hall
          let S := τA.subtype (X.oneSkeleton.Adj m) ∪ τB.subtype (X.oneSkeleton.Adj m)
          have hSne : S.Nonempty := by
            by_contra h0
            rw [Finset.not_nonempty_iff_eq_empty] at h0
            have hA0 : τA.subtype (X.oneSkeleton.Adj m) = ∅ :=
              Finset.subset_empty.mp (h0 ▸ Finset.subset_union_left)
            have hsub := cube_subset_of_adj_mem hτAX (X.singleton_mem m) hmA
              (Finset.mem_singleton_self m) fun w hw hadj ↦ by
                have hm : (⟨w, hadj⟩ : { w : V // X.oneSkeleton.Adj m w }) ∈
                    τA.subtype (X.oneSkeleton.Adj m) := Finset.mem_subtype.mpr hw
                rw [hA0] at hm; exact False.elim (Finset.notMem_empty _ hm)
            exact hm_ne_A (Finset.mem_singleton.mp (hsub hvA)).symm
          have hS_cl : (X.vertexLink m).oneSkeleton.IsClique (S : Set _) := by
            intro x hx y hy hxy
            simp only [S, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · exact hN_pair hx hy (Finset.Subset.rfl) (Finset.Subset.rfl) hτAX hmA hxy
            · exact hall x hx y hy hxy
            · exact (hall y hy x hx hxy.symm).symm
            · exact hN_pair hx hy (Finset.Subset.rfl) (Finset.Subset.rfl) hτBX hmB hxy
          have hS_mem : S ∈ X.vertexLink m := by
            have hflag_m := AbstractSimplicialComplex.flagClosure_eq_self_iff.mpr
              (isLocallyFiveLarge_iff.mp h5 m).isFlag
            rw [← hflag_m]
            exact AbstractSimplicialComplex.mem_flagClosure_iff.mpr ⟨hSne, hS_cl⟩
          obtain ⟨_, ρ, hρ, hsubρ⟩ := mem_vertexLink_iff.mp hS_mem
          rw [Finset.insert_subset_iff, Finset.image_subset_iff] at hsubρ
          have hvA_ρ : vA ∈ ρ := (cube_subset_of_adj_mem hτAX hρ hmA hsubρ.1 fun w hw hadj ↦
            hsubρ.2 ⟨w, hadj⟩ (Finset.mem_union_left _ (Finset.mem_subtype.mpr hw))) hvA
          have hvB_ρ : vB ∈ ρ := (cube_subset_of_adj_mem hτBX hρ hmB hsubρ.1 fun w hw hadj ↦
            hsubρ.2 ⟨w, hadj⟩ (Finset.mem_union_right _ (Finset.mem_subtype.mpr hw))) hvB
          exact hnc ⟨ρ, hρ, hvA_ρ, hvB_ρ⟩
        obtain ⟨a, haN, c, hcN, hac, hnac⟩ :=
          find_non_adj hτ0X hτ2X hmτ0 hmτ2 hvτ0 hvτ2 hm_ne_0 hm_ne_2 nc02
        obtain ⟨b, hbN, d, hdN, hbd, hnbd⟩ :=
          find_non_adj hτ1X hτ3X hmτ1 hmτ3 hvτ1 hvτ3 hm_ne_1 hm_ne_3 nc13
        have h0_01 : τ₀ ⊆ ρ₀₁ := (minCube_subset_iff _ _ hρ₀₁).mpr
          (Finset.insert_subset_iff.mpr ⟨hm_ρ01, Finset.singleton_subset_iff.mpr hv0_ρ01⟩)
        have h1_01 : τ₁ ⊆ ρ₀₁ := (minCube_subset_iff _ _ hρ₀₁).mpr
          (Finset.insert_subset_iff.mpr ⟨hm_ρ01, Finset.singleton_subset_iff.mpr hv1_ρ01⟩)
        have h1_12 : τ₁ ⊆ ρ₁₂ := (minCube_subset_iff _ _ hρ₁₂).mpr
          (Finset.insert_subset_iff.mpr ⟨hm_ρ12, Finset.singleton_subset_iff.mpr hv1_ρ12⟩)
        have h2_12 : τ₂ ⊆ ρ₁₂ := (minCube_subset_iff _ _ hρ₁₂).mpr
          (Finset.insert_subset_iff.mpr ⟨hm_ρ12, Finset.singleton_subset_iff.mpr hv2_ρ12⟩)
        have h2_23 : τ₂ ⊆ ρ₂₃ := (minCube_subset_iff _ _ hρ₂₃).mpr
          (Finset.insert_subset_iff.mpr ⟨hm_ρ23, Finset.singleton_subset_iff.mpr hv2_ρ23⟩)
        have h3_23 : τ₃ ⊆ ρ₂₃ := (minCube_subset_iff _ _ hρ₂₃).mpr
          (Finset.insert_subset_iff.mpr ⟨hm_ρ23, Finset.singleton_subset_iff.mpr hv3_ρ23⟩)
        have h3_30 : τ₃ ⊆ ρ₃₀ := (minCube_subset_iff _ _ hρ₃₀).mpr
          (Finset.insert_subset_iff.mpr ⟨hm_ρ30, Finset.singleton_subset_iff.mpr hv3_ρ30⟩)
        have h0_30 : τ₀ ⊆ ρ₃₀ := (minCube_subset_iff _ _ hρ₃₀).mpr
          (Finset.insert_subset_iff.mpr ⟨hm_ρ30, Finset.singleton_subset_iff.mpr hv0_ρ30⟩)
        have hab : a ≠ b := fun heq ↦
          hnac (hN_pair (heq ▸ hbN) hcN h1_12 h2_12 hρ₁₂ hm_ρ12 (heq ▸ hac))
        have hbc : b ≠ c := fun heq ↦
          hnac (hN_pair haN (heq ▸ hbN) h0_01 h1_01 hρ₀₁ hm_ρ01 (heq ▸ hac))
        have hcd : c ≠ d := fun heq ↦
          hnac (hN_pair haN (heq ▸ hdN) h0_30 h3_30 hρ₃₀ hm_ρ30 (heq ▸ hac))
        have hda : d ≠ a := fun heq ↦
          hnac (hN_pair (heq ▸ hdN) hcN h3_23 h2_23 hρ₂₃ hm_ρ23 hac)
        have hlk := (isLocallyFiveLarge_iff.mp h5 m).hasChordalFourCycles_oneSkeleton
          hab hac hda.symm hbc hbd hcd
          (hN_pair haN hbN h0_01 h1_01 hρ₀₁ hm_ρ01 hab)
          (hN_pair hbN hcN h1_12 h2_12 hρ₁₂ hm_ρ12 hbc)
          (hN_pair hcN hdN h2_23 h3_23 hρ₂₃ hm_ρ23 hcd)
          (hN_pair hdN haN h3_30 h0_30 hρ₃₀ hm_ρ30 hda)
        exact hlk.elim hnac hnbd
      · have hd0m : 1 ≤ X.oneSkeleton.dist v₀ m := by
          by_contra h0
          have heq0 : X.oneSkeleton.dist v₀ m = 0 := by omega
          have hreach : X.oneSkeleton.Reachable v₀ m := by
            rw [← X.toSquareComplex_oneSkeleton]; exact hSC.1 v₀ m
          exact hm_ne_0 (hreach.dist_eq_zero_iff.mp heq0).symm
        have hperim : X.oneSkeleton.dist m v₁ + X.oneSkeleton.dist v₁ v₂ +
            X.oneSkeleton.dist v₂ v₃ + X.oneSkeleton.dist v₃ m ≤ n := by
          have hd01 : X.oneSkeleton.dist v₀ v₁ =
              X.oneSkeleton.dist v₀ m + X.oneSkeleton.dist m v₁ := hm_med.1
          have hd03 : X.oneSkeleton.dist v₃ v₀ =
              X.oneSkeleton.dist v₃ m + X.oneSkeleton.dist m v₀ := hm_med.2.2
          rw [SimpleGraph.dist_comm (G := X.oneSkeleton) (u := m) (v := v₀)] at hd03
          omega
        exact ih m v₁ v₂ v₃ hm_ne_1 hm_ne_2 hm_ne_3 h12 h13 h23
          hm1 c12 c23 (let ⟨σ, hσ, ha, hb⟩ := hm3; ⟨σ, hσ, hb, ha⟩) hm2 nc13 hperim
  intro v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 a01 a12 a23 a30
  by_contra hnone
  rw [not_or] at hnone
  have nc02 : ¬ X.cubicalAdj v₀ v₂ := fun h ↦
    hnone.1 (oneSkeleton_osajdaThickening_adj_iff.mpr ⟨h02, h⟩)
  have nc13 : ¬ X.cubicalAdj v₁ v₃ := fun h ↦
    hnone.2 (oneSkeleton_osajdaThickening_adj_iff.mpr ⟨h13, h⟩)
  exact go _ v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23
    (oneSkeleton_osajdaThickening_adj_iff.mp a01).2
    (oneSkeleton_osajdaThickening_adj_iff.mp a12).2
    (oneSkeleton_osajdaThickening_adj_iff.mp a23).2
    (oneSkeleton_osajdaThickening_adj_iff.mp a30).2
    nc02 nc13 le_rfl

/-- Under `IsCATZero` on `X.toSquareComplex` and `X.IsLocallyFiveLarge`, the `1`-skeleton of
`X.osajdaThickening` has chordal `4`-cycles. -/
theorem osajdaThickening_hasChordalFourCycles_of_isCATZero
    (hcat : X.toSquareComplex.IsCATZero) (h5 : X.IsLocallyFiveLarge) :
    X.osajdaThickening.oneSkeleton.HasChordalFourCycles :=
  osajdaThickening_hasChordalFourCycles_of_isSimplyConnected hcat.simplyConnected h5

/-- Under `IsSimplyConnected` on `X.toSquareComplex` and `X.IsLocallyFiveLarge`,
`X.osajdaThickening` is flag-no-square (`IsFlagNoSquare`). -/
theorem osajdaThickening_isFlagNoSquare_of_isSimplyConnected
    (hSC : X.toSquareComplex.IsSimplyConnected) (h5 : X.IsLocallyFiveLarge) :
    X.osajdaThickening.IsFlagNoSquare :=
  ⟨PaperLib.AbstractCubeComplex.osajdaThickening_isFlag_of_isSimplyConnected hSC
      fun v ↦ (isLocallyFiveLarge_iff.mp h5 v).isFlag,
    osajdaThickening_hasChordalFourCycles_of_isSimplyConnected hSC h5⟩

/-- Under `IsCATZero` on `X.toSquareComplex` and `X.IsLocallyFiveLarge`, `X.osajdaThickening`
is flag-no-square (`IsFlagNoSquare`). -/
theorem osajdaThickening_isFlagNoSquare_of_isCATZero
    (hcat : X.toSquareComplex.IsCATZero) (h5 : X.IsLocallyFiveLarge) :
    X.osajdaThickening.IsFlagNoSquare :=
  osajdaThickening_isFlagNoSquare_of_isSimplyConnected hcat.simplyConnected h5

end OsajdaFlagNoSquare

/-! ### 2. Thickening Inheritance of `IsFlagNoSquare` -/

section FlagNoSquareInheritance
variable {V Y : Type*} (X : AbstractCubeComplex V) (α : Y → V)

/-- If `X.osajdaThickening` is a flag complex, then `X.thickening α` is also a flag complex for
every map `α : Y → V`. -/
theorem isFlag_thickening_of_osajda (h : X.osajdaThickening.IsFlag) :
    (X.thickening α).IsFlag := by
  classical
  rw [AbstractSimplicialComplex.isFlag_iff]
  intro σ hσne h2
  have himg_ne : (σ.image α).Nonempty := hσne.image α
  have himg_flag : σ.image α ∈ X.osajdaThickening := by
    refine AbstractSimplicialComplex.isFlag_iff.mp h himg_ne fun τ hτ hτcard ↦ ?_
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hτcard
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp (hτ (Finset.mem_insert_self u {v}))
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp
      (hτ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
    have hy12 : y₁ ≠ y₂ := fun heq ↦ huv (congrArg α heq)
    have hpair : ({y₁, y₂} : Finset Y) ∈ X.thickening α :=
      h2 (Finset.insert_subset_iff.mpr ⟨hy₁, Finset.singleton_subset_iff.mpr hy₂⟩)
        (Finset.card_pair hy12)
    obtain ⟨_, ρ, hρ, hsub⟩ := mem_thickening_iff.mp hpair
    exact mem_osajdaThickening_iff.mpr ⟨Finset.insert_nonempty _ _, ρ, hρ,
      Finset.insert_subset_iff.mpr ⟨hsub y₁ (by simp), Finset.singleton_subset_iff.mpr
        (hsub y₂ (by simp))⟩⟩
  obtain ⟨_, ρ, hρ, hsub⟩ := mem_osajdaThickening_iff.mp himg_flag
  exact mem_thickening_iff.mpr ⟨hσne, ρ, hρ, fun y hy ↦ hsub (Finset.mem_image_of_mem α hy)⟩

/-- If `X.osajdaThickening.oneSkeleton` has chordal `4`-cycles, then so does
`(X.thickening α).oneSkeleton` for every map `α : Y → V`. -/
theorem hasChordalFourCycles_thickening_of_osajda
    (h : X.osajdaThickening.oneSkeleton.HasChordalFourCycles) :
    (X.thickening α).oneSkeleton.HasChordalFourCycles := by
  intro y₀ y₁ y₂ y₃ h01 h02 h03 h12 h13 h23 a01 a12 a23 a30
  have c01 := (oneSkeleton_thickening_adj_iff.mp a01).2
  have c12 := (oneSkeleton_thickening_adj_iff.mp a12).2
  have c23 := (oneSkeleton_thickening_adj_iff.mp a23).2
  have c30 := (oneSkeleton_thickening_adj_iff.mp a30).2
  have self_cubical : ∀ v : V, X.cubicalAdj v v := fun v ↦
    ⟨{v}, X.singleton_mem v, Finset.mem_singleton_self v, Finset.mem_singleton_self v⟩
  have cubical_symm : ∀ {u v : V}, X.cubicalAdj u v → X.cubicalAdj v u :=
    fun ⟨σ, hσ, hu, hv⟩ ↦ ⟨σ, hσ, hv, hu⟩
  by_cases e02 : α y₀ = α y₂
  · exact Or.inl (oneSkeleton_thickening_adj_iff.mpr ⟨h02, e02 ▸ self_cubical (α y₀)⟩)
  by_cases e13 : α y₁ = α y₃
  · exact Or.inr (oneSkeleton_thickening_adj_iff.mpr ⟨h13, e13 ▸ self_cubical (α y₁)⟩)
  by_cases e01 : α y₀ = α y₁
  · exact Or.inl (oneSkeleton_thickening_adj_iff.mpr ⟨h02, e01 ▸ c12⟩)
  by_cases e12 : α y₁ = α y₂
  · exact Or.inl (oneSkeleton_thickening_adj_iff.mpr ⟨h02, e12 ▸ c01⟩)
  by_cases e23 : α y₂ = α y₃
  · exact Or.inr (oneSkeleton_thickening_adj_iff.mpr ⟨h13, e23 ▸ c12⟩)
  by_cases e30 : α y₃ = α y₀
  · exact Or.inr (oneSkeleton_thickening_adj_iff.mpr ⟨h13, e30 ▸ cubical_symm c01⟩)
  have e03 : α y₀ ≠ α y₃ := fun heq ↦ e30 heq.symm
  have hcyc := h e01 e02 e03 e12 e13 e23
    (oneSkeleton_osajdaThickening_adj_iff.mpr ⟨e01, c01⟩)
    (oneSkeleton_osajdaThickening_adj_iff.mpr ⟨e12, c12⟩)
    (oneSkeleton_osajdaThickening_adj_iff.mpr ⟨e23, c23⟩)
    (oneSkeleton_osajdaThickening_adj_iff.mpr ⟨e30, c30⟩)
  rcases hcyc with hc | hc
  · exact Or.inl (oneSkeleton_thickening_adj_iff.mpr
      ⟨h02, (oneSkeleton_osajdaThickening_adj_iff.mp hc).2⟩)
  · exact Or.inr (oneSkeleton_thickening_adj_iff.mpr
      ⟨h13, (oneSkeleton_osajdaThickening_adj_iff.mp hc).2⟩)

/-- If `X.osajdaThickening` is flag-no-square, then `X.thickening α` is flag-no-square for any
map `α : Y → V`. -/
theorem isFlagNoSquare_thickening_of_osajda (h : X.osajdaThickening.IsFlagNoSquare) :
    (X.thickening α).IsFlagNoSquare :=
  ⟨X.isFlag_thickening_of_osajda α h.isFlag,
    X.hasChordalFourCycles_thickening_of_osajda α h.hasChordalFourCycles_oneSkeleton⟩

end FlagNoSquareInheritance

/-! ### 3. Bounded Hypercube Complexes and Sharpness Witnesses -/

section Witnesses

/-- The `k`-skeleton of the `d`-dimensional Boolean hypercube `Q_d` as an abstract cube complex
on `Fin d → Bool`. -/
@[expose] def boundedHypercubeComplex (d k : ℕ) : AbstractCubeComplex (Fin d → Bool) where
  cubes := { σ | σ.Nonempty ∧ ∃ f : Fin d → Option Bool,
    (Finset.univ.filter fun i ↦ f i = none).card ≤ k ∧
    (σ : Set (Fin d → Bool)) = { x | ∀ i, ∀ b ∈ f i, x i = b } }
  nonempty_of_mem _ h := h.1
  singleton_mem v := ⟨Finset.singleton_nonempty v, fun i ↦ some (v i), by simp, by
    ext x; simp [funext_iff]⟩
  inter_mem {_ σ τ} := fun ⟨_, f, hf_card, hf_set⟩ ⟨_, g, _, hg_set⟩ ⟨x₀, hx₀⟩ ↦ by
    refine ⟨⟨x₀, hx₀⟩, fun i ↦ match f i, g i with
      | some b, _ => some b
      | none, y => y, ?_, ?_⟩
    · refine le_trans (Finset.card_le_card fun i hi ↦ ?_) hf_card
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      cases hf : f i with
      | none => rfl
      | some b => simp [hf] at hi
    · have hx₀_s : x₀ ∈ (σ : Set (Fin d → Bool)) := (Finset.mem_inter.mp hx₀).1
      have hx₀_t : x₀ ∈ (τ : Set (Fin d → Bool)) := (Finset.mem_inter.mp hx₀).2
      rw [hf_set] at hx₀_s; rw [hg_set] at hx₀_t
      ext x
      simp only [Finset.coe_inter, Set.mem_inter_iff, hf_set, hg_set, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxf, hxg⟩ i b hb
        cases hf : f i with
        | some b' =>
          rw [hf] at hb
          exact (Option.some.inj hb) ▸ hxf i b' hf
        | none =>
          rw [hf] at hb
          exact hxg i b hb
      · intro hx
        refine ⟨fun i b hb ↦ hx i b ?_, fun i b hb ↦ ?_⟩
        · cases hf : f i <;> simp_all
        · cases hf : f i with
          | none => exact hx i b (by simp [hf, hb])
          | some b' =>
            have h1 := hx₀_s i b' hf; have h2 := hx₀_t i b hb
            exact (hx i b' (by simp [hf])).trans (h1.symm.trans h2)
  hypercube_faces {σ} := fun ⟨_, f, hf_card, hf_set⟩ ↦ by
    classical
    let ι := { i : Fin d // f i = none }
    let idx := Fintype.equivFin ι
    let e : σ ≃ (Fin (Fintype.card ι) → Bool) :=
      { toFun := fun x j ↦ x.1 (idx.symm j).1
        invFun := fun y ↦ ⟨fun i ↦ if hi : f i = none then y (idx ⟨i, hi⟩) else (f i).getD false,
          by
            rw [← Finset.mem_coe, hf_set]
            intro i b hb
            have hfn : f i ≠ none := fun h ↦ by simp [h] at hb
            dsimp only
            rw [dite_eq_right hfn, Option.mem_def.mp hb]; rfl⟩
        left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
          by_cases hi : f i = none
          · simp [hi]
          · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hi
            have hx : x.1 ∈ (σ : Set (Fin d → Bool)) := x.2
            rw [hf_set] at hx; simp [hb, (hx i b hb).symm])
        right_inv := fun y ↦ funext fun j ↦ by
          have hi : f (idx.symm j).1 = none := (idx.symm j).2
          simp [hi] }
    refine ⟨Fintype.card ι, e, fun τ hτσ ↦ ?_⟩
    constructor
    · rintro ⟨hτne, f', _, hf'_set⟩
      refine ⟨fun j ↦ f' (idx.symm j).1, Set.ext fun x ↦ ?_⟩
      constructor
      · intro hxτ
        refine ⟨hτσ hxτ, fun j b hb ↦ ?_⟩
        have hx' : x ∈ (τ : Set (Fin d → Bool)) := hxτ
        rw [hf'_set] at hx'; exact hx' (idx.symm j).1 b hb
      · rintro ⟨hxσ, hxg⟩
        rw [hf'_set]
        intro i b hb
        by_cases hi : f i = none
        · have h := hxg (idx ⟨i, hi⟩) b (by simpa [hi] using hb)
          simpa [e, hi] using h
        · obtain ⟨x₀, hx₀⟩ := hτne
          have hx₀_σ : x₀ ∈ (σ : Set (Fin d → Bool)) := hτσ hx₀
          have hx₀_τ : x₀ ∈ (τ : Set (Fin d → Bool)) := hx₀
          rw [hf_set] at hx₀_σ; rw [hf'_set] at hx₀_τ
          obtain ⟨b₀, hb₀⟩ := Option.ne_none_iff_exists'.mp hi
          have hx_σ : x ∈ (σ : Set (Fin d → Bool)) := hxσ
          rw [hf_set] at hx_σ
          exact (hx_σ i b₀ hb₀).trans ((hx₀_σ i b₀ hb₀).symm.trans (hx₀_τ i b hb))
    · rintro ⟨g, hg_set⟩
      rcases τ.eq_empty_or_nonempty with rfl | hτne
      · exfalso
        have hmem : (e.symm fun j ↦ match g j with | some b => b | none => false).1 ∈
            ((∅ : Finset (Fin d → Bool)) : Set (Fin d → Bool)) := by
          rw [hg_set]
          refine ⟨(e.symm _).2, fun j b hb ↦ ?_⟩
          rw [e.apply_symm_apply]
          rw [Option.mem_def.mp hb]
        simp at hmem
      · let f' : Fin d → Option Bool := fun i ↦
          if hi : f i = none then g (idx ⟨i, hi⟩) else f i
        refine ⟨hτne, f', ?_, Set.ext fun x ↦ ?_⟩
        · refine le_trans (Finset.card_le_card fun i hi ↦ ?_) hf_card
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f'] at hi ⊢
          by_cases hf : f i = none
          · exact hf
          · simp [hf] at hi
        · constructor
          · intro hxτ
            have hxτ' : x ∈ (τ : Set (Fin d → Bool)) := hxτ
            rw [hg_set] at hxτ'
            obtain ⟨hxσ, hxg⟩ := hxτ'
            have hxσ' : x ∈ (σ : Set (Fin d → Bool)) := hxσ
            rw [hf_set] at hxσ'
            intro i b hb
            by_cases hi : f i = none
            · simp only [f', hi, ↓reduceDIte] at hb
              have h := hxg (idx ⟨i, hi⟩) b hb
              simpa [e, hi] using h
            · simp only [f', dite_eq_right hi] at hb; exact hxσ' i b hb
          · intro hx
            rw [hg_set]
            have hxσ : x ∈ σ := by
              rw [← Finset.mem_coe, hf_set]
              intro i b hb
              have hfn : f i ≠ none := fun h ↦ by simp [h] at hb
              exact hx i b (by simp [f', hfn, hb])
            refine ⟨hxσ, fun j b hb ↦ ?_⟩
            have hi : f (idx.symm j).1 = none := (idx.symm j).2
            exact hx (idx.symm j).1 b (by simp [f', hi, hb])

@[simp, grind =] lemma mem_boundedHypercubeComplex_iff {d k : ℕ} {σ : Finset (Fin d → Bool)} :
    σ ∈ boundedHypercubeComplex d k ↔ σ.Nonempty ∧ ∃ f : Fin d → Option Bool,
      (Finset.univ.filter fun i ↦ f i = none).card ≤ k ∧
      (σ : Set (Fin d → Bool)) = { x | ∀ i, ∀ b ∈ f i, x i = b } := Iff.rfl

private lemma card_subcube_pattern_fin {d : ℕ} (σ : Finset (Fin d → Bool))
    (f : Fin d → Option Bool)
    (hset : (σ : Set (Fin d → Bool)) = { x | ∀ i, ∀ b ∈ f i, x i = b }) :
    σ.card = 2 ^ (Finset.univ.filter fun i ↦ f i = none).card := by
  classical
  let ι := { x : Fin d → Bool // ∀ i, ∀ b ∈ f i, x i = b }
  let eσ : σ ≃ ι :=
    { toFun := fun x ↦ ⟨x.1, by have h := x.2; rw [← Finset.mem_coe, hset] at h; exact h⟩
      invFun := fun x ↦ ⟨x.1, by rw [← Finset.mem_coe, hset]; exact x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let efree : ι ≃ ({ i : Fin d // f i = none } → Bool) :=
    { toFun := fun x i ↦ x.1 i.1
      invFun := fun g ↦ ⟨fun i ↦ if hi : f i = none then g ⟨i, hi⟩ else (f i).getD false,
        fun i b hb ↦ by
          dsimp only
          have hfn : f i ≠ none := fun h ↦ by simp [h] at hb
          rw [dite_eq_right hfn, Option.mem_def.mp hb]; rfl⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
        by_cases hi : f i = none
        · simp [hi]
        · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hi
          simp [hb, (x.2 i b hb).symm])
      right_inv := fun g ↦ funext fun i ↦ by simp [i.2] }
  simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype] using
    Fintype.card_congr (eσ.trans efree)

private lemma boundedHypercubeComplex_oneSkeleton_adj {d k : ℕ} (hk : 1 ≤ k)
    {u v : Fin d → Bool} :
    (boundedHypercubeComplex d k).oneSkeleton.Adj u v ↔
      ∃ i : Fin d, v = SquareComplex.flipBit u i := by
  rw [oneSkeleton_adj, mem_boundedHypercubeComplex_iff]
  constructor
  · rintro ⟨hne, _, f, _, hset⟩
    have hfin : (Finset.univ.filter fun i ↦ f i = none).card = 1 := by
      have hcard : ({u, v} : Finset (Fin d → Bool)).card = 2 := Finset.card_pair hne
      have hpow := card_subcube_pattern_fin {u, v} f hset
      rw [hcard] at hpow
      have heq : 2 ^ 1 = 2 ^ (Finset.univ.filter fun i ↦ f i = none).card := by simpa using hpow
      exact ((Nat.pow_right_injective (by decide : 1 < 2)) heq).symm
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hfin
    refine ⟨i, funext fun j ↦ ?_⟩
    have hu : u ∈ (({u, v} : Finset (Fin d → Bool)) : Set _) := by simp
    have hv : v ∈ (({u, v} : Finset (Fin d → Bool)) : Set _) := by simp
    rw [hset] at hu hv
    by_cases hji : j = i
    · subst hji; rw [SquareComplex.flipBit_self]
      by_contra hcon
      apply hne; ext m
      by_cases hm : m = j
      · subst hm; revert hcon; cases u m <;> cases v m <;> decide
      · have hfn : f m ≠ none := fun hmn ↦
          hm (Finset.mem_singleton.mp (hi ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmn⟩))
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hfn
        exact (hu m b hb).trans (hv m b hb).symm
    · rw [SquareComplex.flipBit_apply_ne _ hji]
      have hfn : f j ≠ none := fun hjn ↦
        hji (Finset.mem_singleton.mp (hi ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjn⟩))
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hfn
      exact (hv j b hb).trans (hu j b hb).symm
  · rintro ⟨i, rfl⟩
    refine ⟨(SquareComplex.flipBit_ne u i).symm, Finset.insert_nonempty _ _,
      fun j ↦ if j = i then none else some (u j), ?_, ?_⟩
    · have hf : (Finset.univ.filter fun j : Fin d ↦ (if j = i then none else some (u j)) = none) =
          {i} := by ext j; by_cases hj : j = i <;> simp [hj]
      rw [hf, Finset.card_singleton]; exact hk
    · ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | rfl) j b hb
        · split_ifs at hb with hj <;> simp_all
        · split_ifs at hb with hj
          · simp at hb
          · rw [Option.mem_def, Option.some.injEq] at hb
            rw [← hb, SquareComplex.flipBit_apply_ne _ hj]
      · intro hx
        by_cases hxi : x i = u i
        · left; ext j
          by_cases hj : j = i
          · exact hj ▸ hxi
          · exact hx j (u j) (by simp [hj])
        · right; ext j
          by_cases hj : j = i
          · subst hj; rw [SquareComplex.flipBit_self]
            revert hxi; cases x j <;> cases u j <;> decide
          · rw [SquareComplex.flipBit_apply_ne _ hj]; exact hx j (u j) (by simp [hj])

private lemma isCATZero_of_squareEquiv {V₁ E₁ V₂ E₂ : Type*}
    {X₁ : SquareComplex V₁ E₁} {X₂ : SquareComplex V₂ E₂}
    (hcat : X₂.IsCATZero) (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (hsrc : ∀ e, X₂.src (eE e) = eV (X₁.src e))
    (htgt : ∀ e, X₂.tgt (eE e) = eV (X₁.tgt e))
    (hopp : ∀ e, eE (X₁.opp e) = X₂.opp (eE e))
    (hsq : ∀ e₁ e₂ e₃ e₄, X₁.isSquare e₁ e₂ e₃ e₄ ↔
      X₂.isSquare (eE e₁) (eE e₂) (eE e₃) (eE e₄)) :
    X₁.IsCATZero := by
  have hpath : ∀ {u v : V₁} {w : List E₁},
      X₁.IsPath u w v → X₂.IsPath (eV u) (w.map eE) (eV v) := by
    intro u v w hw
    induction w generalizing u with
    | nil => exact congrArg eV hw
    | cons e t ih =>
      obtain ⟨rfl, hpt⟩ := SquareComplex.isPath_cons.mp hw
      exact SquareComplex.isPath_cons.mpr ⟨hsrc e, (htgt e).symm ▸ ih hpt⟩
  have hpath_back : ∀ {u v : V₂} {w : List E₂},
      X₂.IsPath u w v → X₁.IsPath (eV.symm u) (w.map eE.symm) (eV.symm v) := by
    intro u v w hw
    induction w generalizing u with
    | nil => exact congrArg eV.symm hw
    | cons e t ih =>
      obtain ⟨rfl, hpt⟩ := SquareComplex.isPath_cons.mp hw
      have hsrc' : X₁.src (eE.symm e) = eV.symm (X₂.src e) := by
        apply eV.injective; rw [← hsrc, eE.apply_symm_apply, eV.apply_symm_apply]
      have htgt' : X₁.tgt (eE.symm e) = eV.symm (X₂.tgt e) := by
        apply eV.injective; rw [← htgt, eE.apply_symm_apply, eV.apply_symm_apply]
      exact SquareComplex.isPath_cons.mpr ⟨hsrc', htgt' ▸ ih hpt⟩
  have hhom_back : ∀ {u v : V₂} {w₁ w₂ : List E₂},
      X₂.Homotopic u v w₁ w₂ →
      X₁.Homotopic (eV.symm u) (eV.symm v) (w₁.map eE.symm) (w₂.map eE.symm) := by
    intro u v w₁ w₂ h
    induction h with
    | refl => exact SquareComplex.Homotopic.refl _
    | @tail _ w₃ _ hs ih =>
      refine ih.trans (Relation.ReflTransGen.single ?_)
      have hopp' : ∀ e : E₂, eE.symm (X₂.opp e) = X₁.opp (eE.symm e) := fun e ↦
        eE.injective (by rw [eE.apply_symm_apply, hopp, eE.apply_symm_apply])
      cases hs with
      | backtrack hb =>
        cases hb with
        | @insert p s m eb hp hs he =>
          have hsrc' : X₁.src (eE.symm eb) = eV.symm m := by
            apply eV.injective; rw [← hsrc, eE.apply_symm_apply, eV.apply_symm_apply, he]
          simpa [List.map_append, List.map_cons, hopp'] using SquareComplex.HomotopyStep.backtrack
            (SquareComplex.BacktrackStep.insert (hpath_back hp) (hpath_back hs) hsrc')
        | @delete p s m eb hp hs he =>
          have hsrc' : X₁.src (eE.symm eb) = eV.symm m := by
            apply eV.injective; rw [← hsrc, eE.apply_symm_apply, eV.apply_symm_apply, he]
          simpa [List.map_append, List.map_cons, hopp'] using SquareComplex.HomotopyStep.backtrack
            (SquareComplex.BacktrackStep.delete (hpath_back hp) (hpath_back hs) hsrc')
      | squareFlip hp hf =>
        cases hf with
        | @flip p s a₁ a₂ a₃ a₄ hsqf =>
          have hsq1 : X₁.isSquare (eE.symm a₁) (eE.symm a₂) (eE.symm a₃) (eE.symm a₄) :=
            (hsq _ _ _ _).mpr (by simpa [eE.apply_symm_apply] using hsqf)
          simpa [List.map_append, List.map_cons, hopp'] using SquareComplex.HomotopyStep.squareFlip
            (by simpa [List.map_append, List.map_cons] using hpath_back hp)
            (SquareComplex.SquareFlipStep.flip (p.map eE.symm) (s.map eE.symm) hsq1)
  refine
    { simplyConnected := ⟨{ preconnected := fun u v ↦ ?_
                            nonempty := hcat.simplyConnected.1.nonempty.map eV.symm },
        fun u w hw ↦ ?_⟩
      embeddedSquares := fun e₁ e₂ e₃ e₄ h ↦ ?_
      noSharedConsecutiveEdges := fun e₁ e₂ e₃ e₄ e₃' e₄' h₁ h₂ ↦ ?_
      threeSquareCyclesSpanCube := fun e₁ e₂ e₃ f₁₂ f₂₁ f₂₃ f₃₂ f₁₃ f₃₁ h12 h23 h13 ↦ ?_ }
  · obtain ⟨w, hw⟩ :=
      SquareComplex.reachable_iff_exists_isPath.mp (hcat.simplyConnected.1 (eV u) (eV v))
    exact SquareComplex.reachable_iff_exists_isPath.mpr
      ⟨w.map eE.symm, by simpa using hpath_back hw⟩
  · have hm := hhom_back (hcat.simplyConnected.2 (eV u) (w.map eE) (hpath hw))
    simpa [Function.comp_def] using hm
  · have hnd := hcat.embeddedSquares ((hsq _ _ _ _).mp h)
    rw [hsrc, hsrc, hsrc, hsrc] at hnd
    exact (List.nodup_map_iff eV.injective).mp (by simpa using hnd)
  · obtain ⟨h3, h4⟩ := hcat.noSharedConsecutiveEdges ((hsq _ _ _ _).mp h₁) ((hsq _ _ _ _).mp h₂)
    exact ⟨eE.injective h3, eE.injective h4⟩
  · have h12' : X₂.isSquare (eE e₁) (eE f₁₂) (X₂.opp (eE f₂₁)) (X₂.opp (eE e₂)) := by
      simpa [hopp] using (hsq _ _ _ _).mp h12
    have h23' : X₂.isSquare (eE e₂) (eE f₂₃) (X₂.opp (eE f₃₂)) (X₂.opp (eE e₃)) := by
      simpa [hopp] using (hsq _ _ _ _).mp h23
    have h13' : X₂.isSquare (eE e₁) (eE f₁₃) (X₂.opp (eE f₃₁)) (X₂.opp (eE e₃)) := by
      simpa [hopp] using (hsq _ _ _ _).mp h13
    obtain ⟨g₁, g₂, g₃, hg1, hg2, hg3⟩ := hcat.threeSquareCyclesSpanCube h12' h23' h13'
    refine ⟨eE.symm g₁, eE.symm g₂, eE.symm g₃, ?_, ?_, ?_⟩
    · exact (hsq _ _ _ _).mpr (by simpa [hopp, eE.apply_symm_apply] using hg1)
    · exact (hsq _ _ _ _).mpr (by simpa [hopp, eE.apply_symm_apply] using hg2)
    · exact (hsq _ _ _ _).mpr (by simpa [hopp, eE.apply_symm_apply] using hg3)

/-- Every bounded hypercube complex `boundedHypercubeComplex d k` of dimension cap `k ≥ 2`
has a combinatorial `CAT(0)` square complex `toSquareComplex`. -/
theorem isCATZero_boundedHypercubeComplex (d k : ℕ) (hk : 2 ≤ k) :
    (boundedHypercubeComplex d k).toSquareComplex.IsCATZero := by
  classical
  let X := boundedHypercubeComplex d k
  have hk1 : 1 ≤ k := by omega
  let dir : { p : (Fin d → Bool) × (Fin d → Bool) // X.oneSkeleton.Adj p.1 p.2 } → Fin d :=
    fun e ↦ ((boundedHypercubeComplex_oneSkeleton_adj hk1).mp e.2).choose
  have hdir : ∀ e, SquareComplex.flipBit e.1.1 (dir e) = e.1.2 :=
    fun e ↦ (((boundedHypercubeComplex_oneSkeleton_adj hk1).mp e.2).choose_spec).symm
  let eEdge : { p : (Fin d → Bool) × (Fin d → Bool) // X.oneSkeleton.Adj p.1 p.2 } ≃
      SquareComplex.CubeEdge d Set.univ :=
    { toFun := fun e ↦ ⟨e.1.1, dir e, trivial, trivial⟩
      invFun := fun e ↦ ⟨(e.src, SquareComplex.flipBit e.src e.dir),
        (boundedHypercubeComplex_oneSkeleton_adj hk1).mpr ⟨e.dir, rfl⟩⟩
      left_inv := fun e ↦ Subtype.ext (Prod.ext rfl (hdir e))
      right_inv := fun e ↦ SquareComplex.CubeEdge.ext rfl (SquareComplex.flipBit_inj (hdir _)) }
  let eV : (Fin d → Bool) ≃ { x : Fin d → Bool // x ∈ (Set.univ : Set (Fin d → Bool)) } :=
    Equiv.Set.univ _ |>.symm
  refine isCATZero_of_squareEquiv (SquareComplex.isCATZero_cubeSquareComplex d) eV eEdge
    (fun _ ↦ rfl) (fun e ↦ Subtype.ext (hdir e)) (fun e ↦ ?_) (fun e₁ e₂ e₃ e₄ ↦ ?_)
  · apply SquareComplex.CubeEdge.ext
    · exact (hdir e).symm
    · apply SquareComplex.flipBit_inj (x := e.1.2)
      calc SquareComplex.flipBit e.1.2 (dir (X.toSquareComplex.opp e))
        _ = e.1.1 := hdir (X.toSquareComplex.opp e)
        _ = SquareComplex.flipBit (SquareComplex.flipBit e.1.1 (dir e)) (dir e) := by
          rw [SquareComplex.flipBit_flipBit]
        _ = SquareComplex.flipBit e.1.2 (dir e) := by rw [hdir e]
  · rw [toSquareComplex_isSquare_iff, SquareComplex.cubeIdealComplex_isSquare_iff]
    constructor
    · rintro ⟨h12, h23, h34, h41, σ, hσ, hdim, hset⟩
      have hnd := isEmbeddedSquares_toSquareComplex X ⟨h12, h23, h34, h41, σ, hσ, hdim, hset⟩
      simp only [toSquareComplex_src, List.nodup_cons, List.mem_cons, not_or] at hnd
      have he2_src : e₂.1.1 = SquareComplex.flipBit e₁.1.1 (dir e₁) := by rw [hdir e₁, h12]
      have hne_ij : dir e₁ ≠ dir e₂ := fun heq ↦ hnd.1.2.1 <| by
        calc e₁.1.1 = SquareComplex.flipBit (SquareComplex.flipBit e₁.1.1 (dir e₁)) (dir e₁) :=
            (SquareComplex.flipBit_flipBit _ _).symm
          _ = SquareComplex.flipBit e₂.1.1 (dir e₂) := by rw [← he2_src, heq]
          _ = e₃.1.1 := (hdir e₂).trans h23
      have hcard4 : σ.card = 4 := by rw [card_eq_two_pow_cubeDim hσ, hdim]; decide
      have hσ_eq : (σ : Set (Fin d → Bool)) = {e₁.1.1, e₂.1.1, e₃.1.1, e₄.1.1} := hset
      have hmem4 : e₄.1.1 ∈ σ ∧ e₃.1.1 ∈ σ ∧ e₂.1.1 ∈ σ ∧ e₁.1.1 ∈ σ := by
        rw [← Finset.mem_coe, ← Finset.mem_coe, ← Finset.mem_coe, ← Finset.mem_coe, hσ_eq]; simp
      obtain ⟨_, f, _, hf⟩ := mem_boundedHypercubeComplex_iff.mp hσ
      have hmem_f : ∀ {v : Fin d → Bool}, v ∈ σ → ∀ i, ∀ b ∈ f i, v i = b := by
        intro v hv
        have hv' : v ∈ (σ : Set (Fin d → Bool)) := hv; rwa [hf] at hv'
      have hfree_sub : {dir e₁, dir e₂} ⊆ Finset.univ.filter fun m ↦ f m = none := fun m hm ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hfn
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hfn
        rcases Finset.mem_insert.mp hm with rfl | hm2
        · have h1 := hmem_f hmem4.2.2.2 (dir e₁) b hb
          have h2 := hmem_f hmem4.2.2.1 (dir e₁) b hb
          have hc := congrFun (h12.symm.trans (hdir e₁).symm) (dir e₁)
          rw [SquareComplex.flipBit_self, h1, h2] at hc; cases e₂.1.1 (dir e₁) <;> simp at hc
        · obtain rfl : m = dir e₂ := Finset.mem_singleton.mp hm2
          have h2 := hmem_f hmem4.2.2.1 (dir e₂) b hb
          have h3 := hmem_f hmem4.2.1 (dir e₂) b hb
          have hc := congrFun (h23.symm.trans (hdir e₂).symm) (dir e₂)
          rw [SquareComplex.flipBit_self, h2, h3] at hc; cases e₃.1.1 (dir e₂) <;> simp at hc
      have hcnt : (Finset.univ.filter fun m ↦ f m = none).card = 2 := by
        have hpow := card_subcube_pattern_fin σ f hf
        rw [hcard4] at hpow
        exact ((Nat.pow_right_injective (by decide : 1 < 2)) (by simpa using hpow)).symm
      have hfree_eq : Finset.univ.filter (fun m ↦ f m = none) = {dir e₁, dir e₂} :=
        (Finset.eq_of_subset_of_card_le hfree_sub (by rw [hcnt, Finset.card_pair hne_ij])).symm
      have hf_eq : ∀ v ∈ σ, ∀ m, m ≠ dir e₁ → m ≠ dir e₂ → v m = e₁.1.1 m := fun v hv m h1 h2 ↦ by
        have hfn : f m ≠ none := fun h ↦ by
          have hm := hfree_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩
          simp [h1, h2] at hm
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hfn
        exact (hmem_f hv m b hb).trans (hmem_f hmem4.2.2.2 m b hb).symm
      have hi4 : dir e₄ = dir e₂ := by
        have h41_flip : e₁.1.1 = SquareComplex.flipBit e₄.1.1 (dir e₄) :=
          h41.symm.trans (hdir e₄).symm
        by_contra hne4
        by_cases h41_i : dir e₄ = dir e₁
        · have he4_2 : e₄.1.1 = e₂.1.1 := by
            calc e₄.1.1 = SquareComplex.flipBit (SquareComplex.flipBit e₄.1.1 (dir e₄)) (dir e₄) :=
                (SquareComplex.flipBit_flipBit _ _).symm
              _ = SquareComplex.flipBit e₁.1.1 (dir e₁) := by rw [← h41_flip, h41_i]
              _ = e₂.1.1 := he2_src.symm
          exact hnd.2.1.2.1 he4_2.symm
        · have he4_1 : e₄.1.1 = e₁.1.1 := funext fun m ↦ by
            by_cases hm : m = dir e₄
            · exact hf_eq e₄.1.1 hmem4.1 m (hm ▸ h41_i) (hm ▸ hne4)
            · have := congrFun h41_flip m
              rw [SquareComplex.flipBit_apply_ne _ hm] at this; exact this.symm
          exact e₄.2.ne (he4_1.trans h41.symm)
      have he4_val : e₄.1.1 = SquareComplex.flipBit e₁.1.1 (dir e₂) := by
        calc e₄.1.1 = SquareComplex.flipBit (SquareComplex.flipBit e₄.1.1 (dir e₄)) (dir e₄) :=
            (SquareComplex.flipBit_flipBit _ _).symm
          _ = SquareComplex.flipBit e₁.1.1 (dir e₂) := by rw [hdir e₄, h41, hi4]
      have he3_val : e₃.1.1 =
          SquareComplex.flipBit (SquareComplex.flipBit e₁.1.1 (dir e₁)) (dir e₂) := by
        rw [← h23, ← hdir e₂, ← he2_src]
      have hi3 : dir e₃ = dir e₁ := by
        apply SquareComplex.flipBit_inj (x := e₃.1.1)
        rw [hdir e₃, h34, he4_val, he3_val, SquareComplex.flipBit_comm _ hne_ij,
          SquareComplex.flipBit_flipBit]
      exact ⟨hne_ij, he2_src, he3_val, hi3, he4_val, hi4⟩
    · rintro ⟨hne, he2, he3_v, he3_d, he4_v, he4_d⟩
      change dir e₁ ≠ dir e₂ at hne
      change dir e₃ = dir e₁ at he3_d
      change dir e₄ = dir e₂ at he4_d
      have h_e2 : e₂.1.1 = SquareComplex.flipBit e₁.1.1 (dir e₁) := he2
      have h_e3 : e₃.1.1 = SquareComplex.flipBit (SquareComplex.flipBit e₁.1.1 (dir e₁)) (dir e₂) :=
        he3_v
      have h_e4 : e₄.1.1 = SquareComplex.flipBit e₁.1.1 (dir e₂) := he4_v
      have h12 : e₁.1.2 = e₂.1.1 := (hdir e₁).symm.trans h_e2.symm
      have h23 : e₂.1.2 = e₃.1.1 := by rw [← hdir e₂, h_e2, h_e3]
      have h34 : e₃.1.2 = e₄.1.1 := by
        rw [← hdir e₃, he3_d, h_e3, SquareComplex.flipBit_comm _ hne,
          SquareComplex.flipBit_flipBit, h_e4]
      have h41 : e₄.1.2 = e₁.1.1 := by
        rw [← hdir e₄, he4_d, h_e4, SquareComplex.flipBit_flipBit]
      let f : Fin d → Option Bool := fun m ↦
        if m = dir e₁ ∨ m = dir e₂ then none else some (e₁.1.1 m)
      have hfree_card : (Finset.univ.filter fun m ↦ f m = none).card = 2 := by
        have hfeq : Finset.univ.filter (fun m ↦ f m = none) = {dir e₁, dir e₂} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, f]
          split_ifs with h <;> simp [h]
        rw [hfeq, Finset.card_pair hne]
      let σ : Finset (Fin d → Bool) := {e₁.1.1, e₂.1.1, e₃.1.1, e₄.1.1}
      have hσ : σ ∈ boundedHypercubeComplex d k := by
        refine mem_boundedHypercubeComplex_iff.mpr ⟨Finset.insert_nonempty _ _, f,
          by omega, ?_⟩
        have h_in : ∀ {v : Fin d → Bool},
            (∀ m, m ≠ dir e₁ → m ≠ dir e₂ → v m = e₁.1.1 m) →
            ∀ m, ∀ b ∈ f m, v m = b := fun hv m b hb ↦ by
          dsimp only [f] at hb; split_ifs at hb with h
          · simp at hb
          · push Not at h
            rw [Option.mem_def, Option.some.injEq] at hb
            rw [hv m h.1 h.2, hb]
        have hf1 : ∀ m, ∀ b ∈ f m, e₁.1.1 m = b := h_in fun _ _ _ ↦ rfl
        have hf2 : ∀ m, ∀ b ∈ f m, e₂.1.1 m = b := h_in fun m h1 _ ↦ by
          rw [h_e2, SquareComplex.flipBit_apply_ne _ h1]
        have hf3 : ∀ m, ∀ b ∈ f m, e₃.1.1 m = b := h_in fun m h1 h2 ↦ by
          rw [h_e3, SquareComplex.flipBit_apply_ne _ h2, SquareComplex.flipBit_apply_ne _ h1]
        have hf4 : ∀ m, ∀ b ∈ f m, e₄.1.1 m = b := h_in fun m _ h2 ↦ by
          rw [h_e4, SquareComplex.flipBit_apply_ne _ h2]
        ext x
        simp only [σ, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact hf1
          · exact hf2
          · exact hf3
          · exact hf4
        · intro hx
          have hrest : ∀ m, m ≠ dir e₁ → m ≠ dir e₂ → x m = e₁.1.1 m :=
            fun m h1 h2 ↦ hx m (e₁.1.1 m) (by simp [f, h1, h2])
          by_cases bx1 : x (dir e₁) = e₁.1.1 (dir e₁) <;>
            by_cases bx2 : x (dir e₂) = e₁.1.1 (dir e₂)
          · left; ext m
            by_cases hm1 : m = dir e₁
            · exact hm1 ▸ bx1
            · by_cases hm2 : m = dir e₂
              · exact hm2 ▸ bx2
              · exact hrest m hm1 hm2
          · right; right; right; ext m
            rw [h_e4]
            by_cases hm2 : m = dir e₂
            · rw [hm2, SquareComplex.flipBit_self]
              cases hx2 : x (dir e₂) <;> cases he12 : e₁.1.1 (dir e₂) <;>
                simp [hx2, he12] at bx2 ⊢
            · rw [SquareComplex.flipBit_apply_ne _ hm2]
              by_cases hm1 : m = dir e₁
              · exact hm1 ▸ bx1
              · exact hrest m hm1 hm2
          · right; left; ext m
            rw [h_e2]
            by_cases hm1 : m = dir e₁
            · rw [hm1, SquareComplex.flipBit_self]
              cases hx1 : x (dir e₁) <;> cases he11 : e₁.1.1 (dir e₁) <;>
                simp [hx1, he11] at bx1 ⊢
            · rw [SquareComplex.flipBit_apply_ne _ hm1]
              by_cases hm2 : m = dir e₂
              · exact hm2 ▸ bx2
              · exact hrest m hm1 hm2
          · right; right; left; ext m
            rw [h_e3]
            by_cases hm2 : m = dir e₂
            · rw [hm2, SquareComplex.flipBit_self, SquareComplex.flipBit_apply_ne _ hne.symm]
              cases hx2 : x (dir e₂) <;> cases he12 : e₁.1.1 (dir e₂) <;>
                simp [hx2, he12] at bx2 ⊢
            · rw [SquareComplex.flipBit_apply_ne _ hm2]
              by_cases hm1 : m = dir e₁
              · rw [hm1, SquareComplex.flipBit_self]
                cases hx1 : x (dir e₁) <;> cases he11 : e₁.1.1 (dir e₁) <;>
                  simp [hx1, he11] at bx1 ⊢
              · rw [SquareComplex.flipBit_apply_ne _ hm1]; exact hrest m hm1 hm2
      have hdim : X.cubeDim σ = 2 := by
        rw [cubeDim_of_mem hσ]
        have h13 : e₁.1.1 ≠ e₃.1.1 := fun h ↦ by
          have := congrFun (h ▸ h_e3) (dir e₁)
          rw [SquareComplex.flipBit_apply_ne _ hne, SquareComplex.flipBit_self] at this
          cases e₁.1.1 (dir e₁) <;> simp at this
        have h24 : e₂.1.1 ≠ e₄.1.1 := fun h ↦ by
          have h' : e₂.1.1 = e₄.1.1 := h
          rw [h_e2, h_e4] at h'
          have := congrFun h' (dir e₁)
          rw [SquareComplex.flipBit_self, SquareComplex.flipBit_apply_ne _ hne] at this
          cases e₁.1.1 (dir e₁) <;> simp at this
        have h12' : e₁.1.1 ≠ e₂.1.1 := h12 ▸ e₁.2.ne
        have h14' : e₁.1.1 ≠ e₄.1.1 := h41 ▸ e₄.2.ne.symm
        have h23' : e₂.1.1 ≠ e₃.1.1 := h23 ▸ e₂.2.ne
        have h34' : e₃.1.1 ≠ e₄.1.1 := h34 ▸ e₃.2.ne
        have hcard4 : σ.card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [h12', h13, h14']),
            Finset.card_insert_of_notMem (by simp [h23', h24]),
            Finset.card_pair h34']
        rw [hcard4]; decide
      exact ⟨h12, h23, h34, h41, σ, hσ, hdim, by simp [σ]⟩

/-- The full `d`-dimensional hypercube `Q_d` as an `AbstractCubeComplex (Fin d → Bool)`. -/
abbrev hypercubeCubeComplex (d : ℕ) : AbstractCubeComplex (Fin d → Bool) :=
  boundedHypercubeComplex d d

/-- Non-vacuity `[Nontrivial]` positive witness: for any `d ≥ 2`, `hypercubeCubeComplex d` has a
`CAT(0)` square complex, is locally `5`-large, and has a flag-no-square Osajda thickening on a
nontrivial vertex type. -/
theorem osajdaThickening_isFlagNoSquare_hypercubeCubeComplex (d : ℕ) (hd : 2 ≤ d) :
    Nontrivial (Fin d → Bool) ∧ (hypercubeCubeComplex d).toSquareComplex.IsCATZero ∧
      (hypercubeCubeComplex d).IsLocallyFiveLarge ∧
      (hypercubeCubeComplex d).osajdaThickening.IsFlagNoSquare := by
  have hnt : Nontrivial (Fin d → Bool) := ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦
    Bool.false_ne_true (congrFun h ⟨0, by omega⟩)⟩
  have hcat := isCATZero_boundedHypercubeComplex d d hd
  have h5 : (hypercubeCubeComplex d).IsLocallyFiveLarge := isLocallyFiveLarge_iff.mpr fun v ↦ by
    have htop : (hypercubeCubeComplex d).vertexLink v = ⊤ := by
      ext S
      change S ∈ (hypercubeCubeComplex d).vertexLink v ↔ S ∈ (⊤ : AbstractSimplicialComplex _)
      rw [TauCeti.AbstractSimplicialComplex.mem_top_iff]
      refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, Finset.univ, ?_, Finset.mem_univ v,
        fun _ _ ↦ Finset.mem_univ _⟩⟩
      exact mem_boundedHypercubeComplex_iff.mpr ⟨⟨v, Finset.mem_univ v⟩, fun _ ↦ none,
        by simp, by ext x; simp⟩
    rw [htop]
    exact AbstractSimplicialComplex.isFlagNoSquare_top
  exact ⟨hnt, hcat, h5, osajdaThickening_isFlagNoSquare_of_isCATZero hcat h5⟩

/-- Sharpness counterexample: the `2`-skeleton `skeletonTwoCubeFour` of the `4`-cube `Q_4`. -/
abbrev skeletonTwoCubeFour : AbstractCubeComplex (Fin 4 → Bool) :=
  boundedHypercubeComplex 4 2

/-- **Sharpness witness for local `5`-largeness under `CAT(0)`**: `skeletonTwoCubeFour`
satisfies `toSquareComplex.IsCATZero` on a nontrivial vertex type, yet its Osajda thickening fails
both `IsFlag` and `oneSkeleton.HasChordalFourCycles` (showing `X.IsLocallyFiveLarge` cannot be
omitted). -/
theorem skeletonTwoCubeFour_isCATZero_not_isFlagNoSquare :
    Nontrivial (Fin 4 → Bool) ∧ skeletonTwoCubeFour.toSquareComplex.IsCATZero ∧
      ¬ skeletonTwoCubeFour.osajdaThickening.IsFlag ∧
      ¬ skeletonTwoCubeFour.osajdaThickening.oneSkeleton.HasChordalFourCycles := by
  have hnt : Nontrivial (Fin 4 → Bool) := ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦
    Bool.false_ne_true (congrFun h 0)⟩
  have hcat := isCATZero_boundedHypercubeComplex 4 2 le_rfl
  have hpair_diff : ∀ u v : Fin 4 → Bool,
      (Finset.univ.filter fun i ↦ u i ≠ v i).card ≤ 2 →
      skeletonTwoCubeFour.cubicalAdj u v := fun u v hle ↦ by
    refine ⟨{ x : Fin 4 → Bool | ∀ i, u i = v i → x i = u i }.toFinset, ?_, ?_, ?_⟩
    · refine mem_boundedHypercubeComplex_iff.mpr ⟨⟨u, by simp⟩,
        fun i ↦ if u i = v i then some (u i) else none, ?_, ?_⟩
      · have heq : (Finset.univ.filter fun i : Fin 4 ↦
            (if u i = v i then some (u i) else none) = none) =
            Finset.univ.filter fun i ↦ u i ≠ v i := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : u i = v i <;> simp [h]
        rwa [heq]
      · ext x
        simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_coe]
        exact ⟨fun hx i b hb ↦ by
            split_ifs at hb with h
            · rw [Option.mem_def, Option.some.injEq] at hb; exact hb ▸ hx i h
            · simp at hb,
          fun hx i hi ↦ hx i (u i) (by simp [hi])⟩
    · simp
    · simp only [Set.mem_toFinset, Set.mem_ofPred_eq]; exact fun i hi ↦ hi.symm
  have hnot_flag : ¬ skeletonTwoCubeFour.osajdaThickening.IsFlag := by
    intro hflag
    let e0 : Fin 4 → Bool := fun _ ↦ false
    let e1 : Fin 4 → Bool := fun i ↦ decide (i = 0)
    let e2 : Fin 4 → Bool := fun i ↦ decide (i = 1)
    let e3 : Fin 4 → Bool := fun i ↦ decide (i = 2)
    let e4 : Fin 4 → Bool := fun i ↦ decide (i = 3)
    let S : Finset (Fin 4 → Bool) := {e0, e1, e2, e3, e4}
    have hS_mem : S ∈ skeletonTwoCubeFour.osajdaThickening := by
      refine AbstractSimplicialComplex.isFlag_iff.mp hflag (Finset.insert_nonempty _ _)
        fun τ hτ hτc ↦ ?_
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hτc
      have ha := hτ (Finset.mem_insert_self a {b})
      have hb := hτ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hcard_le : ∀ x ∈ S, ∀ y ∈ S, (Finset.univ.filter fun i ↦ x i ≠ y i).card ≤ 2 := by
        intro x hx y hy
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
      obtain ⟨σ, hσ, haσ, hbσ⟩ := hpair_diff a b (hcard_le a ha b hb)
      exact mem_osajdaThickening_iff.mpr ⟨Finset.insert_nonempty _ _, σ, hσ,
        Finset.insert_subset_iff.mpr ⟨haσ, Finset.singleton_subset_iff.mpr hbσ⟩⟩
    obtain ⟨_, σ, hσ, hSσ⟩ := mem_osajdaThickening_iff.mp hS_mem
    obtain ⟨_, f, hf_card, hf_set⟩ := mem_boundedHypercubeComplex_iff.mp hσ
    have hpow := card_subcube_pattern_fin σ f hf_set
    have hle4 : σ.card ≤ 4 := by
      rw [hpow]; exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hf_card).trans (by decide)
    have h5 : S.card = 5 := by decide
    have := (h5 ▸ Finset.card_le_card hSσ).trans hle4
    omega
  have hnot_ch : ¬ skeletonTwoCubeFour.osajdaThickening.oneSkeleton.HasChordalFourCycles := by
    intro hch
    let v0 : Fin 4 → Bool := fun _ ↦ false
    let v1 : Fin 4 → Bool := fun i ↦ decide (i.1 < 2)
    let v2 : Fin 4 → Bool := fun _ ↦ true
    let v3 : Fin 4 → Bool := fun i ↦ decide (2 ≤ i.1)
    have hdiag := hch (v₀ := v0) (v₁ := v1) (v₂ := v2) (v₃ := v3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (oneSkeleton_osajdaThickening_adj_iff.mpr ⟨by decide, hpair_diff v0 v1 (by decide)⟩)
      (oneSkeleton_osajdaThickening_adj_iff.mpr ⟨by decide, hpair_diff v1 v2 (by decide)⟩)
      (oneSkeleton_osajdaThickening_adj_iff.mpr ⟨by decide, hpair_diff v2 v3 (by decide)⟩)
      (oneSkeleton_osajdaThickening_adj_iff.mpr ⟨by decide, hpair_diff v3 v0 (by decide)⟩)
    have hno : ∀ u v : Fin 4 → Bool, (∀ i, u i ≠ v i) → ¬ skeletonTwoCubeFour.cubicalAdj u v := by
      rintro u v hall ⟨σ, hσ, hu, hv⟩
      obtain ⟨_, f, hf_card, hf_set⟩ := mem_boundedHypercubeComplex_iff.mp hσ
      have hnone : ∀ i : Fin 4, f i = none := fun i ↦ by
        by_contra hfn
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hfn
        have hu' : u ∈ (σ : Set (Fin 4 → Bool)) := hu
        have hv' : v ∈ (σ : Set (Fin 4 → Bool)) := hv
        rw [hf_set] at hu' hv'
        exact hall i ((hu' i b hb).trans (hv' i b hb).symm)
      have hc4 : (Finset.univ.filter fun i : Fin 4 ↦ f i = none).card = 4 := by simp [hnone]
      omega
    rcases hdiag with h02 | h13
    · exact hno v0 v2 (by decide) (oneSkeleton_osajdaThickening_adj_iff.mp h02).2
    · exact hno v1 v3 (by decide) (oneSkeleton_osajdaThickening_adj_iff.mp h13).2
  exact ⟨hnt, hcat, hnot_flag, hnot_ch⟩

end Witnesses

end AbstractCubeComplex
