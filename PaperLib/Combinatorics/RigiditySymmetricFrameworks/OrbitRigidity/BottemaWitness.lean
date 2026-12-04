module

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.OrbitRigidity.Eigenblock
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.SparsityMatroid

/-!
# Planar $C_2$-Symmetric Bottema--Bricard $K_{3, 3}$ Mechanism and Diamond Separation

Under half-turn symmetry $\mathbb{Z}^\times$ acting via `antipodalRep`, the complete bipartite graph
$K_{3, 3}$ (`bipartiteK33` on $\mathbb{Z}^\times \times \mathrm{Fin}\,3$) is a Laman graph whose
symmetric and anti-symmetric (`signIntUnitsChar`) blocks have dimensions $(6, 6, 1)$ (on affinely
spanning placements) and $(6, 3, 2)$, forcing a nontrivial anti-symmetric infinitesimal flex on
every equivariant placement (instantiated on the affinely spanning `bottemaK33Config`), whereas
`diamondSimpleGraph` on `centeredSquareConfig` is Laman and both globally and symmetrically
infinitesimally rigid.

## Main declarations

* `EuclideanGeometry.signIntUnitsChar`, `EuclideanGeometry.bipartiteK33`,
  `EuclideanGeometry.isLamanGraph_bipartiteK33`,
  `EuclideanGeometry.finrank_invariants_velocityRep_bipartite`,
  `EuclideanGeometry.finrank_invariants_symEdgeRep_bipartiteK33`,
  `EuclideanGeometry.finrank_trivialFlex_inf_invariants_bipartite`,
  `EuclideanGeometry.finrank_chiVelocitySubmodule_bipartite`,
  `EuclideanGeometry.finrank_eigenspace_neg_one_symEdgeRep_bipartiteK33`,
  `EuclideanGeometry.finrank_trivialFlex_inf_chiVelocity_bipartite`,
  `EuclideanGeometry.exists_nontrivial_antisymmetric_flex_bipartiteK33`,
  `EuclideanGeometry.not_isInfinitesimallyRigid_bipartiteK33`,
  `EuclideanGeometry.bottemaK33Config`, `EuclideanGeometry.diamondSimpleGraph`,
  `EuclideanGeometry.isLamanGraph_diamondSimpleGraph`,
  `EuclideanGeometry.isInfinitesimallyRigid_diamondSimpleGraph_centeredSquareConfig`,
  `EuclideanGeometry.isSymmetricallyRigid_diamondSimpleGraph_centeredSquareConfig`.
-/

@[expose] public section

open Set
open scoped EuclideanGeometry InnerProductSpace Sym2

namespace EuclideanGeometry

section BottemaAndDiamond

open scoped LeftSheetAction

private lemma finrank_eigenspace_add_neg_one {W : Type*} [AddCommGroup W] [Module ℝ W]
    [Module.Finite ℝ W] (T : Module.End ℝ W) (hT : T * T = 1) :
    Module.finrank ℝ (Module.End.eigenspace T 1) +
      Module.finrank ℝ (Module.End.eigenspace T (-1)) = Module.finrank ℝ W := by
  have hdisj : Disjoint (Module.End.eigenspace T 1) (Module.End.eigenspace T (-1)) := by
    rw [Submodule.disjoint_def]; intro x hx1 hxm1
    rw [Module.End.mem_eigenspace_iff, one_smul] at hx1
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hxm1
    have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rw 1 [← hx1]; rw [hxm1, neg_add_cancel]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hsup : Module.End.eigenspace T 1 ⊔ Module.End.eigenspace T (-1) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hTx : T (T x) = x := by change (T * T) x = x; rw [hT, one_apply_eq_self]
    have hp : (2⁻¹ : ℝ) • (x + T x) ∈ Module.End.eigenspace T 1 := by
      rw [Module.End.mem_eigenspace_iff, one_smul, map_smul, map_add, hTx, add_comm]
    have hm : (2⁻¹ : ℝ) • (x - T x) ∈ Module.End.eigenspace T (-1) := by
      rw [Module.End.mem_eigenspace_iff, neg_one_smul, map_smul, map_sub, hTx, ← smul_neg, neg_sub]
    have hsum : x = (2⁻¹ : ℝ) • (x + T x) + (2⁻¹ : ℝ) • (x - T x) := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]; norm_num
    rw [hsum]; exact Submodule.add_mem_sup hp hm
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq
    (Module.End.eigenspace T 1) (Module.End.eigenspace T (-1))
  rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero] at hfin; exact hfin.symm

/-- Non-trivial real involutive sign character $\chi \colon \mathbb{Z}^\times \to \mathbb{R}^\times$
sending $1 \mapsto 1$ and $-1 \mapsto -1$. -/
def signIntUnitsChar : ℤˣ →* ℝˣ where
  toFun s := Units.map (Int.castRingHom ℝ).toMonoidHom s
  map_one' := map_one _
  map_mul' := map_mul _

/-- Definitional unfolding of `EuclideanGeometry.signIntUnitsChar`. -/
theorem signIntUnitsChar_def (s : ℤˣ) :
    signIntUnitsChar s = Units.map (Int.castRingHom ℝ).toMonoidHom s := rfl

/-- Real coercion of `EuclideanGeometry.signIntUnitsChar` agrees with the integer cast of `s`. -/
@[simp, grind =]
theorem coe_signIntUnitsChar (s : ℤˣ) : (signIntUnitsChar s : ℝ) = ((s : ℤ) : ℝ) := rfl

/-- `signIntUnitsChar` is a real involutive character ($\chi(s)^2 = 1$). -/
theorem sq_signIntUnitsChar (s : ℤˣ) : (signIntUnitsChar s : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

/-- Complete bipartite simple graph $K_{3, 3}$ on $\mathbb{Z}^\times \times \mathrm{Fin}\,3$. -/
def bipartiteK33 : SimpleGraph (ℤˣ × Fin 3) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Definitional unfolding of adjacency in `EuclideanGeometry.bipartiteK33`. -/
theorem bipartiteK33_adj_def (u v : ℤˣ × Fin 3) : bipartiteK33.Adj u v = (u.1 ≠ v.1) := rfl

/-- Two vertices of `bipartiteK33` are adjacent if and only if their $\mathbb{Z}^\times$-parts
differ. -/
@[simp, grind =]
theorem bipartiteK33_adj (u v : ℤˣ × Fin 3) : bipartiteK33.Adj u v ↔ u.1 ≠ v.1 := Iff.rfl

/-- Decidable adjacency on `bipartiteK33`. -/
instance instDecidableRelBipartiteK33Adj : DecidableRel bipartiteK33.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ≠ _))

/-- Left multiplication by $\mathbb{Z}^\times$ acts by graph automorphisms on `bipartiteK33`. -/
theorem isGraphSymmetry_bipartiteK33 : IsGraphSymmetry ℤˣ bipartiteK33 := fun _ _ _ huv h ↦
  huv (mul_left_cancel h)

private lemma simpleGraph_laman_of_finset {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (htight : H.edgeFinset.card + 3 = 2 * Fintype.card α)
    (hsparse : ∀ U : Finset α, 2 ≤ U.card →
      (H.edgeFinset.filter (fun q ↦ ∀ z ∈ q, z ∈ U)).card + 3 ≤ 2 * U.card) :
    (Graph.ofSimpleGraph H).IsLamanGraph := by
  have hV : (Graph.ofSimpleGraph H).vertexSet.ncard = Fintype.card α := by
    change (Set.univ : Set α).ncard = Fintype.card α
    rw [← Finset.coe_univ, Set.ncard_coe_finset, Finset.card_univ]
  have hE : (Graph.ofSimpleGraph H).edgeSet.ncard = H.edgeFinset.card := by
    change H.edgeSet.ncard = H.edgeFinset.card
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [Graph.isLamanGraph_iff, Graph.isKLTight_iff, Graph.isKLSparse_iff, Graph.isKLSparseSet_iff]
  refine ⟨⟨Set.toFinite _, Subset.rfl, Set.toFinite _, fun F' hF'E ⟨e₀, he₀⟩ ↦ ?_⟩, by omega⟩
  let Wfin := (Set.toFinite ((Graph.ofSimpleGraph H).edgeVertexSpan F')).toFinset
  obtain ⟨x₀, y₀, hxy₀⟩ := (Graph.ofSimpleGraph H).exists_isLink_of_mem_edgeSet (hF'E he₀)
  have hx₀W : x₀ ∈ Wfin := (Set.Finite.mem_toFinset _).mpr
    (Graph.mem_edgeVertexSpan_iff.mpr ⟨hxy₀.left_mem, e₀, he₀, hxy₀.inc_left⟩)
  have hy₀W : y₀ ∈ Wfin := (Set.Finite.mem_toFinset _).mpr
    (Graph.mem_edgeVertexSpan_iff.mpr ⟨hxy₀.right_mem, e₀, he₀, hxy₀.inc_right⟩)
  have hne₀ : x₀ ≠ y₀ := by
    rw [Graph.ofSimpleGraph_isLink] at hxy₀
    have hmem := hxy₀.2; rw [hxy₀.1, SimpleGraph.mem_edgeSet] at hmem; exact H.ne_of_adj hmem
  have hW2 : 2 ≤ Wfin.card := Finset.one_lt_card.mpr ⟨x₀, hx₀W, y₀, hy₀W, hne₀⟩
  have hsub : F' ⊆ ↑(H.edgeFinset.filter (fun q ↦ ∀ z ∈ q, z ∈ Wfin)) := fun e he ↦ by
    obtain ⟨x, y, hxy⟩ := (Graph.ofSimpleGraph H).exists_isLink_of_mem_edgeSet (hF'E he)
    have hxW : x ∈ Wfin := (Set.Finite.mem_toFinset _).mpr
      (Graph.mem_edgeVertexSpan_iff.mpr ⟨hxy.left_mem, e, he, hxy.inc_left⟩)
    have hyW : y ∈ Wfin := (Set.Finite.mem_toFinset _).mpr
      (Graph.mem_edgeVertexSpan_iff.mpr ⟨hxy.right_mem, e, he, hxy.inc_right⟩)
    rw [Graph.ofSimpleGraph_isLink] at hxy; rcases hxy with ⟨rfl, hadj⟩
    rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨hadj, fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
  have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _)
  have hWcard : ((Graph.ofSimpleGraph H).edgeVertexSpan F').ncard = Wfin.card :=
    Set.ncard_eq_toFinset_card _ _
  have hsp := hsparse Wfin hW2
  omega

/-- **Laman property of $K_{3, 3}$** ($6$ vertices, $9 = 2 \cdot 6 - 3$ edges). -/
theorem isLamanGraph_bipartiteK33 : (Graph.ofSimpleGraph bipartiteK33).IsLamanGraph :=
  simpleGraph_laman_of_finset bipartiteK33 (by decide) (by decide)

private lemma hadj_one_neg_one (i j : Fin 3) :
    bipartiteK33.Adj ((1 : ℤˣ), i) ((-1 : ℤˣ), j) := by change (1 : ℤˣ) ≠ -1; decide

/-- The $C_2$-symmetric velocity submodule $((\mathbb{R}^2)^6)^{\mathbb{Z}^\times}$ on
$\mathbb{Z}^\times \times \mathrm{Fin}\,3$ has dimension $6$. -/
theorem finrank_invariants_velocityRep_bipartite :
    Module.finrank ℝ
      (velocityRep (ℤˣ × Fin 3) (antipodalRep (EuclideanSpace ℝ (Fin 2)))).invariants = 6 := by
  have hfin :=
    (chiVelocityLinearEquiv (antipodalRep (EuclideanSpace ℝ (Fin 2))) 1 (Fin 3)).finrank_eq
  rw [← chiVelocitySubmodule_one_eq_invariants, hfin,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, finrank_euclideanSpace_fin]

/-- The anti-symmetric velocity submodule $\mathcal{U}_\chi$ ($\chi(-1) = -1$) on
$\mathbb{Z}^\times \times \mathrm{Fin}\,3$ has dimension $6$. -/
theorem finrank_chiVelocitySubmodule_bipartite :
    Module.finrank ℝ
      (chiVelocitySubmodule (antipodalRep (EuclideanSpace ℝ (Fin 2))) signIntUnitsChar (Fin 3)) =
        6 := by
  have hfin :=
    (chiVelocityLinearEquiv (antipodalRep (EuclideanSpace ℝ (Fin 2))) signIntUnitsChar
      (Fin 3)).finrank_eq
  rw [hfin, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, finrank_euclideanSpace_fin]

private lemma fin3_eq_zero_or_one_or_two (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-- In `symEdgeStrainSubmodule bipartiteK33`, the anti-symmetric $(-1)$-eigenspace of half-turn
symmetry has dimension $3$. -/
theorem finrank_eigenspace_neg_one_symEdgeRep_bipartiteK33 :
    Module.finrank ℝ
      (Module.End.eigenspace (symEdgeRep isGraphSymmetry_bipartiteK33 (-1 : ℤˣ)) (-1 : ℝ)) = 3 := by
  let proj :
      ↥(Module.End.eigenspace (symEdgeRep isGraphSymmetry_bipartiteK33 (-1 : ℤˣ)) (-1 : ℝ)) →ₗ[ℝ]
      ((ℝ × ℝ) × ℝ) :=
    { toFun := fun ω ↦
        ((ω.1.1 ⟨(((1 : ℤˣ), 0), ((-1 : ℤˣ), 1)), hadj_one_neg_one 0 1⟩,
          ω.1.1 ⟨(((1 : ℤˣ), 0), ((-1 : ℤˣ), 2)), hadj_one_neg_one 0 2⟩),
          ω.1.1 ⟨(((1 : ℤˣ), 1), ((-1 : ℤˣ), 2)), hadj_one_neg_one 1 2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hproj_bij : Function.Bijective proj := by
    refine ⟨?_, fun ⟨⟨a01, a02⟩, a12⟩ ↦ ?_⟩
    · intro x y hxy
      have h0 : proj (x - y) = 0 := (proj.map_sub x y).trans (sub_eq_zero.mpr hxy)
      suffices hz : x - y = 0 from sub_eq_zero.mp hz
      generalize x - y = z at h0 ⊢; rcases z with ⟨⟨ω, hsym⟩, heig⟩
      rw [Module.End.mem_eigenspace_iff, neg_one_smul] at heig
      have hneg : ∀ e, ω ⟨((-1 : ℤˣ)⁻¹ • e.1.1, (-1 : ℤˣ)⁻¹ • e.1.2),
          isGraphSymmetry_bipartiteK33 (-1 : ℤˣ)⁻¹ e.2⟩ = -ω e :=
        fun e ↦ congr_fun (congrArg Subtype.val heig) e
      have h01 : ω ⟨(((1 : ℤˣ), 0), ((-1 : ℤˣ), 1)), hadj_one_neg_one 0 1⟩ = 0 :=
        congrArg (fun p ↦ p.1.1) h0
      have h02 : ω ⟨(((1 : ℤˣ), 0), ((-1 : ℤˣ), 2)), hadj_one_neg_one 0 2⟩ = 0 :=
        congrArg (fun p ↦ p.1.2) h0
      have h12 : ω ⟨(((1 : ℤˣ), 1), ((-1 : ℤˣ), 2)), hadj_one_neg_one 1 2⟩ = 0 :=
        congrArg Prod.snd h0
      have hrel : ∀ i j : Fin 3,
          ω ⟨(((1 : ℤˣ), j), ((-1 : ℤˣ), i)), hadj_one_neg_one j i⟩ =
            -ω ⟨(((1 : ℤˣ), i), ((-1 : ℤˣ), j)), hadj_one_neg_one i j⟩ := fun i j ↦ by
        have hstep := hneg ⟨(((1 : ℤˣ), i), ((-1 : ℤˣ), j)), hadj_one_neg_one i j⟩
        have hsym_ji := hsym ((-1 : ℤˣ), i) ((1 : ℤˣ), j) (hadj_one_neg_one j i).symm
        have hsmul : ((-1 : ℤˣ)⁻¹ • ((1 : ℤˣ), i), (-1 : ℤˣ)⁻¹ • ((-1 : ℤˣ), j)) =
            (((-1 : ℤˣ), i), ((1 : ℤˣ), j)) := by
          ext <;> simp [LeftSheetAction.smul_leftSheet]
        have heq_sub : (⟨((-1 : ℤˣ)⁻¹ • ((1 : ℤˣ), i), (-1 : ℤˣ)⁻¹ • ((-1 : ℤˣ), j)),
            isGraphSymmetry_bipartiteK33 (-1 : ℤˣ)⁻¹ (hadj_one_neg_one i j)⟩ :
            {e : (ℤˣ × Fin 3) × (ℤˣ × Fin 3) // bipartiteK33.Adj e.1 e.2}) =
            ⟨(((-1 : ℤˣ), i), ((1 : ℤˣ), j)), (hadj_one_neg_one j i).symm⟩ := Subtype.ext hsmul
        rw [heq_sub, ← hsym_ji] at hstep; exact hstep
      have h_on_one : ∀ i j : Fin 3,
          ω ⟨(((1 : ℤˣ), i), ((-1 : ℤˣ), j)), hadj_one_neg_one i j⟩ = 0 := fun i j ↦ by
        rcases fin3_eq_zero_or_one_or_two i with rfl | rfl | rfl <;>
          rcases fin3_eq_zero_or_one_or_two j with rfl | rfl | rfl
        · linarith [hrel 0 0]
        · exact h01
        · exact h02
        · linarith [hrel 0 1, h01]
        · linarith [hrel 1 1]
        · exact h12
        · linarith [hrel 0 2, h02]
        · linarith [hrel 1 2, h12]
        · linarith [hrel 2 2]
      ext ⟨⟨⟨s₁, i⟩, ⟨s₂, j⟩⟩, hadj⟩
      change ω ⟨((s₁, i), (s₂, j)), hadj⟩ = 0
      rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
        rcases Int.units_eq_one_or s₂ with rfl | rfl
      · exact False.elim (hadj rfl)
      · exact h_on_one i j
      · rw [hsym (1, j) (-1, i) (hadj_one_neg_one j i)]; exact h_on_one j i
      · exact False.elim (hadj rfl)
    · let raw : Fin 3 → Fin 3 → ℝ := fun i j ↦
        if i = 0 ∧ j = 1 then a01 else if i = 1 ∧ j = 0 then -a01
        else if i = 0 ∧ j = 2 then a02 else if i = 2 ∧ j = 0 then -a02
        else if i = 1 ∧ j = 2 then a12 else if i = 2 ∧ j = 1 then -a12 else 0
      have hraw_antisym : ∀ i j : Fin 3, raw j i = -raw i j := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [raw]
      let ω : {e : (ℤˣ × Fin 3) × (ℤˣ × Fin 3) // bipartiteK33.Adj e.1 e.2} → ℝ :=
        fun e ↦ if e.1.1.1 = 1 then raw e.1.1.2 e.1.2.2 else raw e.1.2.2 e.1.1.2
      have hsym : ω ∈ symEdgeStrainSubmodule bipartiteK33 := by
        rintro ⟨s₁, i⟩ ⟨s₂, j⟩ hadj
        rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
          rcases Int.units_eq_one_or s₂ with rfl | rfl
        · exact False.elim (hadj rfl)
        · simp [ω]
        · simp [ω]
        · exact False.elim (hadj rfl)
      have heig : ⟨ω, hsym⟩ ∈
          Module.End.eigenspace (symEdgeRep isGraphSymmetry_bipartiteK33 (-1 : ℤˣ)) (-1 : ℝ) := by
        rw [Module.End.mem_eigenspace_iff, neg_one_smul]; ext ⟨⟨⟨s₁, i⟩, ⟨s₂, j⟩⟩, hadj⟩
        change ω ⟨((-1 : ℤˣ)⁻¹ • (s₁, i), (-1 : ℤˣ)⁻¹ • (s₂, j)), _⟩ = -ω ⟨((s₁, i), (s₂, j)), hadj⟩
        rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
          rcases Int.units_eq_one_or s₂ with rfl | rfl
        · exact False.elim (hadj rfl)
        · simp [ω, LeftSheetAction.smul_leftSheet, hraw_antisym i j]
        · have hm1 : (-1 : ℤˣ) ≠ 1 := by decide
          simp [ω, LeftSheetAction.smul_leftSheet, hm1, hraw_antisym j i]
        · exact False.elim (hadj rfl)
      exact ⟨⟨⟨ω, hsym⟩, heig⟩, by simp [proj, ω, raw]⟩
  rw [(LinearEquiv.ofBijective proj hproj_bij).finrank_eq, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self]

/-- The $C_2$-symmetric edge-strain submodule $(\mathbb{R}^{E(K_{3, 3})}_{\mathrm{sym}})^{C_2}$ has
dimension $6$. -/
theorem finrank_invariants_symEdgeRep_bipartiteK33 :
    Module.finrank ℝ (symEdgeRep isGraphSymmetry_bipartiteK33).invariants = 6 := by
  have heq : (symEdgeRep isGraphSymmetry_bipartiteK33).invariants =
      Module.End.eigenspace (symEdgeRep isGraphSymmetry_bipartiteK33 (-1 : ℤˣ)) 1 := by
    ext ω; rw [Representation.mem_invariants, Module.End.mem_eigenspace_iff, one_smul]
    exact ⟨fun h ↦ h (-1 : ℤˣ), fun h γ ↦ by
      rcases Int.units_eq_one_or γ with rfl | rfl <;> simp [h]⟩
  have hinv : symEdgeRep isGraphSymmetry_bipartiteK33 (-1 : ℤˣ) *
      symEdgeRep isGraphSymmetry_bipartiteK33 (-1 : ℤˣ) = 1 := by
    rw [← map_mul]; have hm : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := by decide
    rw [hm, map_one]
  have hsum := finrank_eigenspace_add_neg_one (symEdgeRep isGraphSymmetry_bipartiteK33 (-1 : ℤˣ))
    hinv
  have htot : Module.finrank ℝ (symEdgeStrainSubmodule bipartiteK33) = 9 := by
    rw [finrank_symEdgeStrainSubmodule, Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset,
      Set.ncard_coe_finset]; decide
  rw [heq]; rw [finrank_eigenspace_neg_one_symEdgeRep_bipartiteK33, htot] at hsum; omega

/-- For any $\mathbb{Z}^\times$-equivariant placement $p \colon \mathbb{Z}^\times \times
\mathrm{Fin}\,3 \to \mathbb{R}^2$, the anti-symmetric trivial motion subspace $T_p \cap
\mathcal{U}_\chi$ consists purely of constant translation fields and has dimension $2$. -/
theorem finrank_trivialFlex_inf_chiVelocity_bipartite
    {p : ℤˣ × Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hp_eq : IsEquivariantConfig (antipodalRep (EuclideanSpace ℝ (Fin 2))) p) :
    Module.finrank ℝ
      ↥(trivialFlexSubmodule p ⊓
        chiVelocitySubmodule (antipodalRep (EuclideanSpace ℝ (Fin 2))) signIntUnitsChar (Fin 3)) =
      2 := by
  let eqv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ]
      ↥(trivialFlexSubmodule p ⊓
        chiVelocitySubmodule (antipodalRep (EuclideanSpace ℝ (Fin 2))) signIntUnitsChar (Fin 3)) :=
    { toFun := fun b ↦ ⟨fun _ ↦ b, ⟨⟨fun _ ↦ b, fun _ _ ↦ by simp, rfl⟩, fun g _ ↦ by
        rcases Int.units_eq_one_or g with rfl | rfl <;> simp [antipodalRep_apply]⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun u ↦ u.1 (1, 0)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨u, hu_triv, hu_chi⟩ ↦ Subtype.ext <| by
        obtain ⟨v, hv, rfl⟩ := hu_triv
        obtain ⟨A, _, b, hAb⟩ := isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp hv
        have hp_neg : ∀ i : Fin 3, p (-1, i) = -p (1, i) := fun i ↦ by
          simpa [antipodalRep_apply] using hp_eq (-1 : ℤˣ) (1, i)
        have hA_zero_on_one : ∀ i : Fin 3, A (p (1, i)) = 0 := fun i ↦ by
          have hi := hu_chi (-1 : ℤˣ) i
          simp only [coe_signIntUnitsChar, Units.val_neg, Units.val_one, Int.cast_neg,
            Int.cast_one, antipodalRep_apply, smul_smul, neg_mul_neg, one_mul, one_smul,
            restrictToConfig_apply, hp_neg i, hAb, map_neg] at hi
          ext k; have hk := congrArg (· k) hi
          simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply] at hk ⊢; linarith
        have hA_zero_on_range : ∀ s : ℤˣ × Fin 3, A (p s) = 0 := fun ⟨s, i⟩ ↦ by
          rcases Int.units_eq_one_or s with rfl | rfl
          · exact hA_zero_on_one i
          · rw [hp_neg i, map_neg, hA_zero_on_one i, neg_zero]
        ext s k; simp [restrictToConfig_apply, hAb, hA_zero_on_range s, hA_zero_on_one 0] }
  rw [← eqv.finrank_eq, finrank_euclideanSpace_fin]

/-- For any affinely spanning $\mathbb{Z}^\times$-equivariant placement $p \colon \mathbb{Z}^\times
\times \mathrm{Fin}\,3 \to \mathbb{R}^2$, the $C_2$-symmetric trivial motion subspace $T_p^{C_2}$
has dimension $1$. -/
theorem finrank_trivialFlex_inf_invariants_bipartite
    {p : ℤˣ × Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hp_eq : IsEquivariantConfig (antipodalRep (EuclideanSpace ℝ (Fin 2))) p)
    (hp_span : affineSpan ℝ (Set.range p) = ⊤) :
    Module.finrank ℝ
      ↥(trivialFlexSubmodule p ⊓
        (velocityRep (ℤˣ × Fin 3) (antipodalRep (EuclideanSpace ℝ (Fin 2)))).invariants) = 1 := by
  have hdisj : Disjoint
      (trivialFlexSubmodule p ⊓
        (velocityRep (ℤˣ × Fin 3) (antipodalRep (EuclideanSpace ℝ (Fin 2)))).invariants)
      (trivialFlexSubmodule p ⊓
        chiVelocitySubmodule (antipodalRep (EuclideanSpace ℝ (Fin 2)))
          signIntUnitsChar (Fin 3)) := by
    rw [Submodule.disjoint_def]; intro u ⟨_, hu_inv⟩ ⟨_, hu_chi⟩
    have hinv := (mem_velocityRep_invariants_iff _).mp hu_inv (-1 : ℤˣ)
    ext ⟨s, i⟩ k; have h1 := hinv (1, i); have h2 := hu_chi (-1 : ℤˣ) i
    simp only [LeftSheetAction.smul_leftSheet, mul_one, antipodalRep_apply, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul, coe_signIntUnitsChar, smul_neg,
      neg_neg] at h1 h2
    have hu1 : (u (1, i)) k = 0 := by
      have hk1 := congrArg (· k) h1; have hk2 := congrArg (· k) h2
      simp only [PiLp.neg_apply] at hk1; linarith
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact hu1
    · rw [h2]; exact hu1
  have hsup :
      (trivialFlexSubmodule p ⊓
        (velocityRep (ℤˣ × Fin 3) (antipodalRep (EuclideanSpace ℝ (Fin 2)))).invariants) ⊔
      (trivialFlexSubmodule p ⊓
        chiVelocitySubmodule (antipodalRep (EuclideanSpace ℝ (Fin 2))) signIntUnitsChar (Fin 3)) =
      trivialFlexSubmodule p := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun u hu ↦ ?_
    let T := velocityRep (ℤˣ × Fin 3) (antipodalRep (EuclideanSpace ℝ (Fin 2))) (-1 : ℤˣ)
    have hTu := velocityRep_mem_trivialFlexSubmodule (isOrthogonalRepresentation_antipodalRep _)
      hp_eq (-1 : ℤˣ) hu
    have hT2 : T (T u) = u := by
      have hm : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := by decide
      have hcomp := congrArg (fun f : Module.End ℝ _ ↦ f u)
        ((velocityRep (ℤˣ × Fin 3)
          (antipodalRep (EuclideanSpace ℝ (Fin 2)))).map_mul (-1) (-1)).symm
      simpa [hm] using hcomp
    have hp_mem : (2⁻¹ : ℝ) • (u + T u) ∈
        trivialFlexSubmodule p ⊓
          (velocityRep (ℤˣ × Fin 3) (antipodalRep (EuclideanSpace ℝ (Fin 2)))).invariants := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hu hTu), ?_⟩
      change (2⁻¹ : ℝ) • (u + T u) ∈
        (velocityRep (ℤˣ × Fin 3) (antipodalRep (EuclideanSpace ℝ (Fin 2)))).invariants
      rw [Representation.mem_invariants]; intro γ
      rcases Int.units_eq_one_or γ with rfl | rfl
      · simp
      · change T ((2⁻¹ : ℝ) • (u + T u)) = (2⁻¹ : ℝ) • (u + T u)
        rw [map_smul, map_add, hT2, add_comm]
    have hm_mem : (2⁻¹ : ℝ) • (u - T u) ∈
        trivialFlexSubmodule p ⊓
          chiVelocitySubmodule (antipodalRep (EuclideanSpace ℝ (Fin 2)))
            signIntUnitsChar (Fin 3) := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hu hTu), fun g i ↦ ?_⟩
      rcases Int.units_eq_one_or g with rfl | rfl
      · simp
      · have hT_minus : T ((2⁻¹ : ℝ) • (u - T u)) = -((2⁻¹ : ℝ) • (u - T u)) := by
          rw [map_smul, map_sub, hT2, ← smul_neg, neg_sub]
        have hval := congr_fun hT_minus (1, i)
        simp only [T, velocityRep_apply, antipodalRep_apply, inv_neg, inv_one,
          LeftSheetAction.smul_leftSheet, mul_one, Units.val_neg, Units.val_one, Int.cast_neg,
          Int.cast_one, neg_one_smul, Pi.neg_apply] at hval
        simp only [coe_signIntUnitsChar, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
          antipodalRep_apply, smul_smul, neg_mul_neg, one_mul, one_smul]
        exact neg_inj.mp hval
    have hsum : u = (2⁻¹ : ℝ) • (u + T u) + (2⁻¹ : ℝ) • (u - T u) := by
      ext s k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsum]; exact Submodule.add_mem_sup hp_mem hm_mem
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq
    (trivialFlexSubmodule p ⊓
      (velocityRep (ℤˣ × Fin 3) (antipodalRep (EuclideanSpace ℝ (Fin 2)))).invariants)
    (trivialFlexSubmodule p ⊓
      chiVelocitySubmodule (antipodalRep (EuclideanSpace ℝ (Fin 2))) signIntUnitsChar (Fin 3))
  have htriv3 : Module.finrank ℝ (trivialFlexSubmodule p) = 3 := by
    simpa using finrank_trivialFlexSubmodule_of_affineSpan_eq_top hp_span
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, htriv3,
    finrank_trivialFlex_inf_chiVelocity_bipartite hp_eq] at hfin
  omega

private noncomputable def pairStrainMap (q : EuclideanSpace ℝ (Fin 2)) (i j : Fin 3) :
    (Fin 3 → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ where
  toFun w := ⟪q, w i - w j⟫_ℝ
  map_add' w₁ w₂ := by
    have hsub : (w₁ i + w₂ i) - (w₁ j + w₂ j) = (w₁ i - w₁ j) + (w₂ i - w₂ j) := by abel
    simp only [Pi.add_apply]; rw [hsub, inner_add_right]
  map_smul' c w := by
    simp only [Pi.smul_apply, ← smul_sub, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]

private noncomputable def bottemaConstraint (p : ℤˣ × Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (Fin 3 → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
  ((pairStrainMap (p (1, 0) + p (1, 1)) 0 1).prod (pairStrainMap (p (1, 0) + p (1, 2)) 0 2)).prod
    (pairStrainMap (p (1, 1) + p (1, 2)) 1 2)

/-- **Bottema's $C_2$-symmetric $K_{3, 3}$ mechanism theorem.** Every
$(\mathbb{Z}^\times, \mathrm{antipodalRep})$-equivariant placement $p \colon \mathbb{Z}^\times
\times \mathrm{Fin}\,3 \to \mathbb{R}^2$ of $K_{3, 3}$ possesses a nontrivial anti-symmetric
infinitesimal flex $u \in \ker(R_{K_{3, 3}, p}) \cap \mathcal{U}_\chi \setminus T_p$. -/
theorem exists_nontrivial_antisymmetric_flex_bipartiteK33
    {p : ℤˣ × Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hp_eq : IsEquivariantConfig (antipodalRep (EuclideanSpace ℝ (Fin 2))) p) :
    ∃ u : ℤˣ × Fin 3 → EuclideanSpace ℝ (Fin 2),
      u ∈ infinitesimalFlexSubmodule bipartiteK33 p ∧
        u ∈ chiVelocitySubmodule (antipodalRep (EuclideanSpace ℝ (Fin 2)))
          signIntUnitsChar (Fin 3) ∧
        u ∉ trivialFlexSubmodule p := by
  have hrn := (bottemaConstraint p).finrank_range_add_finrank_ker
  have hdom : Module.finrank ℝ (Fin 3 → EuclideanSpace ℝ (Fin 2)) = 6 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, finrank_euclideanSpace_fin]
  have hcod : Module.finrank ℝ (LinearMap.range (bottemaConstraint p)) ≤ 3 :=
    (Submodule.finrank_le _).trans_eq
      (by rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self])
  have hker_ge : 3 ≤ Module.finrank ℝ (LinearMap.ker (bottemaConstraint p)) := by omega
  have hp_neg : ∀ i : Fin 3, p (-1, i) = -p (1, i) := fun i ↦ by
    simpa [antipodalRep_apply] using hp_eq (-1 : ℤˣ) (1, i)
  let liftAnti : ↥(LinearMap.ker (bottemaConstraint p)) →ₗ[ℝ]
      ↥(infinitesimalFlexSubmodule bipartiteK33 p ⊓
        chiVelocitySubmodule (antipodalRep (EuclideanSpace ℝ (Fin 2))) signIntUnitsChar (Fin 3)) :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨fun si ↦ w si.2, ⟨by
        have hw01 : ⟪p (1, 0) + p (1, 1), w 0 - w 1⟫_ℝ = 0 := congrArg (fun x ↦ x.1.1) hw
        have hw02 : ⟪p (1, 0) + p (1, 2), w 0 - w 2⟫_ℝ = 0 := congrArg (fun x ↦ x.1.2) hw
        have hw12 : ⟪p (1, 1) + p (1, 2), w 1 - w 2⟫_ℝ = 0 := congrArg Prod.snd hw
        have hpair : ∀ i j : Fin 3, ⟪p (1, i) + p (1, j), w i - w j⟫_ℝ = 0 := fun i j ↦ by
          rcases fin3_eq_zero_or_one_or_two i with rfl | rfl | rfl <;>
            rcases fin3_eq_zero_or_one_or_two j with rfl | rfl | rfl
          · simp
          · exact hw01
          · exact hw02
          · rw [add_comm, ← neg_sub (w 0), inner_neg_right, hw01, neg_zero]
          · simp
          · exact hw12
          · rw [add_comm, ← neg_sub (w 0), inner_neg_right, hw02, neg_zero]
          · rw [add_comm, ← neg_sub (w 1), inner_neg_right, hw12, neg_zero]
          · simp
        change (fun si ↦ w si.2) ∈ infinitesimalFlexSubmodule bipartiteK33 p
        rw [mem_infinitesimalFlexSubmodule_iff]
        rintro ⟨s₁, i⟩ ⟨s₂, j⟩ hadj
        change ⟪p (s₁, i) - p (s₂, j), w i - w j⟫_ℝ = 0
        rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
          rcases Int.units_eq_one_or s₂ with rfl | rfl
        · exact False.elim (hadj rfl)
        · rw [hp_neg j, sub_neg_eq_add]; exact hpair i j
        · rw [hp_neg i]
          have hneg_p : -p (1, i) - p (1, j) = -(p (1, j) + p (1, i)) := by abel
          have hneg_w : w i - w j = -(w j - w i) := by abel
          rw [hneg_p, hneg_w, inner_neg_left, inner_neg_right, neg_neg]; exact hpair j i
        · exact False.elim (hadj rfl),
        fun g i ↦ by
          rcases Int.units_eq_one_or g with rfl | rfl <;> simp [antipodalRep_apply]⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hlift_inj : Function.Injective liftAnti := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext <| funext fun i ↦ congr_fun (congrArg Subtype.val h) (1, i)
  have hflex_ge : 3 ≤ Module.finrank ℝ ↥(infinitesimalFlexSubmodule bipartiteK33 p ⊓
      chiVelocitySubmodule (antipodalRep (EuclideanSpace ℝ (Fin 2))) signIntUnitsChar (Fin 3)) :=
    hker_ge.trans (LinearMap.finrank_le_finrank_of_injective hlift_inj)
  have htriv_anti := finrank_trivialFlex_inf_chiVelocity_bipartite hp_eq
  by_contra hno; push Not at hno
  have hle_sub :
      infinitesimalFlexSubmodule bipartiteK33 p ⊓
        chiVelocitySubmodule (antipodalRep (EuclideanSpace ℝ (Fin 2))) signIntUnitsChar (Fin 3) ≤
      trivialFlexSubmodule p ⊓
        chiVelocitySubmodule (antipodalRep (EuclideanSpace ℝ (Fin 2))) signIntUnitsChar (Fin 3) :=
    fun u ⟨hu_flex, hu_chi⟩ ↦ ⟨hno u hu_flex hu_chi, hu_chi⟩
  have hfin_le := Submodule.finrank_mono hle_sub
  omega

/-- **Failure of Asimow--Roth infinitesimal rigidity on every half-turn-symmetric
$K_{3, 3}$ placement.** -/
theorem not_isInfinitesimallyRigid_bipartiteK33
    {p : ℤˣ × Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hp_eq : IsEquivariantConfig (antipodalRep (EuclideanSpace ℝ (Fin 2))) p) :
    ¬ IsInfinitesimallyRigid bipartiteK33 p := by
  intro hrig
  obtain ⟨u, hu_flex, _, hu_not⟩ := exists_nontrivial_antisymmetric_flex_bipartiteK33 hp_eq
  rw [infinitesimalFlexSubmodule_def, isInfinitesimallyRigid_iff.mp hrig] at hu_flex
  exact hu_not hu_flex

/-- Concrete affinely spanning $(\mathbb{Z}^\times, \mathrm{antipodalRep})$-equivariant placement of
$K_{3, 3}$ in $\mathbb{R}^2$. -/
noncomputable def bottemaK33Config : ℤˣ × Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  liftedConfig (antipodalRep (EuclideanSpace ℝ (Fin 2))) ![!₂[1, 0], !₂[0, 1], !₂[1, 1]]

/-- Definitional unfolding of `EuclideanGeometry.bottemaK33Config`. -/
theorem bottemaK33Config_def :
    bottemaK33Config =
      liftedConfig (antipodalRep (EuclideanSpace ℝ (Fin 2))) ![!₂[1, 0], !₂[0, 1], !₂[1, 1]] := rfl

/-- Evaluation of `EuclideanGeometry.bottemaK33Config` at `(s, i) : ℤˣ × Fin 3`. -/
@[simp, grind =]
theorem bottemaK33Config_apply (si : ℤˣ × Fin 3) :
    bottemaK33Config si =
      ((si.1 : ℤ) : ℝ) • (![!₂[1, 0], !₂[0, 1], !₂[1, 1]] si.2) := rfl

/-- `bottemaK33Config` is $(\mathbb{Z}^\times, \mathrm{antipodalRep})$-equivariant. -/
theorem isEquivariantConfig_bottemaK33Config :
    IsEquivariantConfig (antipodalRep (EuclideanSpace ℝ (Fin 2))) bottemaK33Config :=
  isEquivariantConfig_liftedConfig _ _

/-- `bottemaK33Config` affinely spans $\mathbb{R}^2$. -/
theorem affineSpan_range_bottemaK33Config :
    affineSpan ℝ (Set.range bottemaK33Config) = ⊤ := by
  have hspan : Submodule.span ℝ (Set.range fun j : ℤˣ × Fin 3 ↦
      bottemaK33Config j - bottemaK33Config (-1, 2)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : v = (3⁻¹ * (2 * v 0 - v 1)) •
          (bottemaK33Config (1, 0) - bottemaK33Config (-1, 2)) +
        (3⁻¹ * (2 * v 1 - v 0)) •
          (bottemaK33Config (1, 1) - bottemaK33Config (-1, 2)) := by
      ext k; fin_cases k <;> simp [bottemaK33Config_apply] <;> ring
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 0), rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 1), rfl⟩))
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨bottemaK33Config (-1, 2), mem_affineSpan ℝ ⟨(-1, 2), rfl⟩, AffineSubspace.mem_top _ _ _⟩
  rw [direction_affineSpan, AffineSubspace.direction_top,
    vectorSpan_range_eq_span_range_vsub_right ℝ bottemaK33Config (-1, 2)]
  exact hspan

/-- Active negative witness: `(bipartiteK33, bottemaK33Config)` is not infinitesimally rigid. -/
theorem not_isInfinitesimallyRigid_bipartiteK33_bottemaK33Config :
    ¬ IsInfinitesimallyRigid bipartiteK33 bottemaK33Config :=
  not_isInfinitesimallyRigid_bipartiteK33 isEquivariantConfig_bottemaK33Config

section DiamondWitness

open scoped HalfTurnFinFour

/-- The $4$-vertex diamond simple graph $K_4 \setminus \{s(1, 3)\}$ on `Fin 4`. -/
def diamondSimpleGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ s(i, j) ≠ s((1 : Fin 4), 3)
  symm := ⟨fun _ _ ⟨hne, hs⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `EuclideanGeometry.diamondSimpleGraph`. -/
theorem diamondSimpleGraph_adj_def (i j : Fin 4) :
    diamondSimpleGraph.Adj i j = (i ≠ j ∧ s(i, j) ≠ s((1 : Fin 4), 3)) := rfl

/-- Two vertices of `diamondSimpleGraph` are adjacent if and only if they are distinct and do not
form the missing chord $\{1, 3\}$. -/
@[simp, grind =]
theorem diamondSimpleGraph_adj (i j : Fin 4) :
    diamondSimpleGraph.Adj i j ↔ i ≠ j ∧ s(i, j) ≠ s((1 : Fin 4), 3) := Iff.rfl

/-- Decidable adjacency on `diamondSimpleGraph`. -/
instance instDecidableRelDiamondSimpleGraphAdj : DecidableRel diamondSimpleGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Half-turn vertex cycling $(-1) \cdot i = i + 2$ preserves adjacency of `diamondSimpleGraph`. -/
theorem isGraphSymmetry_diamondSimpleGraph : IsGraphSymmetry ℤˣ diamondSimpleGraph := by
  intro γ i j hij
  rcases Int.units_eq_one_or γ with rfl | rfl <;> fin_cases i <;> fin_cases j
  all_goals try (exfalso; revert hij; decide)
  all_goals decide

/-- **Laman property of `diamondSimpleGraph`** ($4$ vertices, $5 = 2 \cdot 4 - 3$ edges). -/
theorem isLamanGraph_diamondSimpleGraph :
    (Graph.ofSimpleGraph diamondSimpleGraph).IsLamanGraph :=
  simpleGraph_laman_of_finset diamondSimpleGraph (by decide) (by decide)

/-- **Global Asimow--Roth infinitesimal rigidity of the centered diamond framework.** -/
theorem isInfinitesimallyRigid_diamondSimpleGraph_centeredSquareConfig :
    IsInfinitesimallyRigid diamondSimpleGraph centeredSquareConfig := by
  rw [isInfinitesimallyRigid_iff]
  refine le_antisymm ?_ (trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ _)
  intro u hu
  rw [← isInfinitesimallyRigid_iff.mp (isInfinitesimallyRigid_top_of_affineSpan_eq_top
    centeredSquareConfig affineSpan_range_centeredSquareConfig)]
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hu ⊢
  intro i j hij
  by_cases hs : s(i, j) = s((1 : Fin 4), 3)
  · have h01 := hu 0 1 (by decide)
    have h12 := hu 1 2 (by decide)
    have h23 := hu 2 3 (by decide)
    have h30 := hu 3 0 (by decide)
    have h02 := hu 0 2 (by decide)
    simp only [centeredSquareConfig_zero, centeredSquareConfig_one, centeredSquareConfig_two,
      centeredSquareConfig_three, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      at h01 h12 h23 h30 h02
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [centeredSquareConfig_one, centeredSquareConfig_three, PiLp.inner_apply,
        Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      linarith
  · exact hu i j ⟨hij, hs⟩

/-- **Symmetric infinitesimal rigidity of the centered diamond framework.** -/
theorem isSymmetricallyRigid_diamondSimpleGraph_centeredSquareConfig :
    IsSymmetricallyRigid diamondSimpleGraph
      (antipodalRep (EuclideanSpace ℝ (Fin 2))) centeredSquareConfig :=
  isInfinitesimallyRigid_diamondSimpleGraph_centeredSquareConfig.isSymmetricallyRigid _

end DiamondWitness

end BottemaAndDiamond

end EuclideanGeometry
