module

public import PaperLib.AlgebraicTopology.Quasicategory.CategoricalFibration
public import PaperLib.AlgebraicTopology.Quasicategory.PointwiseEquivalence
public import PaperLib.CategoryTheory.HigherToposAlgebra.HigherFoundations
public import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.Leibniz
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd
public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization

import PaperLib.AlgebraicTopology.Quasicategory.RelativeSlice
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Joyal Fibrations and Pullback-Hom Stability

This module establishes the two core lifting results for categorical fibrations needed for the
Joyal model structure on simplicial sets:

1. **Relative Special Initial Outer Horn Pushout-Product** (`SSet.exists_lift_unionProd_zero`):
   for any inner fibration `p : E ⟶ B` over a quasicategory `B`, and `m n : ℕ` with
   `0 < m ∨ 0 < n`, any commutative square from `(Λ[m + 1, 0] ∪_prod ∂Δ[n]).ι` to `p` whose
   initial edges `(e₀₁, σ₀ v)` are equivalences in `E` admits a diagonal lift.
2. **Pullback-Hom Stability of Categorical Fibrations** (`SSet.rlp_monomorphisms_isoPullbackEv₀`,
   `SSet.rlp_monomorphisms_isoEv₀`, `SSet.categoricalFibration_pullbackObjObjπ`,
   `SSet.categoricalFibration_pre_of_mono`, `SSet.categoricalFibration_ihom_map`).
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite Simplicial HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

universe u

namespace SSet

/-! ### Part 1: Relative Special Initial Outer Horn Pushout-Product -/

section RelativeOuterHornPushoutProduct

private lemma vertex_mem_boundary_of_pos {n : ℕ} (hn : 0 < n) (v : Δ[n] _⦋0⦌) :
    v ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
  rw [mem_boundary_iff_notMem_range]
  let v0 : Fin (n + 1) := stdSimplex.obj₀Equiv v
  have hex : ∃ u : Fin (n + 1), u ≠ v0 := by
    by_cases hv : v0 = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val (h.trans hv); simp at this⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hv h.symm⟩
  obtain ⟨u, hu⟩ := hex
  exact ⟨u, fun ⟨j, hj⟩ ↦ by fin_cases j; exact hu hj.symm⟩

private lemma sigma_zero_mem_boundary_of_pos {n : ℕ} (hn : 0 < n) (v : Δ[n] _⦋0⦌) :
    Δ[n].σ 0 v ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) :=
  (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).map (SimplexCategory.σ (0 : Fin 1)).op
    (vertex_mem_boundary_of_pos hn v)

private lemma type₁_d_pos_of_or {m n : ℕ} (hmn : 0 < m ∨ 0 < n)
    (s : prodStdSimplex.pairingCore.Type₁.{u} (0 : Fin (m + 1)) n) : 0 < s.d := by
  by_contra hd0
  obtain ⟨x, d, hd, idx, hs⟩ := s
  obtain rfl : d = 0 := Nat.eq_zero_of_not_pos hd0
  obtain rfl : idx = 0 := Fin.eq_zero idx
  have h0 : (x.cast hd).simplex.1 0 = 0 := hs.simplex_fst_castSucc
  have h1 : (x.cast hd).simplex.1 1 = 1 := hs.simplex_fst_succ
  have hsnd : (x.cast hd).simplex.2 1 = (x.cast hd).simplex.2 0 := hs.simplex_snd_succ
  rcases hmn with hm | hn
  · let two : Fin (m + 2) := ⟨2, by omega⟩
    have h2ne0 : two ≠ (0 : Fin (m + 1)).castSucc := fun h ↦ by
      have hv := congrArg Fin.val h; simp [two] at hv
    obtain ⟨i, hi⟩ := prodStdSimplex.pairingCore.mem_range_left x hd two h2ne0
    fin_cases i
    · have hv := congrArg Fin.val (h0.symm.trans hi); simp [two] at hv
    · have hv := congrArg Fin.val (h1.symm.trans hi); simp [two] at hv
  · obtain ⟨i₀, hi₀⟩ := prodStdSimplex.pairingCore.mem_range_right x hd ⟨0, by omega⟩
    obtain ⟨i₁, hi₁⟩ := prodStdSimplex.pairingCore.mem_range_right x hd ⟨1, by omega⟩
    have hconst : ∀ i : Fin 2, (x.cast hd).simplex.2 i = (x.cast hd).simplex.2 0 := fun i ↦ by
      fin_cases i; exacts [rfl, hsnd]
    have h01 : (⟨0, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ :=
      hi₀.symm.trans ((hconst i₀).trans ((hconst i₁).symm.trans hi₁))
    have hval := congrArg Fin.val h01
    simp at hval

lemma unionProdInitEdge_mem {m n : ℕ} (hmn : 0 < m ∨ 0 < n) (v : Δ[n] _⦋0⦌) :
    ((stdSimplex.edge (m + 1) 0 1 (Fin.zero_le _), Δ[n].σ 0 v) :
      ((Δ[m + 1] : SSet.{u}) ⊗ Δ[n]) _⦋1⦌) ∈
      (Subcomplex.unionProd.{u} Λ[m + 1, (0 : Fin (m + 1)).castSucc] ∂Δ[n]).obj (op ⦋1⦌) := by
  rcases hmn with hm | hn
  · right
    refine ⟨?_, trivial⟩
    rw [mem_horn_iff_notMem_range]
    refine ⟨⟨2, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this, ?_⟩
    rintro ⟨j, hj⟩
    fin_cases j
    · have hv := congrArg Fin.val hj; simp [stdSimplex.edge] at hv
    · have hv := congrArg Fin.val hj; simp [stdSimplex.edge] at hv
  · left
    exact ⟨trivial, sigma_zero_mem_boundary_of_pos hn v⟩

/-- The initial `(0, 1)`-edge at vertex `v` in `Λ[m + 1, 0] ∪_prod ∂Δ[n]` when `0 < m ∨ 0 < n`. -/
@[expose]
noncomputable def unionProdInitEdge {m n : ℕ} (hmn : 0 < m ∨ 0 < n) (v : Δ[n] _⦋0⦌) :
    (Subcomplex.unionProd.{u} Λ[m + 1, (0 : Fin (m + 1)).castSucc] ∂Δ[n] : SSet.{u}) _⦋1⦌ :=
  ⟨(stdSimplex.edge (m + 1) 0 1 (Fin.zero_le _), Δ[n].σ 0 v), unionProdInitEdge_mem hmn v⟩

private lemma extend_along_finite_rankFunction_over {X E B : SSet.{u}} {A : X.Subcomplex}
    {P : A.Pairing} [P.IsProper] [Finite P.II] (rf : P.RankFunction ℕ)
    (p : E ⟶ B) (w : (A : SSet.{u}) ⟶ E) (W' : X ⟶ B) (hcomm : w ≫ p = A.ι ≫ W')
    (hcell : ∀ (j : ℕ) (c : rf.Cell j) (g : (rf.filtration j : SSet.{u}) ⟶ E),
      Subcomplex.homOfLE (rf.le_filtration j) ≫ g = w →
      g ≫ p = (rf.filtration j).ι ≫ W' →
        ∃ h : Δ[c.dim + 1] ⟶ E, c.horn.ι ≫ h = c.mapHorn ≫ g ∧ h ≫ p = c.map ≫ W') :
    ∃ W : X ⟶ E, A.ι ≫ W = w ∧ W ≫ p = W' := by
  have hstep : ∀ k : ℕ, ∃ g : (rf.filtration k : SSet.{u}) ⟶ E,
      Subcomplex.homOfLE (rf.le_filtration k) ≫ g = w ∧ g ≫ p = (rf.filtration k).ι ≫ W' := by
    intro k
    induction k with
    | zero =>
      refine ⟨(Subcomplex.eqToIso rf.filtration_bot).hom ≫ w, ?_, ?_⟩
      · have hhom : Subcomplex.homOfLE (rf.le_filtration 0) ≫
            (Subcomplex.eqToIso rf.filtration_bot).hom = 𝟙 (A : SSet.{u}) := by
          rw [← cancel_mono A.ι]; simp
        rw [← Category.assoc, hhom, Category.id_comp]
      · rw [Category.assoc, hcomm, ← Category.assoc]
        simp
    | succ k ih =>
      obtain ⟨gk, hgk, hgkp⟩ := ih
      choose hc_map hhc_left hhc_right using fun c : rf.Cell k ↦ hcell k c gk hgk hgkp
      let H : rf.sigmaStdSimplex k ⟶ E := Sigma.desc hc_map
      have hsq : rf.t k ≫ gk = rf.m k ≫ H := by
        ext c : 1
        rw [Subcomplex.Pairing.RankFunction.Cell.ι_t_assoc,
          Subcomplex.Pairing.RankFunction.Cell.ι_m_assoc, colimit.ι_desc]
        exact (hhc_left c).symm
      let gk' : (rf.filtration (k + 1) : SSet.{u}) ⟶ E := (rf.isPushout k).desc gk H hsq
      refine ⟨gk', ?_, ?_⟩
      · have hle : Subcomplex.homOfLE (rf.le_filtration k) ≫
            Subcomplex.homOfLE (rf.filtration_monotone (Nat.le_succ k)) =
            Subcomplex.homOfLE (rf.le_filtration (k + 1)) := by
          rw [← cancel_mono (rf.filtration (k + 1)).ι]; simp
        have hinl : Subcomplex.homOfLE (rf.filtration_monotone (Nat.le_succ k)) ≫ gk' = gk :=
          (rf.isPushout k).inl_desc gk H hsq
        rw [← hle, Category.assoc, hinl, hgk]
      · refine (rf.isPushout k).hom_ext ?_ ?_
        · have hinl : Subcomplex.homOfLE (rf.filtration_monotone (Nat.le_succ k)) ≫ gk' = gk :=
            (rf.isPushout k).inl_desc gk H hsq
          change Subcomplex.homOfLE (rf.filtration_monotone (Nat.le_succ k)) ≫ gk' ≫ p = _
          rw [← Category.assoc, hinl, hgkp]
          exact (Subcomplex.homOfLE_ι_assoc (rf.filtration_monotone (Nat.le_succ k)) W').symm
        · have hinr : rf.b k ≫ gk' = H := (rf.isPushout k).inr_desc gk H hsq
          change rf.b k ≫ gk' ≫ p = _
          rw [← Category.assoc, hinr]
          ext c : 1
          rw [colimit.ι_desc_assoc]
          have hcm : Sigma.ι (fun c : rf.Cell k ↦ (Δ[c.dim + 1] : SSet.{u})) c ≫
              rf.b k ≫ (rf.filtration (Order.succ k)).ι = c.map := by
            change (c.ιSigmaStdSimplex ≫ rf.b k) ≫ (rf.filtration (Order.succ k)).ι = c.map
            rw [Category.assoc, Subcomplex.Pairing.RankFunction.Cell.ι_b_assoc]
            exact Subcomplex.lift_ι _ _
          exact (hhc_right c).trans (by rw [← hcm, Category.assoc, Category.assoc]; rfl)
  let _ : Fintype P.II := Fintype.ofFinite P.II
  let K : ℕ := Finset.univ.sup rf.rank + 1
  have htop : rf.filtration K = ⊤ := by
    rw [← rf.iSup_filtration]
    refine le_antisymm (le_iSup rf.filtration K) (iSup_le fun i ↦ ?_)
    rw [rf.filtration_def]
    refine sup_le (rf.le_filtration K) (iSup₂_le fun j _ ↦ iSup_le fun c ↦ ?_)
    have hj : rf.rank c.s ≤ Finset.univ.sup rf.rank := Finset.le_sup (Finset.mem_univ c.s)
    have hcj : rf.rank c.s = j := c.rank_s
    exact rf.subcomplex_le_filtration c (by omega)
  obtain ⟨gK, hgK, hgKp⟩ := hstep K
  let jTop : X ⟶ (rf.filtration K : SSet.{u}) :=
    (Subcomplex.topIso X).inv ≫ (Subcomplex.eqToIso htop).inv
  have hι : A.ι ≫ jTop = Subcomplex.homOfLE (rf.le_filtration K) := by
    rw [← cancel_mono (rf.filtration K).ι]; simp [jTop]
  have hjTop_ι : jTop ≫ (rf.filtration K).ι = 𝟙 X := by simp [jTop]
  exact ⟨jTop ≫ gK, by rw [← Category.assoc, hι, hgK],
    by rw [Category.assoc, hgKp, ← Category.assoc, hjTop_ι, Category.id_comp]⟩

private lemma card_init_edge_le_rel (d : ℕ) (hd : 0 < d) (i : Fin (d + 2)) (hi0 : i = 0) :
    ({i, (0 : Fin (d + 2)), (1 : Fin (d + 2))} : Finset (Fin (d + 2))).card ≤ d + 1 := by
  subst hi0
  have hsub : ({(0 : Fin (d + 2)), 0, 1} : Finset (Fin (d + 2))) ⊆ {0, 1} := fun x hx ↦ by
    simpa using hx
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by omega))

private lemma cell_hornFilling_over {E B : SSet.{u}} [Quasicategory B]
    (p : E ⟶ B) [InnerFibration p]
    {d : ℕ} (hd : 0 < d) {i : Fin (d + 2)} (hi : i < Fin.last (d + 1))
    (σ₀ : (Λ[d + 1, i] : SSet.{u}) ⟶ E) (τ : Δ[d + 1] ⟶ B)
    (hcomm : σ₀ ≫ p = Λ[d + 1, i].ι ≫ τ)
    (h0_equiv : ∀ (hi0 : i = 0),
      (Edge.mk' (σ₀.app (op ⦋1⦌) (horn.edge (d + 1) i 0 1 (Fin.zero_le _)
        (card_init_edge_le_rel d hd i hi0)))).IsEquivalence) :
    ∃ h : Δ[d + 1] ⟶ E, Λ[d + 1, i].ι ≫ h = σ₀ ∧ h ≫ p = τ := by
  obtain _ | r := d
  · omega
  · by_cases hi0 : i = 0
    · subst hi0
      exact InnerFibration.hornFilling_zero_of_isEquivalence p hcomm (h0_equiv rfl)
    · have hlift : HasLiftingProperty Λ[r + 2, i].ι p :=
        (mem_innerFibrations p) _ (horn_ι_mem_innerHornInclusions (Fin.pos_iff_ne_zero.2 hi0) hi)
      let sq : CommSq σ₀ Λ[r + 2, i].ι p τ := ⟨hcomm⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- **Relative Special Initial Outer Horn Pushout-Product**: for any inner fibration `p : E ⟶ B`
over a quasicategory `B`, and `m n : ℕ` with `0 < m ∨ 0 < n`, any commutative square from
`(Λ[m + 1, 0] ∪_prod ∂Δ[n]).ι` to `p` whose initial edges `(e₀₁, σ₀ v)` are equivalences in `E`
admits a diagonal lift. -/
theorem exists_lift_unionProd_zero {E B : SSet.{u}} [Quasicategory B]
    (p : E ⟶ B) [InnerFibration p] {m n : ℕ} (hmn : 0 < m ∨ 0 < n)
    (w : (Subcomplex.unionProd.{u} Λ[m + 1, (0 : Fin (m + 1)).castSucc] ∂Δ[n] : SSet.{u}) ⟶ E)
    (W' : (Δ[m + 1] : SSet.{u}) ⊗ Δ[n] ⟶ B)
    (hcomm : w ≫ p = (Subcomplex.unionProd Λ[m + 1, (0 : Fin (m + 1)).castSucc] ∂Δ[n]).ι ≫ W')
    (hw : ∀ v : Δ[n] _⦋0⦌,
      (Edge.mk' (w.app (op ⦋1⦌) (unionProdInitEdge.{u} hmn v))).IsEquivalence) :
    ∃ W : (Δ[m + 1] : SSet.{u}) ⊗ Δ[n] ⟶ E,
      (Subcomplex.unionProd Λ[m + 1, (0 : Fin (m + 1)).castSucc] ∂Δ[n]).ι ≫ W = w ∧
      W ≫ p = W' := by
  let PC := prodStdSimplex.pairingCore.{u} (0 : Fin (m + 1)) n
  let P := PC.pairing
  have hfinN :
      Finite (Subcomplex.unionProd.{u} Λ[m + 1, (0 : Fin (m + 1)).castSucc] ∂Δ[n]).N :=
    Finite.of_injective Subcomplex.N.toN fun _ _ h ↦ (Subcomplex.N.ext_iff _ _).2 h
  have : Finite P.II := Subtype.finite
  let rf := P.rankFunction
  refine extend_along_finite_rankFunction_over rf p w W' hcomm fun j c g hg hgp ↦ ?_
  obtain ⟨s, hs_eq⟩ := PC.equivII.surjective c.s
  let s' : prodStdSimplex.pairingCore.Type₁.{u} (0 : Fin (m + 1)) n := s
  have hd_eq : c.dim = s'.d := by change c.s.val.dim = s'.d; rw [← hs_eq]; rfl
  have hd_pos : 0 < c.dim := hd_eq ▸ type₁_d_pos_of_or hmn s'
  have hval : (c.index : ℕ) = (s'.index : ℕ) := by
    have hidx_eq : ∀ {d₁ d₂ : ℕ}
        {x₁ y₁ x₂ y₂ : ((Δ[m + 1] : SSet.{u}) ⊗ Δ[n]).S}
        (h₁ : x₁.IsUniquelyCodimOneFace y₁) (h₂ : x₂.IsUniquelyCodimOneFace y₂)
        (hd₁ : x₁.dim = d₁) (hd₂ : x₂.dim = d₂),
        x₁ = x₂ → y₁ = y₂ → (h₁.index hd₁ : ℕ) = (h₂.index hd₂ : ℕ) := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
    have hp_s : (P.p c.s).val = PC.type₁ s := by rw [← hs_eq]; exact (PC.type₁_pairing s).symm
    exact (hidx_eq (P.isUniquelyCodimOneFace c.s) (PC.isUniquelyCodimOneFace s) rfl rfl
      (congrArg (fun z : _ ↦ z.toN.toS) (congrArg Subtype.val hs_eq.symm))
      (congrArg (fun z : _ ↦ z.toN.toS) hp_s)).trans (PC.isUniquelyCodimOneFace_index_coe s rfl)
  have hidx_lt : c.index < Fin.last (c.dim + 1) := by
    rw [Fin.lt_def, Fin.val_last, hval]
    exact Nat.lt_of_lt_of_le s'.index.isLt (Nat.succ_le_succ (le_of_eq hd_eq.symm))
  have hcell_comm : (c.mapHorn ≫ g) ≫ p = c.horn.ι ≫ (c.map ≫ W') := by
    rw [Category.assoc, hgp, ← Category.assoc, c.mapHorn_ι, Category.assoc]
  refine cell_hornFilling_over p hd_pos hidx_lt (c.mapHorn ≫ g) (c.map ≫ W') hcell_comm fun hi0 ↦ ?_
  have hs0 : s'.index = 0 := Fin.ext (by rw [← hval, hi0]; rfl)
  have hisIdx : prodStdSimplex.pairingCore.IsIndex s'.x s'.hd (Fin.succ 0) := by
    simpa [hs0] using s'.isIndex
  let v : Δ[n] _⦋0⦌ := stdSimplex.obj₀Equiv.symm ((s'.x.cast s'.hd).simplex.2 0)
  refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _)
    (e' := Edge.mk' (w.app (op ⦋1⦌) (unionProdInitEdge.{u} hmn v))) ?_).2 (hw v)
  change (c.mapHorn ≫ g).app (op ⦋1⦌) _ = w.app (op ⦋1⦌) (unionProdInitEdge.{u} hmn v)
  suffices h_in_fil : c.mapHorn.app (op ⦋1⦌)
      (horn.edge (c.dim + 1) c.index 0 1 (Fin.zero_le _)
        (card_init_edge_le_rel c.dim hd_pos c.index hi0)) =
      (Subcomplex.homOfLE (rf.le_filtration j)).app (op ⦋1⦌) (unionProdInitEdge.{u} hmn v) by
    rw [SSet.comp_app, CategoryTheory.comp_apply, h_in_fil,
      ← CategoryTheory.comp_apply, ← SSet.comp_app, hg]
  refine injective_of_mono ((rf.filtration j).ι.app (op ⦋1⦌)) ?_
  have lhs_eq : ((rf.filtration j).ι.app (op ⦋1⦌))
      (c.mapHorn.app (op ⦋1⦌) (horn.edge (c.dim + 1) c.index 0 1 (Fin.zero_le _)
        (card_init_edge_le_rel c.dim hd_pos c.index hi0))) =
      c.map.app (op ⦋1⦌) (stdSimplex.edge (c.dim + 1) 0 1 (Fin.zero_le _)) := by
    rw [← CategoryTheory.comp_apply, ← SSet.comp_app, c.mapHorn_ι]; rfl
  have rhs_eq : ((rf.filtration j).ι.app (op ⦋1⦌))
      ((Subcomplex.homOfLE (rf.le_filtration j)).app (op ⦋1⦌) (unionProdInitEdge.{u} hmn v)) =
      ((stdSimplex.edge (m + 1) 0 1 (Fin.zero_le _), Δ[n].σ 0 v) :
        ((Δ[m + 1] : SSet.{u}) ⊗ Δ[n]) _⦋1⦌) := by
    rw [← CategoryTheory.comp_apply, ← SSet.comp_app, Subcomplex.homOfLE_ι]; rfl
  rw [lhs_eq, rhs_eq]
  have hp_eq : (P.p c.s).val = PC.type₁ s := by rw [← hs_eq]; exact (PC.type₁_pairing s).symm
  have hS : SSet.S.mk (((P.p c.s).val.cast (P.isUniquelyCodimOneFace c.s).dim_eq).simplex) =
      SSet.S.mk ((s'.x.cast s'.hd).simplex) :=
    (((P.p c.s).val).toN.toS.cast_eq_self (P.isUniquelyCodimOneFace c.s).dim_eq).trans
      (by rw [hp_eq]; rfl)
  have h01 : ∀ {d₁ d₂ : ℕ} (a : ((Δ[m + 1] : SSet.{u}) ⊗ Δ[n]) _⦋d₁ + 1⦌)
      (b : ((Δ[m + 1] : SSet.{u}) ⊗ Δ[n]) _⦋d₂ + 1⦌),
      SSet.S.mk a = SSet.S.mk b → b.1 0 = 0 → b.1 1 = 1 →
      b.2 0 = (s'.x.cast s'.hd).simplex.2 0 → b.2 1 = (s'.x.cast s'.hd).simplex.2 0 →
      ((Δ[m + 1] : SSet.{u}) ⊗ Δ[n]).map
        (stdSimplex.objEquiv.{u} (stdSimplex.edge.{u} (d₁ + 1) 0 1 (Fin.zero_le _))).op a =
      ((stdSimplex.edge (m + 1) 0 1 (Fin.zero_le _), Δ[n].σ 0 v) :
        ((Δ[m + 1] : SSet.{u}) ⊗ Δ[n]) _⦋1⦌) := by
    intro d₁ d₂ a b hab hb01 hb11 hb02 hb12
    obtain rfl : d₁ = d₂ := Nat.succ.inj (congrArg SSet.S.dim hab)
    obtain rfl : a = b := (SSet.S.ext_iff a b).1 hab
    refine Prod.ext (stdSimplex.ext _ _ fun t ↦ ?_) (stdSimplex.ext _ _ fun t ↦ ?_)
    · fin_cases t; exacts [hb01, hb11]
    · fin_cases t; exacts [hb02, hb12]
  exact h01 _ ((s'.x.cast s'.hd).simplex) hS
    hisIdx.simplex_fst_castSucc hisIdx.simplex_fst_succ rfl hisIdx.simplex_snd_succ

end RelativeOuterHornPushoutProduct

/-! ### Part 2: Pullback-Hom Stability of Categorical Fibrations -/

section CategoricalFibrationPullbackHom

/-- The full subcomplex of `Fun(Δ[1], Z)` spanned by the equivalences of `Z`. -/
@[expose]
noncomputable def isoSubcomplex (Z : SSet.{u}) : ((ihom (Δ[1] : SSet.{u})).obj Z).Subcomplex :=
  ((ihom (Δ[1] : SSet.{u})).obj Z).fullEnhancedSubcategory fun f ↦
    (Edge.mk' (yonedaEquiv (ihomObj₀Equiv (Δ[1] : SSet.{u}) Z f))).IsEquivalence

@[simp]
lemma mem_isoSubcomplex_obj_zero_iff (Z : SSet.{u})
    (f : ((ihom (Δ[1] : SSet.{u})).obj Z) _⦋0⦌) :
    f ∈ (isoSubcomplex Z).obj (op ⦋0⦌) ↔
      (Edge.mk' (yonedaEquiv (ihomObj₀Equiv (Δ[1] : SSet.{u}) Z f))).IsEquivalence :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ f

/-- Evaluation at vertex `0` restricted to `isoSubcomplex Z`. -/
@[expose]
noncomputable def isoEv₀ (Z : SSet.{u}) : (isoSubcomplex Z : SSet.{u}) ⟶ Z :=
  (isoSubcomplex Z).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Z

lemma isoEv₀_eq (Z : SSet.{u}) :
    isoEv₀ Z = (isoSubcomplex Z).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Z := rfl

lemma isoEv₀_app_zero (Z : SSet.{u}) (pt : (isoSubcomplex Z : SSet.{u}) _⦋0⦌) :
    (isoEv₀ Z).app (op ⦋0⦌) pt =
      (evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Z).app (op ⦋0⦌) pt.1 := rfl

/-- Functorial action of `isoSubcomplex` on morphisms of simplicial sets. -/
noncomputable def isoSubcomplexMap {X Y : SSet.{u}} (p : X ⟶ Y) :
    (isoSubcomplex X : SSet.{u}) ⟶ (isoSubcomplex Y : SSet.{u}) :=
  Subcomplex.lift ((isoSubcomplex X).ι ≫ (ihom (Δ[1] : SSet.{u})).map p) (by
    dsimp only [isoSubcomplex]
    rw [range_le_fullEnhancedSubcategory_iff]
    intro f
    have hf : (Edge.mk' (yonedaEquiv (ihomObj₀Equiv (Δ[1] : SSet.{u}) X f.1))).IsEquivalence :=
      (mem_fullEnhancedSubcategory_obj_zero_iff _ f.1).1 f.2
    have hmap : ihomObj₀Equiv (Δ[1] : SSet.{u}) Y (((ihom Δ[1]).map p).app (op ⦋0⦌) f.1) =
        ihomObj₀Equiv (Δ[1] : SSet.{u}) X f.1 ≫ p := ihomObj₀Equiv_ihom_map_app Δ[1] p f.1
    change (Edge.mk' (yonedaEquiv (ihomObj₀Equiv (Δ[1] : SSet.{u}) Y
      (((ihom Δ[1]).map p).app (op ⦋0⦌) f.1)))).IsEquivalence
    rw [hmap, yonedaEquiv_comp]
    exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _)
      (e' := (Edge.mk' (yonedaEquiv (ihomObj₀Equiv (Δ[1] : SSet.{u}) X f.1))).map p) rfl).2
      (hf.map p))

@[reassoc (attr := simp)]
lemma isoSubcomplexMap_ι {X Y : SSet.{u}} (p : X ⟶ Y) :
    isoSubcomplexMap p ≫ (isoSubcomplex Y).ι =
      (isoSubcomplex X).ι ≫ (ihom (Δ[1] : SSet.{u})).map p :=
  Subcomplex.lift_ι _ _

private lemma ihom_map_evalAt {K X Y : SSet.{u}} (k : K _⦋0⦌) (p : X ⟶ Y) :
    (ihom K).map p ≫ evalAt k Y = evalAt k X ≫ p := by
  simp only [evalAt_eq]
  have h1 : (ihom K).map p ≫ lift (const k) (𝟙 ((ihom K).obj Y)) =
      lift (const k) (𝟙 ((ihom K).obj X)) ≫ (K ◁ (ihom K).map p) := by
    ext : 1 <;> simp
  rw [← Category.assoc, h1, Category.assoc]
  exact congrArg (lift (const k) (𝟙 _) ≫ ·) ((ihom.ev K).naturality p)

@[reassoc]
lemma isoSubcomplexMap_isoEv₀ {X Y : SSet.{u}} (p : X ⟶ Y) :
    isoSubcomplexMap p ≫ isoEv₀ Y = isoEv₀ X ≫ p := by
  dsimp only [isoEv₀]
  rw [isoSubcomplexMap_ι_assoc, Category.assoc, ihom_map_evalAt]

private lemma const_eq_terminal_comp {A X : SSet.{u}} (x : X _⦋0⦌) :
    (const x : A ⟶ X) = stdSimplex.isTerminalObj₀.from A ≫ yonedaEquiv.symm x := by
  rw [yonedaEquiv_symm_zero, comp_const]

private lemma ihomObj₀Equiv_pre_app {A B X : SSet.{u}}
    (i : A ⟶ B) (f : ((ihom B).obj X) _⦋0⦌) :
    ihomObj₀Equiv A X (((MonoidalClosed.pre i).app X).app (op ⦋0⦌) f) =
      i ≫ ihomObj₀Equiv B X f := by
  rw [ihomObj₀Equiv_apply, ihomObj₀Equiv_apply]
  have h1 : lift (𝟙 A) (const (((MonoidalClosed.pre i).app X).app (op ⦋0⦌) f)) =
      lift (𝟙 A) (const f) ≫ (A ◁ (MonoidalClosed.pre i).app X) := by
    ext : 1
    · simp
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd, lift_snd_assoc, const_comp]
  have hpre : (A ◁ (MonoidalClosed.pre i).app X) ≫ (ihom.ev A).app X =
      (i ▷ ((ihom B).obj X)) ≫ (ihom.ev B).app X := by simp
  have h2 : lift (𝟙 A) (const f) ≫ (i ▷ ((ihom B).obj X)) =
      i ≫ lift (𝟙 B) (const f) := by
    ext : 1 <;> simp [comp_const]
  rw [h1, Category.assoc, hpre, ← Category.assoc, h2, Category.assoc]

private lemma const_one_eq_σ_zero :
    SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
  ext i; fin_cases i <;> rfl

private lemma horn_one_zero_ι_eq_const :
    (Λ[1, (0 : Fin 1).castSucc] : (Δ[1] : SSet.{u}).Subcomplex).ι =
      const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  ext ⟨k⟩ x
  apply stdSimplex.ext
  intro j
  obtain ⟨u, hu0, hu_not⟩ := (mem_horn_iff_notMem_range x.1 (0 : Fin 1).castSucc).1 x.2
  have hu1 : u = 1 := by
    fin_cases u
    · exact absurd rfl hu0
    · rfl
  subst hu1
  have hne : stdSimplex.objEquiv x.1 j ≠ 1 := fun h ↦ hu_not ⟨j, h⟩
  have hv : stdSimplex.objEquiv x.1 j = 0 := by
    generalize h : stdSimplex.objEquiv x.1 j = val at hne ⊢
    fin_cases val
    · rfl
    · exact absurd rfl hne
  exact hv

private lemma uncurry_app_edge_eq_ihomObj₀Equiv {X : SSet.{u}} {n : ℕ}
    (t : (∂Δ[n] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (v : (∂Δ[n] : SSet.{u}) _⦋0⦌) :
    (MonoidalClosed.uncurry t).app (op ⦋1⦌)
      ((stdSimplex.edge 1 0 1 (Fin.zero_le _), (∂Δ[n] : SSet.{u}).σ 0 v) :
        ((Δ[1] : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u})) _⦋1⦌) =
      yonedaEquiv (ihomObj₀Equiv (Δ[1] : SSet.{u}) X (t.app (op ⦋0⦌) v)) := by
  let p : ((Δ[1] : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u})) _⦋1⦌ :=
    (stdSimplex.edge 1 0 1 (Fin.zero_le _), (∂Δ[n] : SSet.{u}).σ 0 v)
  change ((Δ[1] ◁ t) ≫ (ihom.ev (Δ[1] : SSet.{u})).app X).app (op ⦋1⦌) p = _
  rw [SSet.comp_app, CategoryTheory.comp_apply]
  have h2 : (Δ[1] ◁ t).app (op ⦋1⦌) p =
      (stdSimplex.edge 1 0 1 (Fin.zero_le _),
        ((ihom (Δ[1] : SSet.{u})).obj X).σ 0 (t.app (op ⦋0⦌) v)) := by
    refine Prod.ext rfl ?_
    exact NatTrans.naturality_apply t (SimplexCategory.σ (0 : Fin 1)).op v
  rw [h2, ihomObj₀Equiv_apply, yonedaEquiv_comp]
  have h4 : (lift (𝟙 Δ[1]) (const (t.app (op ⦋0⦌) v))).app (op ⦋1⦌)
      (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) =
      (stdSimplex.edge 1 0 1 (Fin.zero_le _),
        ((ihom (Δ[1] : SSet.{u})).obj X).σ 0 (t.app (op ⦋0⦌) v)) := by
    refine Prod.ext (stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl) ?_
    rw [lift_app_apply, const_app, const_one_eq_σ_zero]; rfl
  exact (congrArg (((ihom.ev (Δ[1] : SSet.{u})).app X).app (op ⦋1⦌)) h4).symm

/-- For any categorical fibration `p : X ⟶ Y` over a quasicategory `Y`, the canonical comparison
`isoSubcomplex X ⟶ pullback p (isoEv₀ Y)` has the right lifting property against all monomorphisms.
-/
theorem rlp_monomorphisms_isoPullbackEv₀ {E B : SSet.{u}} [Quasicategory B]
    (p : E ⟶ B) [CategoricalFibration p] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.lift (isoEv₀ E) (isoSubcomplexMap p) (isoSubcomplexMap_isoEv₀ p).symm) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t b} sq ↦ ?_⟩
  let bX : (Δ[n] : SSet.{u}) ⟶ E := b ≫ pullback.fst p (isoEv₀ B)
  let bY : (Δ[n] : SSet.{u}) ⟶ (isoSubcomplex B : SSet.{u}) := b ≫ pullback.snd p (isoEv₀ B)
  have htbX : t ≫ isoEv₀ E = ∂Δ[n].ι ≫ bX := by
    simpa [bX] using congrArg (· ≫ pullback.fst p (isoEv₀ B)) sq.w
  have htbY : t ≫ isoSubcomplexMap p = ∂Δ[n].ι ≫ bY := by
    simpa [bY] using congrArg (· ≫ pullback.snd p (isoEv₀ B)) sq.w
  have hbXY : bX ≫ p = bY ≫ isoEv₀ B := by
    simp [bX, bY, pullback.condition]
  obtain _ | k := n
  · -- `n = 0`: lift the equivalence `bY` at `bX` via `CategoricalFibration p`
    let x₀ : E _⦋0⦌ := yonedaEquiv bX
    let fY : ((ihom (Δ[1] : SSet.{u})).obj B) _⦋0⦌ :=
      (isoSubcomplex B).ι.app (op ⦋0⦌) (yonedaEquiv bY)
    let eY : B.Edge (p.app (op ⦋0⦌) x₀)
        (B.δ 0 (yonedaEquiv (ihomObj₀Equiv (Δ[1] : SSet.{u}) B fY))) :=
      (Edge.mk' (yonedaEquiv (ihomObj₀Equiv (Δ[1] : SSet.{u}) B fY))).ofEq (by
        have hpx : p.app (op ⦋0⦌) x₀ = (isoEv₀ B).app (op ⦋0⦌) (yonedaEquiv bY) := by
          rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, hbXY]
        rw [hpx]
        change B.δ 1 (yonedaEquiv (ihomObj₀Equiv (Δ[1] : SSet.{u}) B fY)) =
          (evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) B).app (op ⦋0⦌) fY
        rw [evalAt_app_zero]
        have hδ1 : stdSimplex.δ (1 : Fin 2) =
            yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
          apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        have h1 := congrArg yonedaEquiv
          (stdSimplex.δ_comp_yonedaEquiv_symm
            (yonedaEquiv (ihomObj₀Equiv (Δ[1] : SSet.{u}) B fY)) 1)
        rw [Equiv.symm_apply_apply, hδ1, yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply] at h1
        exact h1.symm) rfl
    have heY : eY.IsEquivalence :=
      (Edge.isEquivalence_ofEq_iff _ _).2
        ((mem_fullEnhancedSubcategory_obj_zero_iff _ fY).1 (yonedaEquiv bY).2)
    obtain ⟨_, eX, heX, hpeX⟩ := CategoricalFibration.exists_isEquivalence_lift (p := p) x₀ eY heY
    let fX₀ : ((ihom (Δ[1] : SSet.{u})).obj E) _⦋0⦌ :=
      (ihomObj₀Equiv (Δ[1] : SSet.{u}) E).symm (yonedaEquiv.symm eX.edge)
    have hfX₀_mem : fX₀ ∈ (isoSubcomplex E).obj (op ⦋0⦌) := by
      dsimp only [isoSubcomplex]
      rw [mem_fullEnhancedSubcategory_obj_zero_iff]
      exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := eX) (by simp [fX₀])).2 heX
    let l : Δ[0] ⟶ (isoSubcomplex E : SSet.{u}) := yonedaEquiv.symm ⟨fX₀, hfX₀_mem⟩
    have hinit0 : IsInitial (∂Δ[0] : SSet.{u}) :=
      Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso boundary_zero).symm
    refine ⟨⟨{ l := l, fac_left := hinit0.hom_ext _ _, fac_right := ?_ }⟩⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply yonedaEquiv.injective; rw [yonedaEquiv_comp]
      simp only [l, Equiv.apply_symm_apply]
      change (evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) E).app (op ⦋0⦌) fX₀ = x₀
      rw [evalAt_app_zero]
      dsimp only [fX₀]; rw [Equiv.apply_symm_apply]
      have hδ1 : stdSimplex.δ (1 : Fin 2) =
          yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      have h1 := congrArg yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm eX.edge 1)
      rw [hδ1, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
      exact h1.trans eX.src_eq
    · rw [Category.assoc, pullback.lift_snd]
      apply yonedaEquiv.injective; rw [yonedaEquiv_comp]
      apply Subtype.ext
      simp only [l, Equiv.apply_symm_apply]
      change ((ihom Δ[1]).map p).app (op ⦋0⦌) fX₀ = fY
      apply (ihomObj₀Equiv (Δ[1] : SSet.{u}) B).injective
      rw [ihomObj₀Equiv_ihom_map_app Δ[1]]
      apply yonedaEquiv.injective; rw [yonedaEquiv_comp]
      dsimp only [fX₀]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hpeX
  · -- `n = k + 1 ≥ 1`: apply `exists_lift_unionProd_zero` directly since `Λ[1, 0] = {0}`
    let U₀ : ((Δ[1] : SSet.{u}) ⊗ Δ[k + 1]).Subcomplex :=
      Subcomplex.unionProd.{u} Λ[1, (0 : Fin 1).castSucc] ∂Δ[k + 1]
    let P₀ := Subcomplex.unionProd.pushoutObjObj.{u} Λ[1, (0 : Fin 1).castSucc] ∂Δ[k + 1]
    let t_un : (Δ[1] : SSet.{u}) ⊗ (∂Δ[k + 1] : SSet.{u}) ⟶ E :=
      MonoidalClosed.uncurry (t ≫ (isoSubcomplex E).ι)
    let b_un : (Λ[1, (0 : Fin 1).castSucc] : SSet.{u}) ⊗ Δ[k + 1] ⟶ E :=
      snd (Λ[1, (0 : Fin 1).castSucc] : SSet.{u}) Δ[k + 1] ≫ bX
    have hconst_w (K : SSet.{u}) : (Λ[1, (0 : Fin 1).castSucc].ι ▷ K) =
        snd (Λ[1, (0 : Fin 1).castSucc] : SSet.{u}) K ≫
          lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 K) := by
      ext : 1
      · rw [Category.assoc, lift_fst, whiskerRight_fst, horn_one_zero_ι_eq_const,
          comp_const, comp_const]
      · simp
    have h_agree :
        (Λ[1, (0 : Fin 1).castSucc].ι ▷ (∂Δ[k + 1] : SSet.{u})) ≫ t_un =
        ((Λ[1, (0 : Fin 1).castSucc] : SSet.{u}) ◁ ∂Δ[k + 1].ι) ≫ b_un := by
      rw [hconst_w, Category.assoc]
      have hev : lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫ t_un =
          t ≫ isoEv₀ E := by
        simpa [t_un, isoEv₀] using
          (curry_evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) t_un).symm
      rw [hev, htbX]; simp [b_un]
    let w : P₀.pt ⟶ E := P₀.isPushout.desc t_un b_un h_agree
    let W' : (Δ[1] : SSet.{u}) ⊗ Δ[k + 1] ⟶ B :=
      MonoidalClosed.uncurry (bY ≫ (isoSubcomplex B).ι)
    have hcomm : w ≫ p = P₀.ι ≫ W' := by
      refine P₀.isPushout.hom_ext ?_ ?_
      · have hinl : P₀.inl ≫ w = t_un := P₀.isPushout.inl_desc t_un b_un h_agree
        rw [← Category.assoc, hinl, ← Category.assoc, P₀.inl_ι]
        have ht1 : t_un ≫ p =
            MonoidalClosed.uncurry (t ≫ (isoSubcomplex E).ι ≫ (ihom Δ[1]).map p) := by
          dsimp only [t_un]; rw [← Category.assoc, uncurry_natural_right]
        rw [ht1, ← isoSubcomplexMap_ι, ← Category.assoc, htbY, Category.assoc]
        change _ = (Δ[1] ◁ ∂Δ[k + 1].ι) ≫ W'
        simp [W', uncurry_natural_left]
      · have hinr : P₀.inr ≫ w = b_un := P₀.isPushout.inr_desc t_un b_un h_agree
        rw [← Category.assoc, hinr, ← Category.assoc, P₀.inr_ι]
        change b_un ≫ p = (Λ[1, (0 : Fin 1).castSucc].ι ▷ Δ[k + 1]) ≫ W'
        rw [hconst_w, Category.assoc]
        have hev : lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫ W' =
            bY ≫ isoEv₀ B := by
          simpa [W', isoEv₀] using
            (curry_evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) W').symm
        rw [Category.assoc (snd _ _), hev, ← hbXY]
    have hw : ∀ v : Δ[k + 1] _⦋0⦌,
        (Edge.mk' (w.app (op ⦋1⦌)
          (unionProdInitEdge.{u} (Or.inr (Nat.succ_pos k)) v))).IsEquivalence := by
      intro v
      let v' : (∂Δ[k + 1] : SSet.{u}) _⦋0⦌ := ⟨v, vertex_mem_boundary_of_pos (Nat.succ_pos k) v⟩
      let p₁ : ((Δ[1] : SSet.{u}) ⊗ (∂Δ[k + 1] : SSet.{u})) _⦋1⦌ :=
        (stdSimplex.edge 1 0 1 (Fin.zero_le _), (∂Δ[k + 1] : SSet.{u}).σ 0 v')
      have hinl : P₀.inl.app (op ⦋1⦌) p₁ =
          unionProdInitEdge.{u} (Or.inr (Nat.succ_pos k)) v := Subtype.ext rfl
      have hval : w.app (op ⦋1⦌) (unionProdInitEdge.{u} (Or.inr (Nat.succ_pos k)) v) =
          t_un.app (op ⦋1⦌) p₁ := by
        rw [← hinl]
        exact congrArg (fun f : (Δ[1] : SSet.{u}) ⊗ (∂Δ[k + 1] : SSet.{u}) ⟶ E ↦ f.app (op ⦋1⦌) p₁)
          (P₀.isPushout.inl_desc t_un b_un h_agree)
      rw [hval, uncurry_app_edge_eq_ihomObj₀Equiv (t ≫ (isoSubcomplex E).ι) v']
      exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (t.app (op ⦋0⦌) v').2
    obtain ⟨W, hW_left, hW_right⟩ :=
      exists_lift_unionProd_zero p (Or.inr (Nat.succ_pos k)) w W' hcomm hw
    have hW_left' : P₀.ι ≫ W = w := hW_left
    let l' : Δ[k + 1] ⟶ (ihom (Δ[1] : SSet.{u})).obj E := MonoidalClosed.curry W
    have hl'_boundary : ∂Δ[k + 1].ι ≫ l' = t ≫ (isoSubcomplex E).ι := by
      apply MonoidalClosed.uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have h1 := congrArg (P₀.inl ≫ ·) hW_left'
      rw [← Category.assoc, P₀.inl_ι] at h1
      exact h1.trans (P₀.isPushout.inl_desc t_un b_un h_agree)
    have hl'_mem : Subcomplex.range l' ≤ isoSubcomplex E := by
      dsimp only [isoSubcomplex]
      rw [range_le_fullEnhancedSubcategory_iff]
      intro v
      let v' : (∂Δ[k + 1] : SSet.{u}) _⦋0⦌ := ⟨v, vertex_mem_boundary_of_pos (Nat.succ_pos k) v⟩
      have hlv : l'.app (op ⦋0⦌) v = (t ≫ (isoSubcomplex E).ι).app (op ⦋0⦌) v' := by
        rw [← hl'_boundary]; rfl
      rw [hlv]
      exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (t.app (op ⦋0⦌) v').2
    let l : Δ[k + 1] ⟶ (isoSubcomplex E : SSet.{u}) := Subcomplex.lift l' hl'_mem
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← cancel_mono (isoSubcomplex E).ι, Category.assoc, Subcomplex.lift_ι]
      exact hl'_boundary
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        change l ≫ (isoSubcomplex E).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) E = bX
        rw [← Category.assoc, Subcomplex.lift_ι]
        dsimp only [l']; rw [curry_evalAt]
        have h2' : (Λ[1, (0 : Fin 1).castSucc].ι ▷ Δ[k + 1]) ≫ W = b_un := by
          have h2 := congrArg (P₀.inr ≫ ·) hW_left'
          rw [← Category.assoc, P₀.inr_ι] at h2
          exact h2.trans (P₀.isPushout.inr_desc t_un b_un h_agree)
        let v₀Λ : (Λ[1, (0 : Fin 1).castSucc] : SSet.{u}) _⦋0⦌ :=
          ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 2), by
            rw [mem_horn_iff_notMem_range]
            refine ⟨1, by decide, fun ⟨j, hj⟩ ↦ by
              fin_cases j; exact absurd (congrArg Fin.val hj) (by decide)⟩⟩
        have hsec : lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[k + 1]) =
            lift (const v₀Λ) (𝟙 Δ[k + 1]) ≫ (Λ[1, (0 : Fin 1).castSucc].ι ▷ Δ[k + 1]) := by
          ext : 1
          · rw [lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc,
              horn_one_zero_ι_eq_const, comp_const]
          · simp
        rw [hsec, Category.assoc, h2']; simp [b_un]
      · rw [Category.assoc, pullback.lift_snd, ← cancel_mono (isoSubcomplex B).ι, Category.assoc,
          isoSubcomplexMap_ι, ← Category.assoc, Subcomplex.lift_ι]
        apply MonoidalClosed.uncurry_injective
        rw [uncurry_natural_right, uncurry_curry]
        exact hW_right

private lemma stdSimplex_zero_eq {n : ℕ} (x y : (Δ[0] : SSet.{u}) _⦋n⦌) : x = y :=
  stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm

private lemma categoricalFibration_from_quasicategory_to_zero (Z : SSet.{u}) [Quasicategory Z] :
    CategoricalFibration (stdSimplex.isTerminalObj₀.from Z) where
  mem := ((quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance).mem
  exists_isEquivalence_lift x₀ _ _ _ :=
    ⟨x₀, Edge.id x₀, Edge.isEquivalence_id x₀, stdSimplex_zero_eq _ _⟩

/-- For any quasicategory `Z`, evaluation `isoEv₀ Z : isoSubcomplex Z ⟶ Z` has the right lifting
property against all monomorphisms. -/
theorem rlp_monomorphisms_isoEv₀ (Z : SSet.{u}) [Quasicategory Z] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (isoEv₀ Z) := by
  have : CategoricalFibration (stdSimplex.isTerminalObj₀.from Z) :=
    categoricalFibration_from_quasicategory_to_zero Z
  have h1 := rlp_monomorphisms_isoPullbackEv₀ (stdSimplex.isTerminalObj₀.from Z)
  have hterm : IsTerminal (isoSubcomplex (Δ[0] : SSet.{u}) : SSet.{u}) := by
    refine IsTerminal.ofUniqueHom (fun A ↦
      Subcomplex.lift (curry (stdSimplex.isTerminalObj₀.from _))
        ((range_le_fullEnhancedSubcategory_iff _ _).2 fun _ ↦
          (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _)
            (e' := Edge.id (stdSimplex.obj₀Equiv.symm 0))
            (stdSimplex_zero_eq _ _)).2 (Edge.isEquivalence_id _))) ?_
    intro A m
    rw [← cancel_mono (isoSubcomplex Δ[0]).ι]
    apply MonoidalClosed.uncurry_injective
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso (isoEv₀ (Δ[0] : SSet.{u})) := isIso_of_isTerminal hterm stdSimplex.isTerminalObj₀ _
  have : IsIso (pullback.fst (stdSimplex.isTerminalObj₀.from Z) (isoEv₀ Δ[0])) :=
    (IsPullback.of_hasPullback (stdSimplex.isTerminalObj₀.from Z) (isoEv₀ Δ[0])).isIso_fst_of_isIso
  rw [← pullback.lift_fst (isoEv₀ Z) (isoSubcomplexMap (stdSimplex.isTerminalObj₀.from Z))
    (isoSubcomplexMap_isoEv₀ _).symm]
  exact comp_mem _ _ _ h1 (of_isIso _ _)

private noncomputable def edgeToIsoSubcomplex {K C : SSet.{u}} [Quasicategory C]
    {f₀ f₁ : ((ihom K).obj C) _⦋0⦌} (e : ((ihom K).obj C).Edge f₀ f₁) (he : e.IsEquivalence) :
    K ⟶ (isoSubcomplex C : SSet.{u}) :=
  Subcomplex.lift
    (MonoidalClosed.curry ((β_ Δ[1] K).hom ≫ (K ◁ yonedaEquiv.symm e.edge) ≫ (ihom.ev K).app C))
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun k ↦ by
      have hevk := (Edge.isEquivalence_ihom_iff e).1 he k
      refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := e.map (evalAt k C)) ?_).2
        hevk
      let raw : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
        MonoidalClosed.curry ((β_ Δ[1] K).hom ≫ (K ◁ yonedaEquiv.symm e.edge) ≫ (ihom.ev K).app C)
      change yonedaEquiv (ihomObj₀Equiv Δ[1] C (raw.app (op ⦋0⦌) k)) =
        (evalAt k C).app (op ⦋1⦌) e.edge
      rw [← Equiv.apply_symm_apply yonedaEquiv e.edge, ← yonedaEquiv_comp, evalAt_eq,
        ← Category.assoc]
      congr 1
      rw [ihomObj₀Equiv_apply]
      have htk : (const (raw.app (op ⦋0⦌) k) : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C) =
          const k ≫ raw := (const_comp k raw).symm
      rw [htk]
      have hl : lift (𝟙 Δ[1]) (const k ≫ raw) ≫ (ihom.ev Δ[1]).app C =
          lift (𝟙 Δ[1]) (const k) ≫ MonoidalClosed.uncurry raw := by
        rw [show MonoidalClosed.uncurry raw = (Δ[1] ◁ raw) ≫ (ihom.ev Δ[1]).app C from rfl,
          ← Category.assoc]
        exact congrArg (· ≫ (ihom.ev Δ[1]).app C)
          (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      rw [hl]
      dsimp only [raw]; rw [uncurry_curry]
      have hmid : lift (𝟙 Δ[1]) (const k) ≫ (β_ Δ[1] K).hom ≫ (K ◁ yonedaEquiv.symm e.edge) =
          yonedaEquiv.symm e.edge ≫ lift (const k) (𝟙 ((ihom K).obj C)) := by
        ext : 1 <;> simp
      rw [← Category.assoc, ← Category.assoc, Category.assoc (lift (𝟙 Δ[1]) (const k)), hmid])

private lemma edgeToIsoSubcomplex_ι {K C : SSet.{u}} [Quasicategory C]
    {f₀ f₁ : ((ihom K).obj C) _⦋0⦌} (e : ((ihom K).obj C).Edge f₀ f₁) (he : e.IsEquivalence) :
    edgeToIsoSubcomplex e he ≫ (isoSubcomplex C).ι =
      MonoidalClosed.curry ((β_ Δ[1] K).hom ≫ (K ◁ yonedaEquiv.symm e.edge) ≫ (ihom.ev K).app C) :=
  Subcomplex.lift_ι _ _

private lemma edgeToIsoSubcomplex_isoEv₀ {K C : SSet.{u}} [Quasicategory C]
    {f₀ f₁ : ((ihom K).obj C) _⦋0⦌} (e : ((ihom K).obj C).Edge f₀ f₁) (he : e.IsEquivalence) :
    edgeToIsoSubcomplex e he ≫ isoEv₀ C = ihomObj₀Equiv K C f₀ := by
  dsimp only [isoEv₀]
  rw [← Category.assoc, edgeToIsoSubcomplex_ι, curry_evalAt, ihomObj₀Equiv_apply]
  have hδ1 : stdSimplex.δ (1 : Fin 2) =
      yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  have hsrc : yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ yonedaEquiv.symm e.edge =
      yonedaEquiv.symm f₀ := by
    rw [← hδ1, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
  have hmid : lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 K) ≫ (β_ Δ[1] K).hom ≫
      (K ◁ yonedaEquiv.symm e.edge) = lift (𝟙 K) (const f₀) := by
    ext : 1
    · simp
    · simp only [Category.assoc, braiding_hom_snd_assoc, whiskerLeft_snd, lift_fst_assoc,
        lift_snd, const_eq_terminal_comp, hsrc]
  calc lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 K) ≫
        (β_ Δ[1] K).hom ≫ (K ◁ yonedaEquiv.symm e.edge) ≫ (ihom.ev K).app C
      = (lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 K) ≫
          (β_ Δ[1] K).hom ≫ (K ◁ yonedaEquiv.symm e.edge)) ≫ (ihom.ev K).app C := by
        simp only [Category.assoc]
    _ = lift (𝟙 K) (const f₀) ≫ (ihom.ev K).app C := by rw [hmid]

/-- **Pullback-Hom Stability of Categorical Fibrations**: if `i : A ⟶ B` is a monomorphism and
`p : X ⟶ Y` is a categorical fibration over a quasicategory `Y`, then the pullback-hom `sq₁₃.π`
is a categorical fibration. -/
theorem categoricalFibration_pullbackObjObjπ {A B X Y : SSet.{u}} [Quasicategory Y]
    {i : A ⟶ B} [Mono i] {p : X ⟶ Y} [CategoricalFibration p]
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj i p) :
    CategoricalFibration sq₁₃.π where
  mem := (innerFibration_pullbackObjObjπ sq₁₃).mem
  exists_isEquivalence_lift f₀ {g₁} e he := by
    have : Quasicategory X := quasicategory_of_innerFibration p
    let f₀' : ((ihom B).obj X) _⦋0⦌ := f₀
    let f₀A : ((ihom A).obj X) _⦋0⦌ := sq₁₃.fst.app (op ⦋0⦌) (sq₁₃.π.app (op ⦋0⦌) f₀)
    let g₁A : ((ihom A).obj X) _⦋0⦌ := sq₁₃.fst.app (op ⦋0⦌) g₁
    let f₀B : ((ihom B).obj Y) _⦋0⦌ := sq₁₃.snd.app (op ⦋0⦌) (sq₁₃.π.app (op ⦋0⦌) f₀)
    let g₁B : ((ihom B).obj Y) _⦋0⦌ := sq₁₃.snd.app (op ⦋0⦌) g₁
    let eA : ((ihom A).obj X).Edge f₀A g₁A := e.map sq₁₃.fst
    let eB : ((ihom B).obj Y).Edge f₀B g₁B := e.map sq₁₃.snd
    have heA : eA.IsEquivalence := he.map sq₁₃.fst
    have heB : eB.IsEquivalence := he.map sq₁₃.snd
    let tA : A ⟶ (isoSubcomplex X : SSet.{u}) := edgeToIsoSubcomplex eA heA
    let bB : B ⟶ (isoSubcomplex Y : SSet.{u}) := edgeToIsoSubcomplex eB heB
    let f₀_map : B ⟶ X := ihomObj₀Equiv B X f₀'
    have htA_ev₀ : tA ≫ isoEv₀ X = i ≫ f₀_map := by
      dsimp only [tA]; rw [edgeToIsoSubcomplex_isoEv₀]
      have hf0A : f₀A = ((pre i).app X).app (op ⦋0⦌) f₀' := by
        dsimp only [f₀A, f₀']; rw [← CategoryTheory.comp_apply, ← SSet.comp_app, sq₁₃.π_fst]; rfl
      rw [hf0A, ihomObj₀Equiv_pre_app]
    have hbB_ev₀ : bB ≫ isoEv₀ Y = f₀_map ≫ p := by
      dsimp only [bB]; rw [edgeToIsoSubcomplex_isoEv₀]
      have hf0B : f₀B = ((ihom B).map p).app (op ⦋0⦌) f₀' := by
        dsimp only [f₀B, f₀']; rw [← CategoryTheory.comp_apply, ← SSet.comp_app, sq₁₃.π_snd]; rfl
      rw [hf0B, ihomObj₀Equiv_ihom_map_app]
    have htA_bB : tA ≫ isoSubcomplexMap p = i ≫ bB := by
      dsimp only [tA, bB]
      rw [← cancel_mono (isoSubcomplex Y).ι, Category.assoc, isoSubcomplexMap_ι,
        ← Category.assoc, edgeToIsoSubcomplex_ι, Category.assoc, edgeToIsoSubcomplex_ι]
      apply MonoidalClosed.uncurry_injective
      rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry]
      have heAB : yonedaEquiv.symm eA.edge ≫ (ihom A).map p =
          yonedaEquiv.symm eB.edge ≫ (pre i).app Y := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact congrArg (fun φ : sq₁₃.pt ⟶ (MonoidalClosed.internalHom.obj (op A)).obj Y ↦
          φ.app (op ⦋1⦌) e.edge) sq₁₃.isPullback.w
      have hnat : (A ◁ (ihom A).map p) ≫ (ihom.ev A).app Y = (ihom.ev A).app X ≫ p :=
        (ihom.ev A).naturality p
      have hpre : (A ◁ (pre i).app Y) ≫ (ihom.ev A).app Y =
          (i ▷ (ihom B).obj Y) ≫ (ihom.ev B).app Y := by simp
      calc (β_ Δ[1] A).hom ≫ (A ◁ yonedaEquiv.symm eA.edge) ≫ (ihom.ev A).app X ≫ p
          = (β_ Δ[1] A).hom ≫ (A ◁ (yonedaEquiv.symm eA.edge ≫ (ihom A).map p)) ≫
              (ihom.ev A).app Y := by rw [whiskerLeft_comp, Category.assoc, hnat]
        _ = (β_ Δ[1] A).hom ≫ (A ◁ (yonedaEquiv.symm eB.edge ≫ (pre i).app Y)) ≫
              (ihom.ev A).app Y := by rw [heAB]
        _ = (Δ[1] ◁ i) ≫ (β_ Δ[1] B).hom ≫ (B ◁ yonedaEquiv.symm eB.edge) ≫
              (ihom.ev B).app Y := by
            rw [whiskerLeft_comp, Category.assoc, hpre]
            simp only [← Category.assoc]
            exact congrArg (· ≫ (ihom.ev B).app Y)
              (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    let q := pullback.lift (isoEv₀ X) (isoSubcomplexMap p) (isoSubcomplexMap_isoEv₀ p).symm
    have : HasLiftingProperty i q := (rlp_monomorphisms_isoPullbackEv₀ p) i inferInstance
    let bPB : B ⟶ pullback p (isoEv₀ Y) := pullback.lift f₀_map bB hbB_ev₀.symm
    have hsq : CommSq tA i q bPB := ⟨by
      apply pullback.hom_ext
      · simp [q, bPB, htA_ev₀]
      · simp [q, bPB, htA_bB]⟩
    let l : B ⟶ (isoSubcomplex X : SSet.{u}) := hsq.lift
    have hl_left : i ≫ l = tA := hsq.fac_left
    have hl_ev₀ : l ≫ isoEv₀ X = f₀_map := by
      have h := congrArg (· ≫ pullback.fst (f := p) (g := isoEv₀ Y)) hsq.fac_right
      dsimp only [q, bPB] at h
      rwa [Category.assoc, pullback.lift_fst, pullback.lift_fst] at h
    have hl_iso : l ≫ isoSubcomplexMap p = bB := by
      have h := congrArg (· ≫ pullback.snd (f := p) (g := isoEv₀ Y)) hsq.fac_right
      dsimp only [q, bPB] at h
      rwa [Category.assoc, pullback.lift_snd, pullback.lift_snd] at h
    let e'_hom : Δ[1] ⟶ (ihom B).obj X :=
      MonoidalClosed.curry ((β_ B Δ[1]).hom ≫ MonoidalClosed.uncurry (l ≫ (isoSubcomplex X).ι))
    have he'_src : ((ihom B).obj X).δ 1 (yonedaEquiv e'_hom) = f₀ := by
      apply (ihomObj₀Equiv B X).injective
      change ihomObj₀Equiv B X (yonedaEquiv (stdSimplex.δ 1 ≫ e'_hom)) = f₀_map
      have hδ1 : stdSimplex.δ 1 = yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [hδ1, ihomObj₀Equiv_apply]
      have h1 : lift (𝟙 B) (const (yonedaEquiv (yonedaEquiv.symm
          (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ e'_hom))) ≫ (ihom.ev B).app X =
          lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
            MonoidalClosed.uncurry e'_hom := by
        rw [show MonoidalClosed.uncurry e'_hom = (B ◁ e'_hom) ≫ (ihom.ev B).app X from rfl,
          ← Category.assoc]
        refine congrArg (· ≫ (ihom.ev B).app X) (CartesianMonoidalCategory.hom_ext _ _
          (by simp)
          (by simp only [Category.assoc, lift_snd, lift_snd_assoc, whiskerLeft_snd,
              const_eq_terminal_comp, Equiv.symm_apply_apply]))
      rw [h1]; dsimp only [e'_hom]; rw [uncurry_curry]
      have h2 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ (β_ B Δ[1]).hom =
          lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 B) := by ext : 1 <;> simp
      rw [← Category.assoc, h2]
      have h3 : lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 B) ≫
          MonoidalClosed.uncurry (l ≫ (isoSubcomplex X).ι) = l ≫ isoEv₀ X := by
        simpa [isoEv₀] using
          (curry_evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
            (MonoidalClosed.uncurry (l ≫ (isoSubcomplex X).ι))).symm
      rw [h3, hl_ev₀]
    let e' : ((ihom B).obj X).Edge f₀ (((ihom B).obj X).δ 0 (yonedaEquiv e'_hom)) :=
      (Edge.mk' (yonedaEquiv e'_hom)).ofEq he'_src rfl
    have he'_eq : e'.IsEquivalence := by
      refine (Edge.isEquivalence_ihom_iff e').2 fun b ↦ ?_
      refine (Edge.isEquivalence_iff_of_edge_eq (e := e'.map (evalAt b X))
        (e' := Edge.mk' (yonedaEquiv (ihomObj₀Equiv Δ[1] X
          ((l ≫ (isoSubcomplex X).ι).app (op ⦋0⦌) b))))
        ?_).2 ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (l.app (op ⦋0⦌) b).2)
      change (evalAt b X).app (op ⦋1⦌) (yonedaEquiv e'_hom) =
        yonedaEquiv (ihomObj₀Equiv Δ[1] X ((l ≫ (isoSubcomplex X).ι).app (op ⦋0⦌) b))
      rw [← yonedaEquiv_comp]
      congr 1
      rw [evalAt_eq, ← Category.assoc, ihomObj₀Equiv_apply]
      have hlb : (const ((l ≫ (isoSubcomplex X).ι).app (op ⦋0⦌) b) :
            Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X) =
          const b ≫ l ≫ (isoSubcomplex X).ι := (const_comp b _).symm
      rw [hlb]
      have h1 : lift (𝟙 Δ[1]) (const b ≫ l ≫ (isoSubcomplex X).ι) ≫
            (ihom.ev Δ[1]).app X =
          lift (𝟙 Δ[1]) (const b) ≫ MonoidalClosed.uncurry (l ≫ (isoSubcomplex X).ι) := by
        rw [show MonoidalClosed.uncurry (l ≫ (isoSubcomplex X).ι) =
          (Δ[1] ◁ (l ≫ (isoSubcomplex X).ι)) ≫ (ihom.ev Δ[1]).app X from rfl]
        have h1' : lift (𝟙 Δ[1]) (const b ≫ l ≫ (isoSubcomplex X).ι) =
            lift (𝟙 Δ[1]) (const b) ≫ (Δ[1] ◁ (l ≫ (isoSubcomplex X).ι)) := by
          ext : 1 <;> simp
        rw [h1', Category.assoc]
      have h2 : e'_hom ≫ lift (const b) (𝟙 ((ihom B).obj X)) ≫ (ihom.ev B).app X =
          lift (const b) (𝟙 Δ[1]) ≫ MonoidalClosed.uncurry e'_hom := by
        rw [show MonoidalClosed.uncurry e'_hom = (B ◁ e'_hom) ≫ (ihom.ev B).app X from rfl,
          ← Category.assoc]
        have h2' : e'_hom ≫ lift (const b) (𝟙 ((ihom B).obj X)) =
            lift (const b) (𝟙 Δ[1]) ≫ (B ◁ e'_hom) := by ext : 1 <;> simp [comp_const]
        rw [← Category.assoc, h2']
      dsimp only [Opposite.unop_op]
      rw [Category.assoc, h1, h2]; dsimp only [e'_hom]; rw [uncurry_curry, ← Category.assoc]
      have h3' : lift (const b) (𝟙 Δ[1]) ≫ (β_ B Δ[1]).hom =
          lift (𝟙 Δ[1]) (const b) := by
        ext : 1 <;> simp
      rw [h3']
    have he'_proj : sq₁₃.π.app (op ⦋1⦌) e'.edge = e.edge := by
      change sq₁₃.π.app (op ⦋1⦌) (yonedaEquiv e'_hom) = e.edge
      let e'_hom' : Δ[1] ⟶ (MonoidalClosed.internalHom.obj (op B)).obj X := e'_hom
      have hmap : e'_hom' ≫ sq₁₃.π = yonedaEquiv.symm e.edge := by
        refine sq₁₃.isPullback.hom_ext ?_ ?_
        · rw [Category.assoc, sq₁₃.π_fst]
          apply MonoidalClosed.uncurry_injective
          change MonoidalClosed.uncurry (e'_hom ≫ (pre i).app X) = _
          rw [uncurry_pre_app]
          dsimp only [e'_hom]; rw [uncurry_curry]
          have h1 : (i ▷ Δ[1]) ≫ (β_ B Δ[1]).hom = (β_ A Δ[1]).hom ≫ (Δ[1] ◁ i) := by
            ext : 1 <;> simp
          rw [← Category.assoc, h1, Category.assoc, ← uncurry_natural_left, ← Category.assoc,
            hl_left, show tA ≫ (isoSubcomplex X).ι = _ from edgeToIsoSubcomplex_ι _ _,
            uncurry_curry]
          have hbr : (β_ A Δ[1]).hom ≫ (β_ Δ[1] A).hom = 𝟙 (A ⊗ Δ[1]) := by ext : 1 <;> simp
          rw [← Category.assoc, hbr, Category.id_comp]
          let gA : Δ[1] ⟶ (ihom A).obj X := yonedaEquiv.symm e.edge ≫ sq₁₃.fst
          have hA : yonedaEquiv.symm eA.edge = gA := by
            apply yonedaEquiv.injective
            rw [Equiv.apply_symm_apply]
            exact ((yonedaEquiv_comp (yonedaEquiv.symm e.edge) sq₁₃.fst).trans (by
              rw [Equiv.apply_symm_apply]; rfl)).symm
          change (A ◁ yonedaEquiv.symm eA.edge) ≫ (ihom.ev A).app X = MonoidalClosed.uncurry gA
          rw [hA]; rfl
        · rw [Category.assoc, sq₁₃.π_snd]
          apply MonoidalClosed.uncurry_injective
          change MonoidalClosed.uncurry (e'_hom ≫ (ihom B).map p) = _
          rw [uncurry_natural_right]
          dsimp only [e'_hom]
          rw [uncurry_curry, Category.assoc, ← uncurry_natural_right, Category.assoc,
            ← isoSubcomplexMap_ι, ← Category.assoc, hl_iso,
            show bB ≫ (isoSubcomplex Y).ι = _ from edgeToIsoSubcomplex_ι _ _, uncurry_curry]
          have hbr : (β_ B Δ[1]).hom ≫ (β_ Δ[1] B).hom = 𝟙 (B ⊗ Δ[1]) := by ext : 1 <;> simp
          rw [← Category.assoc, hbr, Category.id_comp]
          let gB : Δ[1] ⟶ (ihom B).obj Y := yonedaEquiv.symm e.edge ≫ sq₁₃.snd
          have hB : yonedaEquiv.symm eB.edge = gB := by
            apply yonedaEquiv.injective
            rw [Equiv.apply_symm_apply]
            exact ((yonedaEquiv_comp (yonedaEquiv.symm e.edge) sq₁₃.snd).trans (by
              rw [Equiv.apply_symm_apply]; rfl)).symm
          change (B ◁ yonedaEquiv.symm eB.edge) ≫ (ihom.ev B).app Y = MonoidalClosed.uncurry gB
          rw [hB]; rfl
      change (yonedaEquiv (e'_hom' ≫ sq₁₃.π)) = e.edge
      rw [hmap, Equiv.apply_symm_apply]
    exact ⟨_, e', he'_eq, he'_proj⟩

/-- For any monomorphism `i : A ⟶ B` and any quasicategory `Z`, precomposition
`(pre i).app Z : Fun(B, Z) ⟶ Fun(A, Z)` is a categorical fibration. -/
instance categoricalFibration_pre_of_mono {A B Z : SSet.{u}} [Quasicategory Z]
    (i : A ⟶ B) [Mono i] : CategoricalFibration ((MonoidalClosed.pre i).app Z) := by
  have : CategoricalFibration (stdSimplex.isTerminalObj₀.from Z) :=
    categoricalFibration_from_quasicategory_to_zero Z
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i
    (stdSimplex.isTerminalObj₀.from Z)
  have : CategoricalFibration sq₁₃.π := categoricalFibration_pullbackObjObjπ sq₁₃
  have hT (K : SSet.{u}) : IsTerminal ((ihom K).obj Δ[0]) :=
    IsTerminal.ofUniqueHom (fun W ↦ curry (stdSimplex.isTerminalObj₀.from _))
      (fun W m ↦ MonoidalClosed.uncurry_injective (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have : IsIso ((MonoidalClosed.internalHom.map i.op).app Δ[0]) :=
    isIso_of_isTerminal (hT B) (hT A) _
  have : IsIso sq₁₃.fst := sq₁₃.isPullback.isIso_fst_of_isIso
  let eFst := asIso sq₁₃.fst
  have hArrow : CategoryTheory.Arrow.mk ((MonoidalClosed.internalHom.map i.op).app Z) ≅
      CategoryTheory.Arrow.mk sq₁₃.π :=
    CategoryTheory.Arrow.isoMk (Iso.refl _) eFst.symm (by
      change 𝟙 _ ≫ sq₁₃.π = (MonoidalClosed.internalHom.map i.op).app Z ≫ eFst.inv
      rw [Category.id_comp, Iso.eq_comp_inv]
      exact sq₁₃.π_fst)
  exact CategoricalFibration.of_retract ⟨hArrow.hom, hArrow.inv, hArrow.hom_inv_id⟩

private lemma not_nonempty_of_isInitial {E : SSet.{u}} (hE : IsInitial E) : ¬ E.Nonempty :=
  fun ⟨x⟩ ↦ ((hE.to ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).app (op ⦋0⦌) x).2

private def isInitial_tensor_of_isInitial {E : SSet.{u}} (hE : IsInitial E) (W : SSet.{u}) :
    IsInitial (E ⊗ W) :=
  isInitialOfNotNonempty fun ⟨x⟩ ↦ not_nonempty_of_isInitial hE ⟨x.1⟩

/-- For any simplicial set `K` and any categorical fibration `p : X ⟶ Y` over a quasicategory `Y`,
postcomposition `(ihom K).map p : Fun(K, X) ⟶ Fun(K, Y)` is a categorical fibration. -/
instance categoricalFibration_ihom_map (K : SSet.{u}) {X Y : SSet.{u}} [Quasicategory Y]
    (p : X ⟶ Y) [CategoricalFibration p] : CategoricalFibration ((ihom K).map p) := by
  have hinit0 : IsInitial (⊥_ SSet.{u}) := initialIsInitial
  have : Mono (initial.to K) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d; rw [mono_iff_injective]; intro x
    exact False.elim (not_nonempty_of_isInitial hinit0
      ⟨(⊥_ SSet.{u}).map (SimplexCategory.const ⦋0⦌ d.unop 0).op x⟩)
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (initial.to K) p
  have : CategoricalFibration sq₁₃.π := categoricalFibration_pullbackObjObjπ sq₁₃
  have hT (C : SSet.{u}) : IsTerminal ((ihom (⊥_ SSet.{u})).obj C) :=
    IsTerminal.ofUniqueHom (fun W ↦ curry ((isInitial_tensor_of_isInitial hinit0 W).to C))
      (fun W m ↦ MonoidalClosed.uncurry_injective
        ((isInitial_tensor_of_isInitial hinit0 W).hom_ext _ _))
  have : IsIso ((MonoidalClosed.internalHom.obj (op (⊥_ SSet.{u}))).map p) :=
    isIso_of_isTerminal (hT X) (hT Y) _
  have : IsIso sq₁₃.snd := sq₁₃.isPullback.isIso_snd_of_isIso
  let eSnd := asIso sq₁₃.snd
  have hArrow : CategoryTheory.Arrow.mk ((MonoidalClosed.internalHom.obj (op K)).map p) ≅
      CategoryTheory.Arrow.mk sq₁₃.π :=
    CategoryTheory.Arrow.isoMk (Iso.refl _) eSnd.symm (by
      change 𝟙 _ ≫ sq₁₃.π = (MonoidalClosed.internalHom.obj (op K)).map p ≫ eSnd.inv
      rw [Category.id_comp, Iso.eq_comp_inv]
      exact sq₁₃.π_snd)
  exact CategoricalFibration.of_retract ⟨hArrow.hom, hArrow.inv, hArrow.hom_inv_id⟩

end CategoricalFibrationPullbackHom

end SSet
