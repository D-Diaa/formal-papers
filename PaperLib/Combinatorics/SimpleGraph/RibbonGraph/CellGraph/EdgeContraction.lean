module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.DartSurgery

/-!
# Combinatorial Edge-Contraction Recursion for Labeled Cell Graphs

This module proves the Tutte-style combinatorial edge-contraction recursion for the higher-genus
labeled cell-graph counts `PaperLib.CellGraph.cellGraphCount` (under standard Lean axioms),
together with the base cases `cellGraphCount 0 ![2] = 1` and `cellGraphCount 0 ![1, 1] = 1`, the
genus-`0` one-vertex Catalan evaluation `cellGraphCount 0 ![2 * m] = catalan m`, and the degree-`2`
vertex removal law `cellGraphCount g (Fin.cons 2 μ) = (∑ k, μ k) * cellGraphCount g μ`.

## Main results

* `PaperLib.CellGraph.cellGraphCount_zero_two_base`,
  `PaperLib.CellGraph.cellGraphCount_zero_one_one`: base cell-graph counts in genus `0`.
* `PaperLib.CellGraph.cellGraphCount_rec`: Tutte-style combinatorial edge-contraction recursion.
* `PaperLib.CellGraph.cellGraphCount_zero_one_even`: one-vertex genus-`0` Catalan count
  $C_{0,1}(2m) = C_m$.
* `PaperLib.CellGraph.cellGraphCount_two_head`: degree-`2` vertex removal law.

## References

* M. Mulase and M. Penkava, *Topological recursion for the Poincaré polynomial of the combinatorial
  moduli space of curves*, Adv. Math. **230** (2012), 1322–1339, Theorem 2.1.
* O. Dumitrescu, M. Mulase, B. Safnuk, and A. Sorkin, *The spectral curve of the Eynard–Orantin
  recursion via the Laplace transform*, Contemp. Math. **593** (2013), 263–315, Theorem 2.1.
-/

public section

open Finset Equiv Equiv.Perm

namespace PaperLib.CellGraph

/-! ### 1. Base Cases -/

/-- Base case: there is a unique genus-`0` one-vertex cell graph of valency `2`. -/
theorem cellGraphCount_zero_two_base : cellGraphCount 0 ![2] = 1 := by
  rw [cellGraphCount_oneVertex_even 0 1 Nat.one_pos, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b ↦ Subtype.ext <| Equiv.ext fun x ↦ ?_⟩,
    ⟨Equiv.swap (0 : Fin 2) 1, fun x ↦ by fin_cases x <;> decide,
      fun x ↦ by fin_cases x <;> decide, ?_⟩⟩
  · have ha := a.2.2.1 x; have hb := b.2.2.1 x
    fin_cases x <;> [have := a.1 0; have := a.1 1] <;> omega
  · have h1 : finRotate 2 * Equiv.swap (0 : Fin 2) 1 = 1 := by ext x; fin_cases x <;> decide
    rw [h1, TauCeti.orbitCount_one, Nat.card_fin]; decide

/-- Base case: there is a unique genus-`0` two-vertex cell graph of valencies `(1, 1)`. -/
theorem cellGraphCount_zero_one_one : cellGraphCount 0 ![1, 1] = 1 := by
  rw [cellGraphCount_def, Nat.card_eq_one_iff_unique]
  let d₀ : DartType ![1, 1] := ⟨0, ⟨0, by decide⟩⟩
  let d₁ : DartType ![1, 1] := ⟨1, ⟨0, by decide⟩⟩
  have hall : ∀ x : DartType ![1, 1], x = d₀ ∨ x = d₁ := fun ⟨i, j⟩ ↦ by
    fin_cases i
    · exact Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.lt_one_iff.mp j.2))))
    · exact Or.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.lt_one_iff.mp j.2))))
  have hne : d₀ ≠ d₁ := fun h ↦ Fin.zero_ne_one (congrArg Sigma.fst h)
  refine ⟨⟨fun a b ↦ Subtype.ext <| Equiv.ext fun x ↦ ?_⟩, ⟨Equiv.swap d₀ d₁, ?_⟩⟩
  · rcases hall x with rfl | rfl
    · rw [(hall (a.1 d₀)).resolve_left (a.2.2.2.2.1 d₀),
        (hall (b.1 d₀)).resolve_left (b.2.2.2.2.1 d₀)]
    · rw [(hall (a.1 d₁)).resolve_right (a.2.2.2.2.1 d₁),
        (hall (b.1 d₁)).resolve_right (b.2.2.2.2.1 d₁)]
  · refine ⟨by decide, fun i ↦ by fin_cases i <;> decide,
      fun x ↦ Equiv.swap_apply_self _ _ x,
      fun x hx ↦ by
        rcases hall x with rfl | rfl
        · exact hne.symm (by simpa using hx)
        · exact hne (by simpa using hx),
      ⟨fun x y ↦ by
        rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
        · exact ⟨1, rfl⟩
        · exact ⟨⟨Equiv.swap d₀ d₁, Subgroup.subset_closure (by simp)⟩, Equiv.swap_apply_left _ _⟩
        · exact ⟨⟨Equiv.swap d₀ d₁, Subgroup.subset_closure (by simp)⟩, Equiv.swap_apply_right _ _⟩
        · exact ⟨1, rfl⟩⟩, ?_⟩
    have hrot : vertexRot ![1, 1] = 1 :=
      Equiv.ext fun x ↦ by rcases hall x with rfl | rfl <;> rfl
    have horb : TauCeti.orbitCount (vertexRot ![1, 1] * Equiv.swap d₀ d₁) = 1 := by
      rw [hrot, one_mul]
      have h := TauCeti.orbitCount_swap_add_one hne
      have hcard : Nat.card (DartType ![1, 1]) = 2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]; decide
      omega
    rw [horb]; decide

/-! ### 2. Single-Component Fiber Counting (Non-Loop and Adjacent-Loop Cases) -/

private lemma permCongr_mul_eq {α β : Type*} (e : α ≃ β) (p q : Perm α) :
    e.permCongr (p * q) = e.permCongr p * e.permCongr q :=
  Equiv.ext fun _ ↦ by simp [permCongr_apply]

private lemma exists_genus_of_connected {m : ℕ} (ν : Fin m → ℕ) (hm : 0 < m)
    (hpos : ∀ i, 0 < ν i) (τ : Perm (DartType ν))
    (hinv : ∀ x, τ (τ x) = x) (hfpf : ∀ x, τ x ≠ x)
    (hpre : MulAction.IsPretransitive (Subgroup.closure {vertexRot ν, τ}) (DartType ν)) :
    ∃ g : ℕ, IsCellGraphMatching g ν τ := by
  let M : PaperLib.RibbonGraph :=
    { D := DartType ν, fintypeD := inferInstance, decidableEqD := inferInstance,
      rot := vertexRot ν, edgeRev := τ,
      isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr ⟨hinv, hfpf⟩ }
  have hconn : M.IsConnected := by
    rw [M.isConnected_iff, M.monodromyGroup_def]
    exact ⟨⟨⟨⟨0, hm⟩, ⟨0, hpos ⟨0, hm⟩⟩⟩⟩, hpre⟩
  have hV : M.vertexCount = m := M.vertexCount_eq_orbitCount.trans (orbitCount_vertexRot hpos)
  have hE : M.edgeCount = (∑ i, ν i) / 2 := by
    have h2 := M.two_mul_edgeCount
    have hcard : Fintype.card M.D = ∑ i, ν i := by
      change Fintype.card (DartType ν) = ∑ i, ν i; rw [Fintype.card_sigma]; simp
    omega
  have hF : M.faceCount = TauCeti.orbitCount (vertexRot ν * τ) :=
    M.faceCount_eq_orbitCount_mul.trans (TauCeti.orbitCount_mul_comm τ (vertexRot ν))
  have hχ : M.eulerChar =
      (m : ℤ) - ((∑ i, ν i : ℕ) : ℤ) / 2 + (TauCeti.orbitCount (vertexRot ν * τ) : ℤ) := by
    rw [M.eulerChar_def, hV, hE, hF, Int.natCast_ediv]; rfl
  have hle := hconn.eulerChar_le_two; obtain ⟨k, hk⟩ := M.even_eulerChar
  exact ⟨(1 - k).toNat, hm, hpos, hinv, hfpf, hpre, by rw [← hχ]; omega⟩

private lemma card_fiber_conj {g m : ℕ} {ν : Fin m → ℕ} (p : Perm (DartType ν))
    (hp : p.permCongr (vertexRot ν) = vertexRot ν) {d₀ d₁ d₀' d₁' : DartType ν}
    (hd : (p d₀ = d₀' ∧ p d₁ = d₁') ∨ (p d₀ = d₁' ∧ p d₁ = d₀')) :
    Nat.card {τ : Perm (DartType ν) // IsCellGraphMatching g ν τ ∧ τ d₀ = d₁} =
      Nat.card {τ : Perm (DartType ν) // IsCellGraphMatching g ν τ ∧ τ d₀' = d₁'} := by
  have hmatch : ∀ τ, IsCellGraphMatching g ν τ ↔ IsCellGraphMatching g ν (p.permCongr τ) :=
    fun τ ↦ by
      have hp' : p.symm.permCongr (vertexRot ν) = vertexRot ν :=
        calc p.symm.permCongr (vertexRot ν)
            = p.symm.permCongr (p.permCongr (vertexRot ν)) := by rw [hp]
          _ = vertexRot ν := Equiv.ext fun _ ↦ by simp
      have horb : TauCeti.orbitCount (vertexRot ν * p.permCongr τ) =
          TauCeti.orbitCount (vertexRot ν * τ) := by
        conv_lhs => rw [← hp]; rw [← permCongr_mul_eq, Equiv.orbitCount_permCongr]
      refine ⟨fun ⟨hm, hpos, hinv, hfpf, hpre, heul⟩ ↦ ⟨hm, hpos, fun x ↦ by simp [hinv],
          fun x hx ↦ hfpf (p.symm x) (by simpa [Equiv.permCongr_apply] using congrArg p.symm hx),
          by have h := pretransitive_permCongr p hpre; rwa [hp] at h, by rwa [horb]⟩,
        fun ⟨hm, hpos, hinv, hfpf, hpre, heul⟩ ↦ ⟨hm, hpos, fun x ↦ by
          have := congrArg p.symm (hinv (p x)); simpa [Equiv.permCongr_apply] using this,
          fun x hx ↦ hfpf (p x) (by simp [hx]),
          by have h := pretransitive_permCongr p.symm hpre
             have hτ : p.symm.permCongr (p.permCongr τ) = τ := Equiv.ext fun _ ↦ by simp
             rwa [hp', hτ] at h, by rwa [← horb]⟩⟩
  refine Nat.card_congr (Equiv.subtypeEquiv p.permCongr fun τ ↦ ?_)
  refine ⟨fun ⟨h, hτ⟩ ↦ ⟨(hmatch τ).mp h, ?_⟩, fun ⟨h, hτ⟩ ↦
    have hm := (hmatch τ).mpr h; ⟨hm, ?_⟩⟩
  · rcases hd with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [← h0, Equiv.permCongr_apply, p.symm_apply_apply, hτ, h1]
    · rw [← h1, Equiv.permCongr_apply, p.symm_apply_apply, ← hτ, h.2.2.1, h0]
  · rcases hd with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact p.injective (by rw [h1, ← hτ, ← h0, Equiv.permCongr_apply, p.symm_apply_apply])
    · have h10 : τ d₁ = d₀ :=
        p.injective (by rw [h0, ← hτ, ← h1, Equiv.permCongr_apply, p.symm_apply_apply])
      rw [← h10, hm.2.2.1]

private lemma card_fiber_of_single_vertex_equiv {g n m : ℕ}
    {μ : Fin (n + 1) → ℕ} {ν : Fin m → ℕ}
    (hpos : ∀ i, 0 < μ i) (hm : 0 < m) (hposν : ∀ i, 0 < ν i)
    {d₁ : DartType μ} (hd : (⟨0, ⟨0, hpos 0⟩⟩ : DartType μ) ≠ d₁)
    (e : DartType ν ≃ {x : DartType μ // x ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ x ≠ d₁}) (δ : ℕ)
    (hrot : e.permCongr (vertexRot ν) =
      TauCeti.skipPerm (vertexRot μ * Equiv.swap ⟨0, ⟨0, hpos 0⟩⟩ d₁) ⟨0, ⟨0, hpos 0⟩⟩ d₁)
    (hdrop : ∀ τ : Perm (DartType μ), (∀ x, τ (τ x) = x) → τ ⟨0, ⟨0, hpos 0⟩⟩ = d₁ →
      TauCeti.droppedCycles (vertexRot μ * τ) ⟨0, ⟨0, hpos 0⟩⟩ d₁ = δ)
    (hsum : (∑ i, ν i) + 2 = ∑ i, μ i) (hm_eq : (m : ℤ) + 1 = (n + 1 : ℤ) + (δ : ℤ))
    (v₀ : Fin m)
    (hσ0 : ∀ h : vertexRot μ ⟨0, ⟨0, hpos 0⟩⟩ ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧
        vertexRot μ ⟨0, ⟨0, hpos 0⟩⟩ ≠ d₁, (e.symm ⟨vertexRot μ ⟨0, ⟨0, hpos 0⟩⟩, h⟩).1 = v₀)
    (hσ1 : ∀ h : vertexRot μ d₁ ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ vertexRot μ d₁ ≠ d₁,
        (e.symm ⟨vertexRot μ d₁, h⟩).1 = v₀)
    (hσi0 : ∀ h : (vertexRot μ)⁻¹ ⟨0, ⟨0, hpos 0⟩⟩ ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧
        (vertexRot μ)⁻¹ ⟨0, ⟨0, hpos 0⟩⟩ ≠ d₁,
        (e.symm ⟨(vertexRot μ)⁻¹ ⟨0, ⟨0, hpos 0⟩⟩, h⟩).1 = v₀)
    (hσi1 : ∀ h : (vertexRot μ)⁻¹ d₁ ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ (vertexRot μ)⁻¹ d₁ ≠ d₁,
        (e.symm ⟨(vertexRot μ)⁻¹ d₁, h⟩).1 = v₀)
    (hlink : (vertexRot μ ⟨0, ⟨0, hpos 0⟩⟩ ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧
        vertexRot μ ⟨0, ⟨0, hpos 0⟩⟩ ≠ d₁) ∨
        (vertexRot μ d₁ ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ vertexRot μ d₁ ≠ d₁)) :
    Nat.card {τ : Perm (DartType μ) // IsCellGraphMatching g μ τ ∧ τ ⟨0, ⟨0, hpos 0⟩⟩ = d₁} =
      cellGraphCount g ν := by
  let T := transportMatching hd e
  have hpre_iff : ∀ τ : {τ : Perm (DartType μ) // (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
      τ ⟨0, ⟨0, hpos 0⟩⟩ = d₁},
      MulAction.IsPretransitive (Subgroup.closure ({vertexRot μ, τ.1} : Set (Perm _)))
          (DartType μ) ↔
        MulAction.IsPretransitive (Subgroup.closure ({vertexRot ν, (T τ).1} : Set (Perm _)))
          (DartType ν) := fun τ ↦ by
    let σ' := TauCeti.skipPerm (vertexRot μ * Equiv.swap ⟨0, ⟨0, hpos 0⟩⟩ d₁) ⟨0, ⟨0, hpos 0⟩⟩ d₁
    let τs := restrictMatching τ.2.1 τ.2.2.2
    have hτs : e.permCongr (T τ).1 = τs := permCongr_transportMatching hd e τ
    constructor
    · intro hpre
      let x₀ := e ⟨v₀, ⟨0, hposν v₀⟩⟩
      let P (x : {z : DartType μ // z ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ z ≠ d₁}) : Prop :=
        ∃ w : Subgroup.closure ({σ', τs} : Set (Perm _)), (w : Perm _) x₀ = x
      have hfv : ∀ x, (e.symm x).1 = v₀ → P x := fun x hx ↦ by
        obtain ⟨w, hw⟩ := sameOrbit_of_fst_eq hposν (T τ).1 (x := ⟨v₀, ⟨0, hposν v₀⟩⟩)
          (y := e.symm x) hx.symm
        have hiff := (sameOrbit_permCongr_iff e (vertexRot ν) (T τ).1 ⟨v₀, ⟨0, hposν v₀⟩⟩
          (e.symm x)).mpr ⟨w, hw⟩
        rwa [hrot, hτs, e.apply_symm_apply] at hiff
      have hinvP : ∀ (p : Perm _) (_ : p ∈ ({σ', τs} : Set (Perm _))) (x), P (p x) ↔ P x :=
        fun p hp x ↦
          ⟨fun ⟨w, hw⟩ ↦ ⟨⟨p⁻¹, inv_mem (Subgroup.subset_closure hp)⟩ * w, by
              change p⁻¹ ((w : Perm _) x₀) = x; rw [hw, Perm.inv_def, Equiv.symm_apply_apply]⟩,
            fun ⟨w, hw⟩ ↦ ⟨⟨p, Subgroup.subset_closure hp⟩ * w, by
              change p ((w : Perm _) x₀) = p x; rw [hw]⟩⟩
      have hbase : ∀ x, P x := mem_closure_invariant_skip (vertexRot μ) τ.1 τ.2.1 τ.2.2.2 P
        (hinvP σ' (by simp)) (hinvP τs (by simp)) (fun h ↦ hfv _ (hσ0 h)) (fun h ↦ hfv _ (hσ1 h))
        (fun h ↦ hfv _ (hσi0 h)) (fun h ↦ hfv _ (hσi1 h)) hpre
      have hpre_s : MulAction.IsPretransitive (Subgroup.closure ({σ', τs} : Set (Perm _)))
          {z : DartType μ // z ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ z ≠ d₁} :=
        ⟨fun a b ↦ by
          obtain ⟨w₁, hw₁⟩ := hbase a; obtain ⟨w₂, hw₂⟩ := hbase b
          exact ⟨w₂ * w₁⁻¹, by
            change (w₂ : Perm _) ((w₁ : Perm _)⁻¹ a) = b
            rw [← hw₁, Perm.inv_def, Equiv.symm_apply_apply, hw₂]⟩⟩
      have hpre' := pretransitive_permCongr e.symm hpre_s
      have h1 : e.symm.permCongr σ' = vertexRot ν := by
        dsimp only [σ']; rw [← hrot]; exact Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply]
      rwa [h1, symm_permCongr_restrictMatching hd e τ] at hpre'
    · intro hpre'
      have hpre_s : MulAction.IsPretransitive (Subgroup.closure ({σ', τs} : Set (Perm _)))
          {z : DartType μ // z ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ z ≠ d₁} := by
        have hp := pretransitive_permCongr e hpre'; rwa [hrot, hτs] at hp
      have hσm : vertexRot μ ∈ Subgroup.closure ({vertexRot μ, τ.1} : Set (Perm _)) :=
        Subgroup.subset_closure (by simp)
      have hτm : τ.1 ∈ Subgroup.closure ({vertexRot μ, τ.1} : Set (Perm _)) :=
        Subgroup.subset_closure (by simp)
      obtain ⟨z₀, w₀, hw₀⟩ : ∃ (z₀ : {z : DartType μ // z ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ z ≠ d₁})
          (w : Subgroup.closure ({vertexRot μ, τ.1} : Set (Perm _))),
          (w : Perm _) ⟨0, ⟨0, hpos 0⟩⟩ = z₀.1 := by
        rcases hlink with h | h
        · exact ⟨⟨vertexRot μ ⟨0, ⟨0, hpos 0⟩⟩, h⟩, ⟨vertexRot μ, hσm⟩, rfl⟩
        · exact ⟨⟨vertexRot μ d₁, h⟩, ⟨vertexRot μ * τ.1, mul_mem hσm hτm⟩, by simp [τ.2.2.2]⟩
      have hreach : ∀ x : DartType μ,
          ∃ w : Subgroup.closure ({vertexRot μ, τ.1} : Set (Perm _)),
            (w : Perm _) ⟨0, ⟨0, hpos 0⟩⟩ = x := fun x ↦ by
        by_cases h0 : x = ⟨0, ⟨0, hpos 0⟩⟩
        · subst h0; exact ⟨1, rfl⟩
        · by_cases h1 : x = d₁
          · subst h1; exact ⟨⟨τ.1, hτm⟩, τ.2.2.2⟩
          · obtain ⟨w, hw⟩ := hpre_s.exists_smul_eq z₀ ⟨x, h0, h1⟩
            obtain ⟨w₂, hw₂⟩ := sameOrbit_of_sameOrbit_skip (vertexRot μ) τ.1 τ.2.1 τ.2.2.2 ⟨w, hw⟩
            exact ⟨w₂ * w₀, by change (w₂ : Perm _) ((w₀ : Perm _) _) = x; rw [hw₀, hw₂]⟩
      exact ⟨fun a b ↦ by
        obtain ⟨w₁, hw₁⟩ := hreach a; obtain ⟨w₂, hw₂⟩ := hreach b
        exact ⟨w₂ * w₁⁻¹, by
          change (w₂ : Perm _) ((w₁ : Perm _)⁻¹ a) = b
          rw [← hw₁, Perm.inv_def, Equiv.symm_apply_apply, hw₂]⟩⟩
  let E₁ : {τ : Perm (DartType μ) // IsCellGraphMatching g μ τ ∧ τ ⟨0, ⟨0, hpos 0⟩⟩ = d₁} ≃
      {τ : {τ : Perm (DartType μ) // (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
        τ ⟨0, ⟨0, hpos 0⟩⟩ = d₁} //
        MulAction.IsPretransitive (Subgroup.closure ({vertexRot μ,
          τ.1} : Set (Perm _))) (DartType μ) ∧
        ((n + 1 : ℕ) : ℤ) - ((∑ i, μ i : ℕ) : ℤ) / 2 +
          (TauCeti.orbitCount (vertexRot μ * τ.1) : ℤ) = 2 - 2 * (g : ℤ)} :=
    ⟨fun ⟨τ, h, hd01⟩ ↦ ⟨⟨τ, h.2.2.1, h.2.2.2.1, hd01⟩, h.2.2.2.2.1, h.2.2.2.2.2⟩,
     fun ⟨⟨τ, hi, hf, hd01⟩, hp, he⟩ ↦ ⟨τ, ⟨Nat.succ_pos n, hpos, hi, hf, hp, he⟩, hd01⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  let E₂ : {τ' : {τ' : Perm (DartType ν) // (∀ x, τ' (τ' x) = x) ∧ (∀ x, τ' x ≠ x)} //
        MulAction.IsPretransitive (Subgroup.closure ({vertexRot ν,
          τ'.1} : Set (Perm _))) (DartType ν) ∧
        (m : ℤ) - ((∑ i, ν i : ℕ) : ℤ) / 2 +
          (TauCeti.orbitCount (vertexRot ν * τ'.1) : ℤ) = 2 - 2 * (g : ℤ)} ≃
      {τ' : Perm (DartType ν) // IsCellGraphMatching g ν τ'} :=
    ⟨fun ⟨⟨τ', hi, hf⟩, hp, he⟩ ↦ ⟨τ', hm, hposν, hi, hf, hp, he⟩,
     fun ⟨τ', h⟩ ↦ ⟨⟨τ', h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1, h.2.2.2.2.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [cellGraphCount_def]
  refine Nat.card_congr ((E₁.trans (Equiv.subtypeEquiv T fun τ ↦ ?_)).trans E₂)
  have horb := transportMatching_orbitCount hd e (vertexRot μ) (vertexRot ν) hrot τ
  rw [hdrop τ.1 τ.2.1 τ.2.2.2] at horb
  change TauCeti.orbitCount (vertexRot ν * (T τ).1) + δ =
    TauCeti.orbitCount (vertexRot μ * τ.1) at horb
  have hdiv : ((∑ i, μ i : ℕ) : ℤ) / 2 = ((∑ i, ν i : ℕ) : ℤ) / 2 + 1 := by omega
  exact and_congr (hpre_iff τ) ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma card_fiber_nonloop {g n : ℕ} {μ : Fin (n + 1) → ℕ}
    (hpos : ∀ i, 0 < μ i) (hne11 : ¬ (g = 0 ∧ n = 1 ∧ μ 0 = 1 ∧ μ 1 = 1))
    (k : Fin n) (j : Fin (μ k.succ)) :
    Nat.card {τ : Perm (DartType μ) //
        IsCellGraphMatching g μ τ ∧ τ ⟨0, ⟨0, hpos 0⟩⟩ = ⟨k.succ, j⟩} =
      cellGraphCount g (mergeProfile μ k) := by
  have hrot_j : Nat.card {τ : Perm (DartType μ) //
        IsCellGraphMatching g μ τ ∧ τ ⟨0, ⟨0, hpos 0⟩⟩ = ⟨k.succ, j⟩} =
      Nat.card {τ : Perm (DartType μ) //
        IsCellGraphMatching g μ τ ∧ τ ⟨0, ⟨0, hpos 0⟩⟩ = ⟨k.succ, ⟨0, hpos k.succ⟩⟩} := by
    have _ : Nonempty (Fin (μ k.succ)) := ⟨j⟩
    have horb : TauCeti.orbitCount (finRotate (μ k.succ)) ≤ 1 := by
      rw [TauCeti.orbitCount_finRotate,
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_gt (hpos k.succ))]
    obtain ⟨d, hd⟩ := (TauCeti.orbitCount_le_one_iff.mp horb) j ⟨0, hpos k.succ⟩
    refine card_fiber_conj (rotateVertex μ k.succ d) (rotateVertex_comm μ k.succ d)
      (Or.inl ⟨?_, ?_⟩)
    · rw [rotateVertex_apply_of_ne μ (Fin.succ_ne_zero k).symm]
    · rw [rotateVertex_apply_self, hd]
  rw [hrot_j]
  have hd : (⟨0, ⟨0, hpos 0⟩⟩ : DartType μ) ≠ ⟨k.succ, ⟨0, hpos k.succ⟩⟩ :=
    fun h ↦ Fin.succ_ne_zero k (Sigma.mk.inj_iff.mp h).1.symm
  by_cases h2 : 2 < μ 0 + μ k.succ
  · have hm : 0 < n := Nat.pos_of_ne_zero (fun hn ↦ by subst hn; exact k.elim0)
    have hposν : ∀ i : Fin n, 0 < mergeProfile μ k i := fun i ↦ by
      by_cases hik : i = k
      · subst hik; rw [mergeProfile_self]; omega
      · rw [mergeProfile_of_ne μ hik]; exact hpos i.succ
    let e := mergeDartEquiv μ hpos k h2
    have hfst := mergeDartEquiv_symm_fst_of_zero_or_succ μ hpos k h2
    have hrot0_ne : ∀ (v : Fin (n + 1)), 1 < μ v →
        vertexRot μ ⟨v, ⟨0, hpos v⟩⟩ ≠ ⟨v, ⟨0, hpos v⟩⟩ := fun v hv h ↦ by
      have h1 : (finRotate (μ v) ⟨0, hpos v⟩).1 = 0 :=
        congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      rw [finRotate_val] at h1; dsimp only at h1; rw [Nat.mod_eq_of_lt hv] at h1; omega
    refine card_fiber_of_single_vertex_equiv hpos hm hposν hd e 0
      (mergeDartEquiv_rot μ hpos k h2) (fun τ hinv hd01 ↦ ?_)
      (sum_mergeProfile μ k (by omega)) (by omega) k
      (fun _ ↦ hfst _ (Or.inl rfl)) (fun _ ↦ hfst _ (Or.inr rfl))
      (fun _ ↦ hfst _ (Or.inl rfl)) (fun _ ↦ hfst _ (Or.inr rfl)) ?_
    · rw [droppedCycles_mul_eq (vertexRot μ) τ hinv hd01]
      have hne01 : vertexRot μ ⟨k.succ, ⟨0, hpos k.succ⟩⟩ ≠ ⟨0, ⟨0, hpos 0⟩⟩ :=
        fun h ↦ Fin.succ_ne_zero k (Sigma.mk.inj_iff.mp h).1
      have hne10 : vertexRot μ ⟨0, ⟨0, hpos 0⟩⟩ ≠ ⟨k.succ, ⟨0, hpos k.succ⟩⟩ :=
        fun h ↦ Fin.succ_ne_zero k (Sigma.mk.inj_iff.mp h).1.symm
      have hnotfix : ¬ (vertexRot μ ⟨k.succ, ⟨0, hpos k.succ⟩⟩ = ⟨k.succ, ⟨0, hpos k.succ⟩⟩ ∧
          vertexRot μ ⟨0, ⟨0, hpos 0⟩⟩ = ⟨0, ⟨0, hpos 0⟩⟩) := fun ⟨hf1, hf0⟩ ↦ by
        by_cases h0 : 1 < μ 0; · exact hrot0_ne 0 h0 hf0
        · exact hrot0_ne k.succ (by omega) hf1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne01,
        ite_eq_right_iff.mpr fun h ↦ (h.elim hne01 (fun h ↦ h.elim hne10 hnotfix)).elim]
    · by_cases h0 : 1 < μ 0
      · exact Or.inl ⟨hrot0_ne 0 h0, fun h ↦ Fin.succ_ne_zero k (Sigma.mk.inj_iff.mp h).1.symm⟩
      · exact Or.inr ⟨fun h ↦ Fin.succ_ne_zero k (Sigma.mk.inj_iff.mp h).1,
          hrot0_ne k.succ (by omega)⟩
  · have hμ0 : μ 0 = 1 := by have := hpos 0; have := hpos k.succ; omega
    have hμk : μ k.succ = 1 := by have := hpos 0; have := hpos k.succ; omega
    rw [cellGraphCount_of_exists_zero g ⟨k, by rw [mergeProfile_self]; omega⟩, Nat.card_eq_zero]
    left; refine ⟨fun ⟨τ, hτ, hd01⟩ ↦ ?_⟩
    have hfix : ∀ (v : Fin (n + 1)), μ v = 1 →
        vertexRot μ ⟨v, ⟨0, hpos v⟩⟩ = ⟨v, ⟨0, hpos v⟩⟩ := fun v hv ↦ by
      rw [vertexRot_apply]; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      rw [finRotate_val]; dsimp only; exact (congrArg (1 % ·) hv).trans rfl
    have hd10 : τ ⟨k.succ, ⟨0, hpos k.succ⟩⟩ = ⟨0, ⟨0, hpos 0⟩⟩ := by rw [← hd01, hτ.2.2.1]
    have hclosed := closed_pair_of_pretransitive hd (Or.inl (hfix 0 hμ0))
      (Or.inr (hfix k.succ hμk)) hd01 hd10 hτ.2.2.2.2.1
    have hn1 : n = 1 := by
      have hk0 : ∀ i : Fin n, i = k := fun i ↦
        (hclosed ⟨i.succ, ⟨0, hpos i.succ⟩⟩).elim
          (fun h ↦ absurd (Sigma.mk.inj_iff.mp h).1 (Fin.succ_ne_zero i))
          (fun h ↦ Fin.succ_injective _ (Sigma.mk.inj_iff.mp h).1)
      simpa using Fintype.card_eq_one_iff.mpr ⟨k, hk0⟩
    subst hn1; have hk_eq : k = 0 := Subsingleton.elim k 0; subst hk_eq
    have hμ1 : μ 1 = 1 := hμk
    have hτeq : τ = Equiv.swap ⟨0, ⟨0, hpos 0⟩⟩ ⟨(0 : Fin 1).succ, ⟨0, hpos _⟩⟩ :=
      Equiv.ext fun x ↦ by rcases hclosed x with rfl | rfl <;> [rw [hd01, Equiv.swap_apply_left];
        rw [hd10, Equiv.swap_apply_right]]
    have hroteq : vertexRot μ = 1 := Equiv.ext fun x ↦ by
      rcases hclosed x with rfl | rfl; · exact hfix 0 hμ0
      · exact hfix _ hμk
    have horb : TauCeti.orbitCount (vertexRot μ * τ) = 1 := by
      rw [hroteq, one_mul, hτeq]
      have hcard : Nat.card (DartType μ) = 2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Fin.sum_univ_two, hμ0, hμ1]; rfl
      have hsw := TauCeti.orbitCount_swap_add_one hd
      change TauCeti.orbitCount (Equiv.swap _ _) + 1 = Nat.card (DartType μ) at hsw; omega
    have hsum2 : ∑ i : Fin 2, μ i = 2 := by rw [Fin.sum_univ_two, hμ0, hμ1]
    have heul := hτ.2.2.2.2.2; rw [horb, hsum2] at heul; norm_num at heul
    exact hne11 ⟨by omega, rfl, hμ0, hμ1⟩

private lemma card_fiber_adj_first {g n : ℕ} {μ : Fin (n + 1) → ℕ}
    (hpos : ∀ i, 0 < μ i) (hμ0 : 2 < μ 0) :
    Nat.card {τ : Perm (DartType μ) //
        IsCellGraphMatching g μ τ ∧ τ ⟨0, ⟨0, hpos 0⟩⟩ = ⟨0, ⟨1, by omega⟩⟩} =
      cellGraphCount g (Function.update μ 0 (μ 0 - 2)) := by
  have hd : (⟨0, ⟨0, hpos 0⟩⟩ : DartType μ) ≠ ⟨0, ⟨1, by omega⟩⟩ := fun h ↦ by
    have h' := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h).2); omega
  have hposν : ∀ i : Fin (n + 1), 0 < Function.update μ 0 (μ 0 - 2) i := fun i ↦ by
    by_cases hi : i = 0; · subst hi; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hi]; exact hpos i
  have h01 : vertexRot μ ⟨0, ⟨0, hpos 0⟩⟩ = ⟨0, ⟨1, by omega⟩⟩ :=
    Sigma.ext rfl (heq_of_eq (Fin.ext (by
      change (finRotate (μ 0) ⟨0, hpos 0⟩).1 = 1
      rw [finRotate_val]; dsimp only; exact Nat.mod_eq_of_lt (by omega))))
  have h1ne : ∀ (r : ℕ) (hr : r < 2),
      vertexRot μ ⟨0, ⟨1, by omega⟩⟩ ≠ ⟨0, ⟨r, by omega⟩⟩ := fun r hr h ↦ by
    have hv : (finRotate (μ 0) ⟨1, by omega⟩).1 = r :=
      congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    rw [finRotate_val] at hv; dsimp only at hv; rw [Nat.mod_eq_of_lt hμ0] at hv; omega
  refine card_fiber_of_single_vertex_equiv hpos (Nat.succ_pos n) hposν hd
    (adjDartEquiv μ hpos hμ0) 1 (adjDartEquiv_rot μ hpos hμ0)
    (fun τ hinv hd01 ↦ ?_) (sum_update_zero μ (by omega)) (by omega) 0
    (fun _ ↦ adjDartEquiv_symm_fst_of_zero μ hpos hμ0 _ rfl)
    (fun _ ↦ adjDartEquiv_symm_fst_of_zero μ hpos hμ0 _ rfl)
    (fun _ ↦ adjDartEquiv_symm_fst_of_zero μ hpos hμ0 _ rfl)
    (fun _ ↦ adjDartEquiv_symm_fst_of_zero μ hpos hμ0 _ rfl)
    (Or.inr ⟨h1ne 0 (by omega), h1ne 1 (by omega)⟩)
  rw [droppedCycles_mul_eq (vertexRot μ) τ hinv hd01,
    ite_eq_right_iff.mpr fun h ↦ absurd h.1 (h1ne 0 (by omega)),
    ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inl h01)) h]

private lemma card_fiber_adj_last {g n : ℕ} {μ : Fin (n + 1) → ℕ}
    (hpos : ∀ i, 0 < μ i) (hμ0 : 2 < μ 0) :
    Nat.card {τ : Perm (DartType μ) //
        IsCellGraphMatching g μ τ ∧ τ ⟨0, ⟨0, hpos 0⟩⟩ = ⟨0, ⟨μ 0 - 1, by omega⟩⟩} =
      cellGraphCount g (Function.update μ 0 (μ 0 - 2)) := by
  rw [← card_fiber_adj_first hpos hμ0]
  refine card_fiber_conj (rotateVertex μ 0 1) (rotateVertex_comm μ 0 1) (Or.inr ⟨?_, ?_⟩)
  · rw [rotateVertex_apply_self, zpow_one]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
      rw [finRotate_val]; dsimp only; exact Nat.mod_eq_of_lt (by omega))))
  · rw [rotateVertex_apply_self, zpow_one]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
      rw [finRotate_val]; dsimp only; rw [show μ 0 - 1 + 1 = μ 0 by omega, Nat.mod_self])))

/-! ### 3. Non-Adjacent Loop Splitting Fiber Count -/

private lemma card_fiber_nonadj {g n : ℕ} {μ : Fin (n + 1) → ℕ}
    (hpos : ∀ i, 0 < μ i) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b + 2 = μ 0) :
    Nat.card {τ : Perm (DartType μ) //
        IsCellGraphMatching g μ τ ∧ τ ⟨0, ⟨0, hpos 0⟩⟩ = ⟨0, ⟨a + 1, by omega⟩⟩} =
      (if 1 ≤ g then cellGraphCount (g - 1) (splitProfile μ a b) else 0) +
        ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin n),
          cellGraphCount g₁ (subProfile μ a I) * cellGraphCount (g - g₁) (subProfile μ b Iᶜ) := by
  classical
  let d₀ : DartType μ := ⟨0, ⟨0, hpos 0⟩⟩
  let d₁ : DartType μ := ⟨0, ⟨a + 1, by omega⟩⟩
  let ν := splitProfile μ a b
  have hd : d₀ ≠ d₁ := fun h ↦ by
    have h' := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h).2); omega
  have hposν : ∀ i : Fin (n + 2), 0 < ν i := fun i ↦ by
    induction i using Fin.cases with
    | zero => exact ha
    | succ i' => induction i' using Fin.cases with | zero => exact hb | succ j => exact hpos j.succ
  let e := splitDartEquiv μ hpos hab
  let T := transportMatching hd e
  have hrot := splitDartEquiv_rot μ hpos ha hb hab
  have hsumν : (∑ i, ν i) + 2 = ∑ i, μ i := by
    rw [sum_splitProfile, Fin.sum_univ_succ]; omega
  have hdrop : ∀ τ : Perm (DartType μ), (∀ x, τ (τ x) = x) → τ d₀ = d₁ →
      TauCeti.droppedCycles (vertexRot μ * τ) d₀ d₁ = 0 := fun τ hinv hd01 ↦ by
    rw [droppedCycles_mul_eq (vertexRot μ) τ hinv hd01]
    have hrot_ne : ∀ (r s : ℕ) (hr : r < μ 0) (hs : s < μ 0), (r + 1) % μ 0 ≠ s →
        vertexRot μ ⟨0, ⟨r, hr⟩⟩ ≠ ⟨0, ⟨s, hs⟩⟩ := fun r s hr hs hne h ↦ by
      have hv : (finRotate (μ 0) ⟨r, hr⟩).1 = s :=
        congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      rw [finRotate_val] at hv; exact hne hv
    have h00 := hrot_ne 0 0 (hpos 0) (hpos 0) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have h01 := hrot_ne 0 (a + 1) (hpos 0) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have h10 := hrot_ne (a + 1) 0 (by omega) (hpos 0) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 h10,
      ite_eq_right_iff.mpr fun h ↦ (h.elim h10 (fun h ↦ h.elim h01 (fun h' ↦ h00 h'.2))).elim]
  let v₀ : DartType ν := ⟨0, ⟨0, ha⟩⟩
  let v₁ : DartType ν := ⟨1, ⟨0, hb⟩⟩
  let SameO (τ' : Perm (DartType ν)) (x y : DartType ν) : Prop :=
    ∃ w : Subgroup.closure ({vertexRot ν, τ'} : Set (Perm (DartType ν))), (w : Perm _) x = y
  have hpre_iff : ∀ τ : {τ : Perm (DartType μ) // (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧ τ d₀ = d₁},
      MulAction.IsPretransitive (Subgroup.closure ({vertexRot μ, τ.1} : Set (Perm _)))
          (DartType μ) ↔
        ∀ x : DartType ν, SameO (T τ).1 v₀ x ∨ SameO (T τ).1 v₁ x := fun τ ↦ by
    let σ' := TauCeti.skipPerm (vertexRot μ * Equiv.swap d₀ d₁) d₀ d₁
    let τs := restrictMatching τ.2.1 τ.2.2.2
    have hτs : e.permCongr (T τ).1 = τs := permCongr_transportMatching hd e τ
    constructor
    · intro hpre z
      let P (x : {z : DartType μ // z ≠ d₀ ∧ z ≠ d₁}) : Prop :=
        (∃ w : Subgroup.closure ({σ', τs} : Set (Perm _)), (w : Perm _) (e v₀) = x) ∨
        (∃ w : Subgroup.closure ({σ', τs} : Set (Perm _)), (w : Perm _) (e v₁) = x)
      have h01_P : ∀ (r : Fin (μ 0)) (hr : (⟨0, r⟩ : DartType μ) ≠ d₀ ∧ ⟨0, r⟩ ≠ d₁),
          P ⟨⟨0, r⟩, hr⟩ := fun r hr ↦ by
        rcases splitDartEquiv_symm_fst_of_zero μ hpos hab r hr with h0 | h1
        · left; obtain ⟨w, hw⟩ := sameOrbit_of_fst_eq hposν (T τ).1 (x := v₀) (y :=
          e.symm _) h0.symm
          have hiff := (sameOrbit_permCongr_iff e (vertexRot ν) (T τ).1 v₀ (e.symm _)).mpr ⟨w, hw⟩
          rwa [hrot, hτs, e.apply_symm_apply] at hiff
        · right; obtain ⟨w, hw⟩ := sameOrbit_of_fst_eq hposν (T τ).1 (x := v₁) (y :=
          e.symm _) h1.symm
          have hiff := (sameOrbit_permCongr_iff e (vertexRot ν) (T τ).1 v₁ (e.symm _)).mpr ⟨w, hw⟩
          rwa [hrot, hτs, e.apply_symm_apply] at hiff
      have hinvP : ∀ (p : Perm _) (_ : p ∈ ({σ', τs} : Set (Perm _))) (x), P (p x) ↔ P x :=
        fun p hp x ↦ by
          have h1 : ∀ c, (∃ w : Subgroup.closure ({σ', τs} : Set (Perm _)), (w : Perm _) c = p x) ↔
              ∃ w : Subgroup.closure ({σ', τs} : Set (Perm _)), (w : Perm _) c = x := fun c ↦
            ⟨fun ⟨w, hw⟩ ↦ ⟨⟨p⁻¹, inv_mem (Subgroup.subset_closure hp)⟩ * w, by
                change p⁻¹ ((w : Perm _) c) = x; rw [hw, Perm.inv_def, Equiv.symm_apply_apply]⟩,
              fun ⟨w, hw⟩ ↦ ⟨⟨p, Subgroup.subset_closure hp⟩ * w, by
                change p ((w : Perm _) c) = p x; rw [hw]⟩⟩
          exact or_congr (h1 _) (h1 _)
      have hbase := mem_closure_invariant_skip (vertexRot μ) τ.1 τ.2.1 τ.2.2.2 P
        (hinvP σ' (by simp)) (hinvP τs (by simp)) (fun h ↦ h01_P _ h) (fun h ↦ h01_P _ h)
        (fun h ↦ h01_P _ h) (fun h ↦ h01_P _ h) hpre (e z)
      rcases hbase with h | h
      · left; exact (sameOrbit_permCongr_iff e (vertexRot ν) (T τ).1 v₀ z).mp (by rwa [hrot, hτs])
      · right; exact (sameOrbit_permCongr_iff e (vertexRot ν) (T τ).1 v₁ z).mp (by rwa [hrot, hτs])
    · intro hcov
      have hσm : vertexRot μ ∈ Subgroup.closure ({vertexRot μ, τ.1} : Set (Perm _)) :=
        Subgroup.subset_closure (by simp)
      have hτm : τ.1 ∈ Subgroup.closure ({vertexRot μ, τ.1} : Set (Perm _)) :=
        Subgroup.subset_closure (by simp)
      have h0e0 : vertexRot μ d₀ = (e v₀).1 := by
        refine Eq.trans ?_ (splitDartEquiv_apply_zero μ hpos hab ⟨0, ha⟩).symm
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
          change (finRotate (μ 0) ⟨0, hpos 0⟩).1 = 1
          rw [finRotate_val]; dsimp only; exact Nat.mod_eq_of_lt (by omega))))
      have h1e1 : vertexRot μ d₁ = (e v₁).1 := by
        refine Eq.trans ?_ (splitDartEquiv_apply_one μ hpos hab ⟨0, hb⟩).symm
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
          change (finRotate (μ 0) ⟨a + 1, _⟩).1 = a + 2
          rw [finRotate_val]; dsimp only; exact Nat.mod_eq_of_lt (by omega))))
      have hreach : ∀ x : DartType μ,
          ∃ w : Subgroup.closure ({vertexRot μ, τ.1} : Set (Perm _)),
            (w : Perm _) d₀ = x := fun x ↦ by
        by_cases h0 : x = d₀; · subst h0; exact ⟨1, rfl⟩
        · by_cases h1 : x = d₁; · subst h1; exact ⟨⟨τ.1, hτm⟩, τ.2.2.2⟩
          · rcases hcov (e.symm ⟨x, h0, h1⟩) with h | h
            · have hs := (sameOrbit_permCongr_iff e (vertexRot ν) (T τ).1 v₀
                  (e.symm ⟨x, h0, h1⟩)).mpr h
              rw [hrot, hτs, e.apply_symm_apply] at hs
              obtain ⟨w₂, hw₂⟩ := sameOrbit_of_sameOrbit_skip (vertexRot μ) τ.1 τ.2.1 τ.2.2.2 hs
              exact ⟨w₂ * ⟨vertexRot μ, hσm⟩, by
                change (w₂ : Perm _) (vertexRot μ d₀) = x; rw [h0e0, hw₂]⟩
            · have hs := (sameOrbit_permCongr_iff e (vertexRot ν) (T τ).1 v₁
                  (e.symm ⟨x, h0, h1⟩)).mpr h
              rw [hrot, hτs, e.apply_symm_apply] at hs
              obtain ⟨w₂, hw₂⟩ := sameOrbit_of_sameOrbit_skip (vertexRot μ) τ.1 τ.2.1 τ.2.2.2 hs
              exact ⟨w₂ * ⟨vertexRot μ * τ.1, mul_mem hσm hτm⟩, by
                change (w₂ : Perm _) (vertexRot μ (τ.1 d₀)) = x; rw [τ.2.2.2, h1e1, hw₂]⟩
      exact ⟨fun x y ↦ by
        obtain ⟨w₁, hw₁⟩ := hreach x; obtain ⟨w₂, hw₂⟩ := hreach y
        exact ⟨w₂ * w₁⁻¹, by
          change (w₂ : Perm _) ((w₁ : Perm _)⁻¹ x) = y
          rw [← hw₁, Perm.inv_def, Equiv.symm_apply_apply, hw₂]⟩⟩
  let Valid (τ' : Perm (DartType ν)) : Prop :=
    (∀ x, τ' (τ' x) = x) ∧ (∀ x, τ' x ≠ x) ∧ (∀ x, SameO τ' v₀ x ∨ SameO τ' v₁ x) ∧
      ((n + 2 : ℕ) : ℤ) - ((∑ i, ν i : ℕ) : ℤ) / 2 +
        (TauCeti.orbitCount (vertexRot ν * τ') : ℤ) = 4 - 2 * (g : ℤ)
  have hcard_valid : Nat.card {τ : Perm (DartType μ) // IsCellGraphMatching g μ τ ∧ τ d₀ = d₁} =
      Nat.card {τ' : Perm (DartType ν) // Valid τ'} := by
    let E₁ : {τ : Perm (DartType μ) // IsCellGraphMatching g μ τ ∧ τ d₀ = d₁} ≃
        {τ : {τ : Perm (DartType μ) // (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧ τ d₀ = d₁} //
          MulAction.IsPretransitive (Subgroup.closure ({vertexRot μ, τ.1} : Set (Perm _)))
            (DartType μ) ∧ ((n + 1 : ℕ) : ℤ) - ((∑ i, μ i : ℕ) : ℤ) / 2 +
            (TauCeti.orbitCount (vertexRot μ * τ.1) : ℤ) = 2 - 2 * (g : ℤ)} :=
      ⟨fun ⟨τ, h, hd01⟩ ↦ ⟨⟨τ, h.2.2.1, h.2.2.2.1, hd01⟩, h.2.2.2.2.1, h.2.2.2.2.2⟩,
       fun ⟨⟨τ, hi, hf, hd01⟩, hp, he⟩ ↦ ⟨τ, ⟨Nat.succ_pos n, hpos, hi, hf, hp, he⟩, hd01⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    let E₂ : {τ' : {τ' : Perm (DartType ν) // (∀ x, τ' (τ' x) = x) ∧ (∀ x, τ' x ≠ x)} //
          (∀ x, SameO τ'.1 v₀ x ∨ SameO τ'.1 v₁ x) ∧
          ((n + 2 : ℕ) : ℤ) - ((∑ i, ν i : ℕ) : ℤ) / 2 +
            (TauCeti.orbitCount (vertexRot ν * τ'.1) : ℤ) = 4 - 2 * (g : ℤ)} ≃
        {τ' : Perm (DartType ν) // Valid τ'} :=
      ⟨fun ⟨⟨τ', hi, hf⟩, hc, he⟩ ↦ ⟨τ', hi, hf, hc, he⟩,
       fun ⟨τ', hi, hf, hc, he⟩ ↦ ⟨⟨τ', hi, hf⟩, hc, he⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine Nat.card_congr ((E₁.trans (Equiv.subtypeEquiv T fun τ ↦ ?_)).trans E₂)
    have horb := transportMatching_orbitCount hd e (vertexRot μ) (vertexRot ν) hrot τ
    rw [hdrop τ.1 τ.2.1 τ.2.2.2, add_zero] at horb
    change TauCeti.orbitCount (vertexRot ν * (T τ).1) =
      TauCeti.orbitCount (vertexRot μ * τ.1) at horb
    have hdiv : ((∑ i, μ i : ℕ) : ℤ) / 2 = ((∑ i, ν i : ℕ) : ℤ) / 2 + 1 := by omega
    exact and_congr (hpre_iff τ) ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have hsplit : Nat.card {τ' : Perm (DartType ν) // Valid τ'} =
      Nat.card {τ' : Perm (DartType ν) // Valid τ' ∧ SameO τ' v₀ v₁} +
      Nat.card {τ' : Perm (DartType ν) // Valid τ' ∧ ¬ SameO τ' v₀ v₁} := by
    rw [← Nat.card_sum]
    refine Nat.card_congr
      { toFun := fun ⟨τ', h⟩ ↦ if hs : SameO τ' v₀ v₁ then Sum.inl ⟨τ', h, hs⟩
          else Sum.inr ⟨τ', h, hs⟩
        invFun := Sum.elim (fun ⟨τ', h, _⟩ ↦ ⟨τ', h⟩) (fun ⟨τ', h, _⟩ ↦ ⟨τ', h⟩)
        left_inv := fun ⟨τ', h⟩ ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun x ↦ by rcases x with ⟨τ', h, hs⟩ | ⟨τ', h, hs⟩ <;> simp [hs] }
  have hconn_card : Nat.card {τ' : Perm (DartType ν) // Valid τ' ∧ SameO τ' v₀ v₁} =
      if 1 ≤ g then cellGraphCount (g - 1) ν else 0 := by
    split_ifs with hg
    · rw [cellGraphCount_def]
      refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun τ' ↦ ?_)
      simp only [Equiv.refl_apply]
      refine ⟨fun ⟨⟨hi, hf, hcov, _⟩, ⟨w₀₁, hw₀₁⟩⟩ ↦ ⟨Nat.succ_pos _, hposν, hi, hf,
        ⟨fun x y ↦ by
          have hr : ∀ z, SameO τ' v₀ z := fun z ↦ (hcov z).elim id fun ⟨w, hw⟩ ↦
            ⟨w * w₀₁, by change (w : Perm _) ((w₀₁ : Perm _) v₀) = z; rw [hw₀₁, hw]⟩
          obtain ⟨w₁, hw₁⟩ := hr x; obtain ⟨w₂, hw₂⟩ := hr y
          exact ⟨w₂ * w₁⁻¹, by
            change (w₂ : Perm _) ((w₁ : Perm _)⁻¹ x) = y
            rw [← hw₁, Perm.inv_def, Equiv.symm_apply_apply, hw₂]⟩⟩, by omega⟩,
        fun ⟨_, _, hi, hf, hpre, heul⟩ ↦
          ⟨⟨hi, hf, fun x ↦ Or.inl (hpre.exists_smul_eq v₀ x), by omega⟩,
            hpre.exists_smul_eq v₀ v₁⟩⟩
    · rw [Nat.card_eq_zero]; left; refine ⟨fun ⟨τ', ⟨hi, hf, hcov, heul⟩, ⟨w₀₁, hw₀₁⟩⟩ ↦ ?_⟩
      have hpre : MulAction.IsPretransitive (Subgroup.closure ({vertexRot ν, τ'} : Set (Perm _)))
          (DartType ν) := ⟨fun x y ↦ by
        have hr : ∀ z, SameO τ' v₀ z := fun z ↦ (hcov z).elim id fun ⟨w, hw⟩ ↦
          ⟨w * w₀₁, by change (w : Perm _) ((w₀₁ : Perm _) v₀) = z; rw [hw₀₁, hw]⟩
        obtain ⟨w₁, hw₁⟩ := hr x; obtain ⟨w₂, hw₂⟩ := hr y
        exact ⟨w₂ * w₁⁻¹, by
          change (w₂ : Perm _) ((w₁ : Perm _)⁻¹ x) = y
          rw [← hw₁, Perm.inv_def, Equiv.symm_apply_apply, hw₂]⟩⟩
      obtain ⟨g', hg'⟩ := exists_genus_of_connected ν (Nat.succ_pos _) hposν τ' hi hf hpre
      have := hg'.2.2.2.2.2; omega
  have hdisc_card : Nat.card {τ' : Perm (DartType ν) // Valid τ' ∧ ¬ SameO τ' v₀ v₁} =
      ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin n),
        cellGraphCount g₁ (subProfile μ a I) * cellGraphCount (g - g₁) (subProfile μ b Iᶜ) := by
    have hmem_of_Φ : ∀ (g₁ : Fin (g + 1)) (I : Finset (Fin n))
        (τ₁ : Perm (DartType (subProfile μ a I))),
          IsCellGraphMatching g₁ (subProfile μ a I) τ₁ →
        ∀ (τ₂ : Perm (DartType (subProfile μ b Iᶜ)))
        (z : DartType ν),
        SameO ((subDartEquiv μ a b I).permCongr (Equiv.Perm.sumCongr τ₁ τ₂)) v₀ z ↔
          ∃ x, subDartEquiv μ a b I (Sum.inl x) = z := fun g₁ I τ₁ h₁ τ₂ z ↦ by
      let eI := subDartEquiv μ a b I
      let u₀ : DartType (subProfile μ a I) := ⟨0, ⟨0, by rw [subProfile_zero]; exact ha⟩⟩
      have hv₀ : eI (Sum.inl u₀) = v₀ := subDartEquiv_inl_zero μ a b I _
      rw [← hv₀, ← eI.apply_symm_apply z]
      have hiff := sameOrbit_permCongr_iff eI
        (Equiv.Perm.sumCongr (vertexRot (subProfile μ a I)) (vertexRot (subProfile μ b Iᶜ)))
        (Equiv.Perm.sumCongr τ₁ τ₂) (Sum.inl u₀) (eI.symm z)
      rw [subDartEquiv_rot μ a b I] at hiff
      refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · obtain ⟨w, hw⟩ := hiff.mp h
        obtain ⟨w₁, _, hw_eq⟩ := mem_closure_sumCongr w.2
        rw [hw_eq, Equiv.Perm.sumCongr_apply, Sum.map_inl] at hw
        exact ⟨w₁.1 u₀, by rw [hw, eI.apply_symm_apply]⟩
      · obtain ⟨w₁, hw₁⟩ := h₁.2.2.2.2.1.exists_smul_eq u₀ x
        change (w₁ : Perm _) u₀ = x at hw₁
        obtain ⟨q, hq⟩ := sumCongr_mem_left
          (σ₂ := vertexRot (subProfile μ b Iᶜ)) (τ₂ := τ₂) w₁.2
        refine hiff.mpr ⟨⟨Equiv.Perm.sumCongr w₁.1 q, hq⟩, ?_⟩
        change Sum.inl (w₁.1 u₀) = eI.symm z
        rw [hw₁]; exact eI.injective hx
    let Φ : (Σ (g₁ : Fin (g + 1)) (I : Finset (Fin n)),
        {τ₁ : Perm (DartType (subProfile μ a I)) // IsCellGraphMatching g₁ (subProfile μ a I) τ₁} ×
        {τ₂ : Perm (DartType (subProfile μ b Iᶜ)) //
          IsCellGraphMatching (g - g₁) (subProfile μ b Iᶜ) τ₂}) →
        {τ' : Perm (DartType ν) // Valid τ' ∧ ¬ SameO τ' v₀ v₁} :=
      fun ⟨g₁, I, ⟨τ₁, h₁⟩, ⟨τ₂, h₂⟩⟩ ↦
        let eI := subDartEquiv μ a b I
        let τ' := eI.permCongr (Equiv.Perm.sumCongr τ₁ τ₂)
        have hrotI := subDartEquiv_rot μ a b I
        ⟨τ', ⟨⟨fun x ↦ by
            simp only [τ', Equiv.permCongr_apply, Equiv.symm_apply_apply]
            cases h : eI.symm x with
            | inl a' =>
              change eI (Sum.inl (τ₁ (τ₁ a'))) = x
              rw [h₁.2.2.1, ← h, eI.apply_symm_apply]
            | inr b' =>
              change eI (Sum.inr (τ₂ (τ₂ b'))) = x
              rw [h₂.2.2.1, ← h, eI.apply_symm_apply],
          fun x hx ↦ by
            have hx' : Equiv.Perm.sumCongr τ₁ τ₂ (eI.symm x) = eI.symm x := by
              simpa [τ', Equiv.permCongr_apply] using congrArg eI.symm hx
            cases h : eI.symm x with
            | inl a' => rw [h] at hx'; exact h₁.2.2.2.1 a' (Sum.inl.inj hx')
            | inr b' => rw [h] at hx'; exact h₂.2.2.2.1 b' (Sum.inr.inj hx'),
          fun z ↦ by
            cases h : eI.symm z with
            | inl a' =>
              exact Or.inl ((hmem_of_Φ g₁ I τ₁ h₁ τ₂ z).mpr ⟨a', by rw [← h, eI.apply_symm_apply]⟩)
            | inr b' =>
              right
              let u₁ : DartType (subProfile μ b Iᶜ) := ⟨0, ⟨0, by rw [subProfile_zero]; exact hb⟩⟩
              have hv₁ : eI (Sum.inr u₁) = v₁ := subDartEquiv_inr_zero μ a b I _
              rw [← hv₁, ← eI.apply_symm_apply z, h]
              have hiff := sameOrbit_permCongr_iff eI
                (Equiv.Perm.sumCongr (vertexRot (subProfile μ a I))
                  (vertexRot (subProfile μ b Iᶜ)))
                (Equiv.Perm.sumCongr τ₁ τ₂) (Sum.inr u₁) (Sum.inr b')
              rw [hrotI] at hiff
              obtain ⟨w₂, hw₂⟩ := h₂.2.2.2.2.1.exists_smul_eq u₁ b'
              obtain ⟨p, hp⟩ := sumCongr_mem_right
                (σ₁ := vertexRot (subProfile μ a I)) (τ₁ := τ₁) w₂.2
              exact hiff.mpr ⟨⟨Equiv.Perm.sumCongr p w₂.1, hp⟩, congrArg Sum.inr hw₂⟩,
          by
            have horb : TauCeti.orbitCount (vertexRot ν * τ') =
                TauCeti.orbitCount (vertexRot (subProfile μ a I) * τ₁) +
                TauCeti.orbitCount (vertexRot (subProfile μ b Iᶜ) * τ₂) := by
              rw [← hrotI, ← permCongr_mul_eq, Equiv.orbitCount_permCongr]
              have hm : Equiv.Perm.sumCongr (vertexRot (subProfile μ a I))
                    (vertexRot (subProfile μ b Iᶜ)) * Equiv.Perm.sumCongr τ₁ τ₂ =
                  Equiv.Perm.sumCongr (vertexRot (subProfile μ a I) * τ₁)
                    (vertexRot (subProfile μ b Iᶜ) * τ₂) := Equiv.ext fun x ↦ by cases x <;> rfl
              rw [hm, orbitCount_sumCongr]
            have hsum : ∑ i, subProfile μ a I i + ∑ i, subProfile μ b Iᶜ i = ∑ i, ν i :=
              sum_subProfile_add_compl μ a b I
            obtain ⟨s₁, hs₁⟩ := even_iff_two_dvd.mp h₁.even_sum
            obtain ⟨s₂, hs₂⟩ := even_iff_two_dvd.mp h₂.even_sum
            have hcI : I.card + Iᶜ.card = n := by
              rw [Finset.card_compl, Fintype.card_fin]
              exact Nat.add_sub_of_le (by simpa using Finset.card_le_univ I)
            have he1 := h₁.2.2.2.2.2; have he2 := h₂.2.2.2.2.2
            have : (g₁ : ℕ) ≤ g := Nat.lt_succ_iff.mp g₁.2
            omega⟩,
          fun hs ↦ by
            obtain ⟨x, hx⟩ := (hmem_of_Φ g₁ I τ₁ h₁ τ₂ v₁).mp hs
            have h1 : (Sum.inl x : DartType (subProfile μ a I) ⊕ DartType (subProfile μ b Iᶜ)) =
                Sum.inr ⟨0, ⟨0, hb⟩⟩ :=
                  eI.injective (hx.trans (subDartEquiv_inr_zero μ a b I _).symm)
            exact nomatch h1⟩⟩
    have hΦ_inj : Function.Injective Φ := by
      rintro ⟨g₁, I, ⟨τ₁, h₁⟩, ⟨τ₂, h₂⟩⟩ ⟨g₁', I', ⟨τ₁', h₁'⟩, ⟨τ₂', h₂'⟩⟩ hEq
      have hτ_eq : (subDartEquiv μ a b I).permCongr (Equiv.Perm.sumCongr τ₁ τ₂) =
          (subDartEquiv μ a b I').permCongr (Equiv.Perm.sumCongr τ₁' τ₂') :=
        congrArg Subtype.val hEq
      have hI_eq : I = I' := by
        have hmemI : ∀ (J : Finset (Fin n)) (gJ : Fin (g + 1))
            (σ₁ : Perm (DartType (subProfile μ a J))), IsCellGraphMatching gJ _ σ₁ →
            ∀ (σ₂ : Perm (DartType (subProfile μ b Jᶜ))) (k : Fin n),
            k ∈ J ↔ SameO ((subDartEquiv μ a b J).permCongr (Equiv.Perm.sumCongr σ₁ σ₂))
              v₀ ⟨k.succ.succ, ⟨0, hpos k.succ⟩⟩ := fun J gJ σ₁ hσ₁ σ₂ k ↦ by
          rw [hmem_of_Φ gJ J σ₁ hσ₁ σ₂]
          refine ⟨fun hk ↦ ?_, fun ⟨⟨i, r⟩, hx⟩ ↦ ?_⟩
          · let j := (J.orderIsoOfFin rfl).symm ⟨k, hk⟩
            have hj : J.orderEmbOfFin rfl j = k := by
              rw [← Finset.coe_orderIsoOfFin_apply]; simp [j]
            refine ⟨⟨j.succ, ⟨0, by rw [subProfile_succ]; exact hpos _⟩⟩, ?_⟩
            rw [subDartEquiv_inl_succ]
            have hstep : ∀ (k₁ k₂ : Fin n), k₁ = k₂ → ∀ (h1 : 0 < ν k₁.succ.succ)
                (h2 : 0 < ν k₂.succ.succ),
                (⟨k₁.succ.succ, ⟨0, h1⟩⟩ : DartType ν) = ⟨k₂.succ.succ, ⟨0, h2⟩⟩ := by
              rintro k₁ _ rfl _ _; rfl
            exact hstep (J.orderEmbOfFin rfl j) k hj _ _
          · induction i using Fin.cases with
            | zero =>
              rw [subDartEquiv_inl_zero] at hx
              exact absurd (Sigma.mk.inj_iff.mp hx).1 (Fin.succ_ne_zero _).symm
            | succ j =>
              rw [subDartEquiv_inl_succ] at hx
              have hk' : J.orderEmbOfFin rfl j = k :=
                Fin.succ_injective _ (Fin.succ_injective _ (Sigma.mk.inj_iff.mp hx).1)
              rw [← hk']; exact Finset.orderEmbOfFin_mem J rfl j
        ext k; rw [hmemI I g₁ τ₁ h₁ τ₂ k, hmemI I' g₁' τ₁' h₁' τ₂' k, hτ_eq]
      subst hI_eq
      have hsc : Equiv.Perm.sumCongr τ₁ τ₂ = Equiv.Perm.sumCongr τ₁' τ₂' :=
        (subDartEquiv μ a b I).permCongr.injective hτ_eq
      have hτ₁ : τ₁ = τ₁' := Equiv.ext fun x ↦ Sum.inl.inj (congrArg (· (Sum.inl x)) hsc)
      have hτ₂ : τ₂ = τ₂' := Equiv.ext fun y ↦ Sum.inr.inj (congrArg (· (Sum.inr y)) hsc)
      subst hτ₁; subst hτ₂
      have hg₁ : g₁ = g₁' := Fin.ext (by have := h₁.2.2.2.2.2; have := h₁'.2.2.2.2.2; omega)
      subst hg₁; rfl
    have hΦ_surj : Function.Surjective Φ := by
      rintro ⟨τ', ⟨hi, hf, hcov, heul⟩, hns⟩
      let I : Finset (Fin n) :=
        Finset.univ.filter fun k ↦ SameO τ' v₀ ⟨k.succ.succ, ⟨0, hpos k.succ⟩⟩
      let eI := subDartEquiv μ a b I
      have hposI : ∀ i, 0 < subProfile μ a I i := fun i ↦ by
        induction i using Fin.cases with
        | zero => rw [subProfile_zero]; exact ha
        | succ j => rw [subProfile_succ]; exact hpos _
      have hposIc : ∀ i, 0 < subProfile μ b Iᶜ i := fun i ↦ by
        induction i using Fin.cases with
        | zero => rw [subProfile_zero]; exact hb
        | succ j => rw [subProfile_succ]; exact hpos _
      have hinl : ∀ x, SameO τ' v₀ (eI (Sum.inl x)) := fun ⟨i, r⟩ ↦ by
        induction i using Fin.cases with
        | zero => exact sameOrbit_of_fst_eq hposν τ' (by rw [subDartEquiv_inl_zero])
        | succ j =>
          have hj : I.orderEmbOfFin rfl j ∈ I := Finset.orderEmbOfFin_mem I rfl j
          obtain ⟨w₁, hw₁⟩ := (Finset.mem_filter.mp hj).2
          obtain ⟨w₂, hw₂⟩ := sameOrbit_of_fst_eq hposν τ'
            (x := ⟨(I.orderEmbOfFin rfl j).succ.succ, ⟨0, hpos _⟩⟩)
            (y := eI (Sum.inl ⟨j.succ, r⟩)) (by rw [subDartEquiv_inl_succ])
          exact ⟨w₂ * w₁, by change (w₂ : Perm _) ((w₁ : Perm _) v₀) = _; rw [hw₁, hw₂]⟩
      have hinr : ∀ y, ¬ SameO τ' v₀ (eI (Sum.inr y)) := fun ⟨i, r⟩ hs ↦ by
        induction i using Fin.cases with
        | zero =>
          obtain ⟨w₁, hw₁⟩ := hs
          obtain ⟨w₂, hw₂⟩ := sameOrbit_of_fst_eq hposν τ' (x := eI (Sum.inr ⟨0, r⟩)) (y := v₁)
            (by rw [subDartEquiv_inr_zero])
          exact hns ⟨w₂ * w₁, by change (w₂ : Perm _) ((w₁ : Perm _) v₀) = _; rw [hw₁, hw₂]⟩
        | succ j =>
          have hj : Iᶜ.orderEmbOfFin rfl j ∉ I :=
            Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ rfl j)
          obtain ⟨w₁, hw₁⟩ := hs
          obtain ⟨w₂, hw₂⟩ := sameOrbit_of_fst_eq hposν τ' (x := eI (Sum.inr ⟨j.succ, r⟩))
            (y := ⟨(Iᶜ.orderEmbOfFin rfl j).succ.succ, ⟨0, hpos _⟩⟩)
            (by rw [subDartEquiv_inr_succ])
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨w₂ * w₁, by change (w₂ : Perm _) ((w₁ : Perm _) v₀) = _; rw [hw₁, hw₂]⟩⟩)
      have hτ_pres : ∀ z, SameO τ' v₀ (τ' z) ↔ SameO τ' v₀ z := fun z ↦
        ⟨fun ⟨w, hw⟩ ↦ ⟨⟨τ'⁻¹, inv_mem (Subgroup.subset_closure (by simp))⟩ * w, by
          change τ'⁻¹ ((w : Perm _) v₀) = z; rw [hw, Perm.inv_def, Equiv.symm_apply_apply]⟩,
         fun ⟨w, hw⟩ ↦ ⟨⟨τ', Subgroup.subset_closure (by simp)⟩ * w, by
          change τ' ((w : Perm _) v₀) = τ' z; rw [hw]⟩⟩
      obtain ⟨τ₁, τ₂, hτ_sc⟩ := perm_eq_sumCongr_of_pres (eI.symm.permCongr τ')
        (fun x ↦ by
          cases h : eI.symm (τ' (eI (Sum.inl x))) with
          | inl x' => exact ⟨x', h⟩
          | inr y' =>
            have h1 := (hτ_pres (eI (Sum.inl x))).mpr (hinl x)
            have h2 : eI (Sum.inr y') = τ' (eI (Sum.inl x)) := by
              rw [← h, eI.apply_symm_apply]
            exact absurd (h2 ▸ h1) (hinr y'))
        (fun y ↦ by
          cases h : eI.symm (τ' (eI (Sum.inr y))) with
          | inr y' => exact ⟨y', h⟩
          | inl x' =>
            have h2 : eI (Sum.inl x') = τ' (eI (Sum.inr y)) := by
              rw [← h, eI.apply_symm_apply]
            exact absurd ((hτ_pres (eI (Sum.inr y))).mp (h2 ▸ hinl x')) (hinr y))
      have hτ'_eq : τ' = eI.permCongr (Equiv.Perm.sumCongr τ₁ τ₂) := by
        rw [← hτ_sc]; exact Equiv.ext fun z ↦ by simp [Equiv.permCongr_apply]
      have hi₁ : ∀ x, τ₁ (τ₁ x) = x := fun x ↦ by
        have h : (Sum.inl (τ₁ (τ₁ x)) :
            DartType (subProfile μ a I) ⊕ DartType (subProfile μ b Iᶜ)) = Sum.inl x := by
          have := congrArg eI.symm (hi (eI (Sum.inl x)))
          rw [hτ'_eq] at this; simpa [Equiv.permCongr_apply] using this
        exact Sum.inl.inj h
      have hi₂ : ∀ y, τ₂ (τ₂ y) = y := fun y ↦ by
        have h : (Sum.inr (τ₂ (τ₂ y)) :
            DartType (subProfile μ a I) ⊕ DartType (subProfile μ b Iᶜ)) = Sum.inr y := by
          have := congrArg eI.symm (hi (eI (Sum.inr y)))
          rw [hτ'_eq] at this; simpa [Equiv.permCongr_apply] using this
        exact Sum.inr.inj h
      have hf₁ : ∀ x, τ₁ x ≠ x := fun x hx ↦ hf (eI (Sum.inl x)) (by
        rw [hτ'_eq]; simp [Equiv.permCongr_apply, hx])
      have hf₂ : ∀ y, τ₂ y ≠ y := fun y hy ↦ hf (eI (Sum.inr y)) (by
        rw [hτ'_eq]; simp [Equiv.permCongr_apply, hy])
      have hpre₁ : MulAction.IsPretransitive
          (Subgroup.closure ({vertexRot (subProfile μ a I), τ₁} : Set (Perm _)))
          (DartType (subProfile μ a I)) := ⟨fun x y ↦ by
        let u₀ : DartType (subProfile μ a I) := ⟨0, ⟨0, by rw [subProfile_zero]; exact ha⟩⟩
        have hr : ∀ z, ∃ w : Subgroup.closure ({vertexRot (subProfile μ a I), τ₁} : Set (Perm _)),
            (w : Perm _) u₀ = z := fun z ↦ by
          have hs := hinl z
          rw [hτ'_eq] at hs
          have hv₀ : v₀ = eI (Sum.inl u₀) := (subDartEquiv_inl_zero μ a b I _).symm
          rw [hv₀] at hs
          have hiff := (sameOrbit_permCongr_iff eI
            (Equiv.Perm.sumCongr (vertexRot (subProfile μ a I)) (vertexRot (subProfile μ b Iᶜ)))
            (Equiv.Perm.sumCongr τ₁ τ₂) (Sum.inl u₀) (Sum.inl z))
          rw [subDartEquiv_rot μ a b I] at hiff
          obtain ⟨w, hw⟩ := hiff.mp hs
          obtain ⟨w₁, _, hw_eq⟩ := mem_closure_sumCongr w.2
          rw [hw_eq, Equiv.Perm.sumCongr_apply, Sum.map_inl] at hw
          exact ⟨w₁, Sum.inl.inj hw⟩
        obtain ⟨w₁, hw₁⟩ := hr x; obtain ⟨w₂, hw₂⟩ := hr y
        exact ⟨w₂ * w₁⁻¹, by
          change (w₂ : Perm _) ((w₁ : Perm _)⁻¹ x) = y
          rw [← hw₁, Perm.inv_def, Equiv.symm_apply_apply, hw₂]⟩⟩
      have hpre₂ : MulAction.IsPretransitive
          (Subgroup.closure ({vertexRot (subProfile μ b Iᶜ), τ₂} : Set (Perm _)))
          (DartType (subProfile μ b Iᶜ)) := ⟨fun x y ↦ by
        let u₁ : DartType (subProfile μ b Iᶜ) := ⟨0, ⟨0, by rw [subProfile_zero]; exact hb⟩⟩
        have hr : ∀ z, ∃ w : Subgroup.closure ({vertexRot (subProfile μ b Iᶜ), τ₂} : Set (Perm _)),
            (w : Perm _) u₁ = z := fun z ↦ by
          have hs : SameO τ' v₁ (eI (Sum.inr z)) := (hcov (eI (Sum.inr z))).resolve_left (hinr z)
          rw [hτ'_eq] at hs
          have hv₁ : v₁ = eI (Sum.inr u₁) := (subDartEquiv_inr_zero μ a b I _).symm
          rw [hv₁] at hs
          have hiff := (sameOrbit_permCongr_iff eI
            (Equiv.Perm.sumCongr (vertexRot (subProfile μ a I)) (vertexRot (subProfile μ b Iᶜ)))
            (Equiv.Perm.sumCongr τ₁ τ₂) (Sum.inr u₁) (Sum.inr z))
          rw [subDartEquiv_rot μ a b I] at hiff
          obtain ⟨w, hw⟩ := hiff.mp hs
          obtain ⟨_, w₂, hw_eq⟩ := mem_closure_sumCongr w.2
          rw [hw_eq, Equiv.Perm.sumCongr_apply, Sum.map_inr] at hw
          exact ⟨w₂, Sum.inr.inj hw⟩
        obtain ⟨w₁, hw₁⟩ := hr x; obtain ⟨w₂, hw₂⟩ := hr y
        exact ⟨w₂ * w₁⁻¹, by
          change (w₂ : Perm _) ((w₁ : Perm _)⁻¹ x) = y
          rw [← hw₁, Perm.inv_def, Equiv.symm_apply_apply, hw₂]⟩⟩
      obtain ⟨g₁, hg₁⟩ := exists_genus_of_connected _ (Nat.succ_pos _) hposI τ₁ hi₁ hf₁ hpre₁
      obtain ⟨g₂, hg₂⟩ := exists_genus_of_connected _ (Nat.succ_pos _) hposIc τ₂ hi₂ hf₂ hpre₂
      have horb : TauCeti.orbitCount (vertexRot ν * τ') =
          TauCeti.orbitCount (vertexRot (subProfile μ a I) * τ₁) +
          TauCeti.orbitCount (vertexRot (subProfile μ b Iᶜ) * τ₂) := by
        rw [hτ'_eq, ← subDartEquiv_rot μ a b I, ← permCongr_mul_eq, Equiv.orbitCount_permCongr]
        have hm : Equiv.Perm.sumCongr (vertexRot (subProfile μ a I))
              (vertexRot (subProfile μ b Iᶜ)) * Equiv.Perm.sumCongr τ₁ τ₂ =
            Equiv.Perm.sumCongr (vertexRot (subProfile μ a I) * τ₁)
              (vertexRot (subProfile μ b Iᶜ) * τ₂) := Equiv.ext fun x ↦ by cases x <;> rfl
        rw [hm, orbitCount_sumCongr]
      have hsum : ∑ i, subProfile μ a I i + ∑ i, subProfile μ b Iᶜ i = ∑ i, ν i :=
        sum_subProfile_add_compl μ a b I
      obtain ⟨s₁, hs₁⟩ := even_iff_two_dvd.mp hg₁.even_sum
      obtain ⟨s₂, hs₂⟩ := even_iff_two_dvd.mp hg₂.even_sum
      have hcI : I.card + Iᶜ.card = n := by
        rw [Finset.card_compl, Fintype.card_fin]
        exact Nat.add_sub_of_le (by simpa using Finset.card_le_univ I)
      have hs1_div : ((∑ i, subProfile μ a I i : ℕ) : ℤ) / 2 = (s₁ : ℤ) := by
        rw [hs₁]; push_cast; omega
      have hs2_div : ((∑ i, subProfile μ b Iᶜ i : ℕ) : ℤ) / 2 = (s₂ : ℤ) := by
        rw [hs₂]; push_cast; omega
      have hsν_div : ((∑ i, ν i : ℕ) : ℤ) / 2 = (s₁ : ℤ) + (s₂ : ℤ) := by
        rw [← hsum, hs₁, hs₂]; push_cast; omega
      have hg_sum : g₁ + g₂ = g := by
        have he1 := hg₁.2.2.2.2.2; have he2 := hg₂.2.2.2.2.2
        rw [horb, hsν_div] at heul; rw [hs1_div] at he1; rw [hs2_div] at he2; omega
      have hg₂_eq : g - (⟨g₁, by omega⟩ : Fin (g + 1)).1 = g₂ := by dsimp only; omega
      refine ⟨⟨⟨g₁, by omega⟩, I, ⟨τ₁, hg₁⟩, ⟨τ₂, hg₂_eq.symm ▸ hg₂⟩⟩, Subtype.ext hτ'_eq.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩), Nat.card_sigma]
    rw [Fin.sum_univ_eq_sum_range (fun g₁ ↦ Nat.card (Σ I : Finset (Fin n),
      {τ₁ : Perm (DartType (subProfile μ a I)) // IsCellGraphMatching g₁ (subProfile μ a I) τ₁} ×
      {τ₂ : Perm (DartType (subProfile μ b Iᶜ)) //
        IsCellGraphMatching (g - g₁) (subProfile μ b Iᶜ) τ₂}))]
    refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
    rw [Nat.card_sigma]
    exact Finset.sum_congr rfl fun I _ ↦ by rw [Nat.card_prod, cellGraphCount_def,
      cellGraphCount_def]
  rw [hcard_valid, hsplit, hconn_card, hdisc_card]

/-! ### 4. Main Combinatorial Recursion, Genus-0 Catalan Formula, and Degree-2 Reduction -/

/-- Edge-contraction and loop-splitting recursion for cell graph counts `N_g(μ)`. -/
theorem cellGraphCount_rec (g : ℕ) {n : ℕ} (μ : Fin (n + 1) → ℕ)
    (hpos : ∀ i, 0 < μ i) (hne2 : ¬ (g = 0 ∧ n = 0 ∧ μ 0 = 2))
    (hne11 : ¬ (g = 0 ∧ n = 1 ∧ μ 0 = 1 ∧ μ 1 = 1)) :
    cellGraphCount g μ =
      (∑ k : Fin n, μ k.succ * cellGraphCount g (mergeProfile μ k)) +
      (if 2 < μ 0 then 2 * cellGraphCount g (Function.update μ 0 (μ 0 - 2)) else 0) +
      (if 2 < μ 0 ∧ 1 ≤ g then
        ∑ a ∈ Finset.Ico 1 (μ 0 - 2), cellGraphCount (g - 1) (splitProfile μ a (μ 0 - 2 - a))
       else 0) +
      (if 2 < μ 0 then
        ∑ a ∈ Finset.Ico 1 (μ 0 - 2), ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin n),
          cellGraphCount g₁ (subProfile μ a I) *
            cellGraphCount (g - g₁) (subProfile μ (μ 0 - 2 - a) Iᶜ)
       else 0) := by
  let d₀ : DartType μ := ⟨0, ⟨0, hpos 0⟩⟩
  have hpart : cellGraphCount g μ =
      ∑ d : DartType μ,
        Nat.card {τ : Perm (DartType μ) // IsCellGraphMatching g μ τ ∧ τ d₀ = d} := by
    rw [cellGraphCount_def, ← Nat.card_sigma]
    exact Nat.card_congr
      { toFun := fun ⟨τ, h⟩ ↦ ⟨τ d₀, ⟨τ, h, rfl⟩⟩
        invFun := fun ⟨_, ⟨τ, h, _⟩⟩ ↦ ⟨τ, h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _, rfl⟩⟩ ↦ rfl }
  rw [hpart, Fintype.sum_sigma, Fin.sum_univ_succ]
  have hnonloop : ∑ k : Fin n, ∑ j : Fin (μ k.succ),
      Nat.card {τ : Perm (DartType μ) // IsCellGraphMatching g μ τ ∧ τ d₀ = ⟨k.succ, j⟩} =
      ∑ k : Fin n, μ k.succ * cellGraphCount g (mergeProfile μ k) :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp only [d₀, card_fiber_nonloop hpos hne11 k, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
  rw [hnonloop]
  have hloop0 : Nat.card {τ : Perm (DartType μ) // IsCellGraphMatching g μ τ ∧ τ d₀ = d₀} = 0 := by
    rw [Nat.card_eq_zero]; left; exact ⟨fun ⟨τ, h, h0⟩ ↦ h.2.2.2.1 d₀ h0⟩
  by_cases hμ0 : 2 < μ 0
  · have hloop : ∑ r : Fin (μ 0),
        Nat.card {τ : Perm (DartType μ) // IsCellGraphMatching g μ τ ∧ τ d₀ = ⟨0, r⟩} =
        2 * cellGraphCount g (Function.update μ 0 (μ 0 - 2)) +
        (if 1 ≤ g then
          ∑ a ∈ Finset.Ico 1 (μ 0 - 2), cellGraphCount (g - 1) (splitProfile μ a (μ 0 - 2 - a))
         else 0) +
        ∑ a ∈ Finset.Ico 1 (μ 0 - 2), ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin n),
          cellGraphCount g₁ (subProfile μ a I) *
            cellGraphCount (g - g₁) (subProfile μ (μ 0 - 2 - a) Iᶜ) := by
      have hconv : ∑ r : Fin (μ 0),
          Nat.card {τ : Perm (DartType μ) // IsCellGraphMatching g μ τ ∧ τ d₀ = ⟨0, r⟩} =
          ∑ r : Fin (μ 0), if hr : r.1 < μ 0 then
            Nat.card {τ : Perm (DartType μ) // IsCellGraphMatching g μ τ ∧ τ d₀ = ⟨0, ⟨r.1, hr⟩⟩}
          else 0 := Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
      rw [hconv, Fin.sum_univ_eq_sum_range (fun r ↦ if hr : r < μ 0 then
        Nat.card {τ : Perm (DartType μ) // IsCellGraphMatching g μ τ ∧ τ d₀ = ⟨0, ⟨r, hr⟩⟩} else 0)]
      have hdecomp : Finset.range (μ 0) =
          insert 0 (insert 1 (insert (μ 0 - 1) (Finset.Ico 2 (μ 0 - 1)))) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hdecomp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp)]
      simp only [hpos 0, ↓reduceDIte, show 1 < μ 0 by omega, show μ 0 - 1 < μ 0 by omega]
      rw [hloop0, zero_add, card_fiber_adj_first hpos hμ0, card_fiber_adj_last hpos hμ0]
      have hmid : ∑ x ∈ Finset.Ico 2 (μ 0 - 1),
          (if hx : x < μ 0 then Nat.card {τ : Perm (DartType μ) //
            IsCellGraphMatching g μ τ ∧ τ d₀ = ⟨0, ⟨x, hx⟩⟩} else 0) =
          ∑ a ∈ Finset.Ico 1 (μ 0 - 2),
            ((if 1 ≤ g then cellGraphCount (g - 1) (splitProfile μ a (μ 0 - 2 - a)) else 0) +
             ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin n),
              cellGraphCount g₁ (subProfile μ a I) *
                cellGraphCount (g - g₁) (subProfile μ (μ 0 - 2 - a) Iᶜ)) := by
        refine Finset.sum_bij (fun x _ ↦ x - 1) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
          (fun a ha ↦ ⟨a + 1, ?_, by omega⟩) (fun x hx ↦ ?_)
        · simp only [Finset.mem_Ico] at hx ⊢; omega
        · simp only [Finset.mem_Ico] at hx₁ hx₂; omega
        · simp only [Finset.mem_Ico] at ha ⊢; omega
        · simp only [Finset.mem_Ico] at hx
          rw [dite_eq_left_of_eq_true (eq_true (by omega))]
          have hfa := card_fiber_nonadj (g := g) hpos (a := x - 1) (b := μ 0 - 2 - (x - 1))
            (by omega) (by omega) (by omega)
          have hx_eq : (⟨0, ⟨x, by omega⟩⟩ : DartType μ) = ⟨0, ⟨x - 1 + 1, by omega⟩⟩ :=
            Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
          dsimp only [d₀]; rw [hx_eq]; exact hfa
      rw [hmid, Finset.sum_add_distrib]
      by_cases hg : 1 ≤ g <;> simp [hg] <;> omega
    rw [hloop]
    by_cases hg : 1 ≤ g <;> simp [hμ0, hg] <;> omega
  · have hloop_zero : ∑ r : Fin (μ 0),
        Nat.card {τ : Perm (DartType μ) // IsCellGraphMatching g μ τ ∧ τ d₀ = ⟨0, r⟩} = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr0 : r.1 = 0
      · have : (⟨0, r⟩ : DartType μ) = d₀ := Sigma.ext rfl (heq_of_eq (Fin.ext hr0))
        rw [this]; exact hloop0
      · have hμ0_eq : μ 0 = 2 := by have := r.2; omega
        have hr1 : r.1 = 1 := by have := r.2; omega
        rw [Nat.card_eq_zero]; left; refine ⟨fun ⟨τ, hτ, hd01⟩ ↦ ?_⟩
        have hd : d₀ ≠ ⟨0, r⟩ := fun h ↦
          hr0 (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).symm
        have hd10 : τ ⟨0, r⟩ = d₀ := by rw [← hd01, hτ.2.2.1]
        have hrot0 : vertexRot μ d₀ = ⟨0, r⟩ := Sigma.ext rfl (heq_of_eq (Fin.ext (by
          change (finRotate (μ 0) ⟨0, hpos 0⟩).1 = r.1
          rw [finRotate_val]; exact (congrArg (1 % ·) hμ0_eq).trans hr1.symm)))
        have hrot1 : vertexRot μ ⟨0, r⟩ = d₀ := Sigma.ext rfl (heq_of_eq (Fin.ext (by
          change (finRotate (μ 0) r).1 = 0
          rw [finRotate_val]; rw [hr1]; exact (congrArg (2 % ·) hμ0_eq).trans rfl)))
        have hclosed := closed_pair_of_pretransitive hd (Or.inr hrot0) (Or.inl hrot1)
          hd01 hd10 hτ.2.2.2.2.1
        have hn0 : n = 0 := by
          by_contra hn; obtain ⟨k⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
          exact (hclosed ⟨k.succ, ⟨0, hpos k.succ⟩⟩).elim
            (fun h ↦ Fin.succ_ne_zero k (Sigma.mk.inj_iff.mp h).1)
            (fun h ↦ Fin.succ_ne_zero k (Sigma.mk.inj_iff.mp h).1)
        subst hn0
        have hmul1 : vertexRot μ * τ = 1 := Equiv.ext fun x ↦ by
          rcases hclosed x with rfl | rfl
          · change vertexRot μ (τ d₀) = d₀; rw [hd01, hrot1]
          · change vertexRot μ (τ ⟨0, r⟩) = ⟨0, r⟩; rw [hd10, hrot0]
        have horb : TauCeti.orbitCount (vertexRot μ * τ) = 2 := by
          rw [hmul1, TauCeti.orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_sigma,
            Fin.sum_univ_one, hμ0_eq, Fintype.card_fin]
        have heul := hτ.2.2.2.2.2; rw [horb, Fin.sum_univ_one, hμ0_eq] at heul; norm_num at heul
        exact hne2 ⟨by omega, rfl, hμ0_eq⟩
    rw [hloop_zero, zero_add]; simp [hμ0]

/-- Genus-0 one-vertex cell graph count equals the `m`-th Catalan number:
`N_0(2m) = C_m` for all `m > 0`. -/
theorem cellGraphCount_zero_one_even {m : ℕ} (hm : 0 < m) :
    cellGraphCount 0 ![2 * m] = catalan m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · exact absurd hm (Nat.lt_irrefl 0)
    · simpa using cellGraphCount_zero_two_base
    · have hpos : ∀ i : Fin 1, 0 < (![2 * (k + 2)] : Fin 1 → ℕ) i := fun i ↦ by
        fin_cases i; simp
      have hrec := cellGraphCount_rec 0 ![2 * (k + 2)] hpos (by simp) (by simp)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Matrix.cons_val_zero,
        show 2 < 2 * (k + 2) by omega, ↓reduceIte, show ¬ (1 ≤ 0) by omega, and_false, add_zero,
        Finset.range_one, Finset.sum_singleton, Nat.sub_zero] at hrec
      have hupd : Function.update (![2 * (k + 2)] : Fin 1 → ℕ) 0 (2 * (k + 2) - 2) =
          ![2 * (k + 1)] := funext fun i ↦ by fin_cases i; simp; omega
      rw [hupd, ih (k + 1) (by omega) (by omega)] at hrec
      have hsub : ∀ (a : ℕ) (I : Finset (Fin 0)),
          subProfile (![2 * (k + 2)] : Fin 1 → ℕ) a I =
            (![a] : Fin 1 → ℕ) ∘ (finCongr (by simp [Finset.eq_empty_of_isEmpty I])) := fun a I ↦ by
        ext i; have hI : I.card = 0 := by simp [Finset.eq_empty_of_isEmpty I]
        have hi : i = 0 := Fin.ext (by have := i.2; omega)
        subst hi; simp [subProfile_zero]
      have hterm : ∑ a ∈ Finset.Ico 1 (2 * (k + 2) - 2), ∑ I : Finset (Fin 0),
          cellGraphCount 0 (subProfile ![2 * (k + 2)] a I) *
          cellGraphCount 0 (subProfile ![2 * (k + 2)] (2 * (k + 2) - 2 - a) Iᶜ) =
          ∑ j ∈ Finset.Ico 1 (k + 1), catalan j * catalan (k + 1 - j) := by
        have hsum1 : ∀ a ∈ Finset.Ico 1 (2 * (k + 2) - 2),
            ∑ I : Finset (Fin 0),
              cellGraphCount 0 (subProfile ![2 * (k + 2)] a I) *
              cellGraphCount 0 (subProfile ![2 * (k + 2)] (2 * (k + 2) - 2 - a) Iᶜ) =
            cellGraphCount 0 ![a] * cellGraphCount 0 ![2 * (k + 2) - 2 - a] := fun a _ ↦ by
          rw [Fintype.sum_unique]
          rw [hsub a default, cellGraphCount_comp_equiv,
            hsub (2 * (k + 2) - 2 - a) defaultᶜ, cellGraphCount_comp_equiv]
        rw [Finset.sum_congr rfl hsum1]
        have hodd : ∀ a ∈ Finset.Ico 1 (2 * (k + 2) - 2),
            a % 2 ≠ 0 → cellGraphCount 0 ![a] * cellGraphCount 0 ![2 * (k + 2) - 2 - a] = 0 :=
          fun a _ ha ↦ by
            rw [cellGraphCount_of_odd_sum 0 (by
              simp only [Fin.sum_univ_one, Matrix.cons_val_zero]; exact Nat.odd_iff.mpr (by omega)),
              zero_mul]
        rw [← Finset.sum_filter_of_ne (p := fun a ↦ a % 2 = 0) (fun a ha hne ↦ by
          by_contra hmod; exact hne (hodd a ha hmod))]
        refine Finset.sum_bij (fun a _ ↦ a / 2) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
          (fun j hj ↦ ⟨2 * j, ?_, by omega⟩) (fun a ha ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_Ico] at ha ⊢; omega
        · simp only [Finset.mem_filter, Finset.mem_Ico] at ha₁ ha₂; omega
        · simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢; omega
        · simp only [Finset.mem_filter, Finset.mem_Ico] at ha
          have ha_eq : a = 2 * (a / 2) := by omega
          have hb_eq : 2 * (k + 2) - 2 - a = 2 * (k + 1 - a / 2) := by omega
          have h1 : cellGraphCount 0 ![a] = catalan (a / 2) := by
            have := ih (a / 2) (by omega) (by omega); rwa [← ha_eq] at this
          have h2 : cellGraphCount 0 ![2 * (k + 2) - 2 - a] = catalan (k + 1 - a / 2) := by
            have := ih (k + 1 - a / 2) (by omega) (by omega); rwa [← hb_eq] at this
          rw [h1, h2]
      rw [hrec, hterm, catalan_succ (k + 1),
        Fin.sum_univ_eq_sum_range (fun j ↦ catalan j * catalan (k + 1 - j))]
      have hrange : Finset.range (k + 2) = insert 0 (insert (k + 1) (Finset.Ico 1 (k + 1))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Nat.sub_zero, Nat.sub_self, catalan_zero]
      omega

/-- Removing a degree-2 vertex multiplies the cell graph count by the sum of the remaining
degrees: `N_g(2, μ₁, …, μₙ) = (∑ k, μ_k) · N_g(μ₁, …, μₙ)`. -/
theorem cellGraphCount_two_head (g : ℕ) {n : ℕ} (μ : Fin (n + 1) → ℕ) :
    cellGraphCount g (Fin.cons 2 μ) = (∑ k, μ k) * cellGraphCount g μ := by
  by_cases hpos : ∀ i, 0 < μ i
  · have hpos' : ∀ i : Fin (n + 2), 0 < (Fin.cons 2 μ : Fin (n + 2) → ℕ) i := fun i ↦ by
      induction i using Fin.cases with
      | zero => simp [Fin.cons]
      | succ k => simpa using hpos k
    have hrec := cellGraphCount_rec g (Fin.cons 2 μ) hpos' (by simp) (by simp)
    simp only [Fin.cons_zero, lt_self_iff_false, ↓reduceIte, false_and, add_zero,
      Fin.cons_succ] at hrec
    rw [hrec, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmerge : mergeProfile (Fin.cons 2 μ) k = μ := funext fun i ↦ by
      by_cases hik : i = k
      · subst hik; rw [mergeProfile_self]; simp
      · rw [mergeProfile_of_ne _ hik]; simp
    rw [hmerge]
  · push Not at hpos; obtain ⟨i, hi⟩ := hpos
    have hi0 : μ i = 0 := Nat.eq_zero_of_le_zero hi
    rw [cellGraphCount_of_exists_zero g ⟨i.succ, by simpa using hi0⟩,
      cellGraphCount_of_exists_zero g ⟨i, hi0⟩, mul_zero]

end PaperLib.CellGraph
