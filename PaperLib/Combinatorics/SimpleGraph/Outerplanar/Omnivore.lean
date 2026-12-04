module

public import PaperLib.Combinatorics.GraphMinor.CompleteTernaryTree
public import PaperLib.Combinatorics.GraphMinor.PumpkinBlock
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Hamiltonian
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Noncrossing

import PaperLib.Combinatorics.GraphMinor.Contraction

/-!
# Outerplanar Dual Triangulations as a Universal Minor Omnivore

Defines the parametric sequence of outerplanar triangulations
`SimpleGraph.outerplanarDualTriangulation` (`m ↦ SimpleGraph (Fin (3 * 2 ^ m))`), proves that
every member is non-crossing, outerplanar, and biconnected, establishes induced-subgraph
monotonicity in `m`, proves that every finite outerplanar simple graph admits a non-crossing
vertex ordering and embeds as a subgraph copy into `outerplanarDualTriangulation n`, characterizes
finite outerplanarity by minor containment in `outerplanarDualTriangulation m`, and deduces
unbounded pathwidth across the family.

## Main declarations

* `SimpleGraph.outerplanarDualTriangulation`, `SimpleGraph.outerplanarDualTriangulation_zero`,
  `SimpleGraph.outerplanarDualTriangulation_succ_adj`,
  `SimpleGraph.outerplanarDualTriangulation_succ_adj_iff_even`,
  `SimpleGraph.instDecidableRelOuterplanarDualTriangulationAdj`.
* `SimpleGraph.hasNoncrossingEdges_outerplanarDualTriangulation`,
  `SimpleGraph.isOuterplanar_outerplanarDualTriangulation`,
  `SimpleGraph.isBiconnected_outerplanarDualTriangulation`.
* `SimpleGraph.outerplanarDualTriangulationSuccEmb`,
  `SimpleGraph.outerplanarDualTriangulationSuccEmb_apply`,
  `SimpleGraph.outerplanarDualTriangulationMonoEmb`,
  `SimpleGraph.isMinor_outerplanarDualTriangulation_of_le`.
* `SimpleGraph.IsOuterplanar.exists_noncrossingEdges_equiv`,
  `SimpleGraph.HasNoncrossingEdges.exists_copy_outerplanarDualTriangulation`,
  `SimpleGraph.IsOuterplanar.exists_isMinor_outerplanarDualTriangulation`,
  `SimpleGraph.isOuterplanar_iff_exists_isMinor_outerplanarDualTriangulation`,
  `SimpleGraph.exists_le_pathwidth_outerplanarDualTriangulation`.
-/

public section

namespace SimpleGraph

/-! ### 1. Parametric Outerplanar Dual Triangulations -/

section DualTriangulation

/-- The parametric outerplanar triangulation $\mathscr{T}^*_m$ on `Fin (3 * 2 ^ m)`:
$m = 0$ is the triangle `cycleGraph 3`, and step $m + 1$ adds the outer cycle
`cycleGraph (3 * 2 ^ (m + 1))` to the level-$m$ graph lifted onto the even vertices `2 * i`. -/
@[expose] def outerplanarDualTriangulation (m : ℕ) : SimpleGraph (Fin (3 * 2 ^ m)) :=
  Nat.rec (motive := fun m ↦ SimpleGraph (Fin (3 * 2 ^ m))) (cycleGraph 3)
    (fun m prev ↦
      { Adj := fun u v ↦ (cycleGraph (3 * 2 ^ (m + 1))).Adj u v ∨
          ∃ i j : Fin (3 * 2 ^ m),
            u.val = 2 * i.val ∧ v.val = 2 * j.val ∧ prev.Adj i j
        symm := ⟨fun u v h ↦ h.elim (fun hc ↦ Or.inl hc.symm)
          fun ⟨i, j, hi, hj, hij⟩ ↦ Or.inr ⟨j, i, hj, hi, hij.symm⟩⟩
        loopless := ⟨fun u h ↦ h.elim (fun hc ↦ (cycleGraph _).loopless.irrefl u hc)
          fun ⟨i, j, hi, hj, hij⟩ ↦ hij.ne <| Fin.ext (by omega)⟩ })
    m

/-- Base case `outerplanarDualTriangulation 0 = cycleGraph 3`. -/
@[simp, grind =]
theorem outerplanarDualTriangulation_zero :
    outerplanarDualTriangulation 0 = cycleGraph 3 := rfl

/-- Adjacency characterization for `outerplanarDualTriangulation (m + 1)`. -/
@[simp, grind =]
theorem outerplanarDualTriangulation_succ_adj {m : ℕ} {u v : Fin (3 * 2 ^ (m + 1))} :
    (outerplanarDualTriangulation (m + 1)).Adj u v ↔
      (cycleGraph (3 * 2 ^ (m + 1))).Adj u v ∨
        ∃ i j : Fin (3 * 2 ^ m),
          u.val = 2 * i.val ∧ v.val = 2 * j.val ∧ (outerplanarDualTriangulation m).Adj i j :=
  Iff.rfl

/-- Parity-based adjacency characterization for `outerplanarDualTriangulation (m + 1)`. -/
theorem outerplanarDualTriangulation_succ_adj_iff_even {m : ℕ}
    {u v : Fin (3 * 2 ^ (m + 1))} :
    (outerplanarDualTriangulation (m + 1)).Adj u v ↔
      (cycleGraph (3 * 2 ^ (m + 1))).Adj u v ∨
        (u.val % 2 = 0 ∧ v.val % 2 = 0 ∧
          (outerplanarDualTriangulation m).Adj
            ⟨u.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt
              (by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (3 * 2 ^ m) 2]))⟩
            ⟨v.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt
              (by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (3 * 2 ^ m) 2]))⟩) := by
  rw [outerplanarDualTriangulation_succ_adj]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, j, hi, hj, hij⟩
    refine ⟨by omega, by omega, ?_⟩
    have hi' : (⟨u.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt
        (by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (3 * 2 ^ m) 2]))⟩ :
        Fin (3 * 2 ^ m)) = i := Fin.ext (by dsimp; omega)
    have hj' : (⟨v.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt
        (by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (3 * 2 ^ m) 2]))⟩ :
        Fin (3 * 2 ^ m)) = j := Fin.ext (by dsimp; omega)
    rwa [hi', hj']
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨⟨u.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt
        (by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (3 * 2 ^ m) 2]))⟩,
      ⟨v.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt
        (by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (3 * 2 ^ m) 2]))⟩,
      by dsimp; omega, by dsimp; omega, hadj⟩

/-- Computable adjacency decidability for `outerplanarDualTriangulation m`. -/
instance instDecidableRelOuterplanarDualTriangulationAdj :
    (m : ℕ) → DecidableRel (outerplanarDualTriangulation m).Adj
  | 0 => fun u v ↦
    decidable_of_iff ((cycleGraph 3).Adj u v) (by rw [outerplanarDualTriangulation_zero])
  | m + 1 => fun u v ↦
    let _ := instDecidableRelOuterplanarDualTriangulationAdj m
    decidable_of_iff
      ((cycleGraph (3 * 2 ^ (m + 1))).Adj u v ∨
        (u.val % 2 = 0 ∧ v.val % 2 = 0 ∧
          (outerplanarDualTriangulation m).Adj
            ⟨u.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt
              (by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (3 * 2 ^ m) 2]))⟩
            ⟨v.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt
              (by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (3 * 2 ^ m) 2]))⟩))
      outerplanarDualTriangulation_succ_adj_iff_even.symm

private lemma fin_sub_val {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  change (n - b.val + a.val) % n = _
  have ha := a.isLt
  have hb := b.isLt
  split_ifs with hba
  · have hge : n ≤ n - b.val + a.val := by omega
    rw [Nat.mod_eq_sub_mod hge, show n - b.val + a.val - n = a.val - b.val by omega,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private lemma not_cycleGraph_adj_of_lt_lt_lt {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ¬ (cycleGraph n).Adj a c ∧ ¬ (cycleGraph n).Adj b d := by
  rw [Fin.lt_def] at hab hbc hcd
  have hc := c.isLt
  have hd := d.isLt
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    rw [cycleGraph_adj', fin_sub_val, fin_sub_val] at h <;>
    split_ifs at h <;> omega

/-- Every triangulation `outerplanarDualTriangulation m` has pairwise non-crossing edges on
`Fin (3 * 2 ^ m)`. -/
theorem hasNoncrossingEdges_outerplanarDualTriangulation (m : ℕ) :
    (outerplanarDualTriangulation m).HasNoncrossingEdges := by
  induction m with
  | zero =>
    rw [outerplanarDualTriangulation_zero]
    exact hasNoncrossingEdges_cycleGraph 3
  | succ m ih =>
    rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
    have hno := not_cycleGraph_adj_of_lt_lt_lt hij hjk hkl
    rw [outerplanarDualTriangulation_succ_adj] at hik hjl
    obtain ⟨i', k', hi, hk, hik'⟩ := hik.resolve_left hno.1
    obtain ⟨j', l', hj, hl, hjl'⟩ := hjl.resolve_left hno.2
    rw [Fin.lt_def] at hij hjk hkl
    exact ih ⟨i', j', k', l',
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega),
      hik', hjl'⟩

/-- Every triangulation `outerplanarDualTriangulation m` is outerplanar. -/
theorem isOuterplanar_outerplanarDualTriangulation (m : ℕ) :
    (outerplanarDualTriangulation m).IsOuterplanar :=
  (hasNoncrossingEdges_outerplanarDualTriangulation m).isOuterplanar

private lemma cycleGraph_le_outerplanarDualTriangulation (m : ℕ) :
    cycleGraph (3 * 2 ^ m) ≤ outerplanarDualTriangulation m := by
  cases m with
  | zero => exact le_rfl
  | succ m =>
    intro u v h
    exact outerplanarDualTriangulation_succ_adj.mpr (Or.inl h)

/-- Every triangulation `outerplanarDualTriangulation m` is biconnected. -/
theorem isBiconnected_outerplanarDualTriangulation (m : ℕ) :
    (outerplanarDualTriangulation m).IsBiconnected := by
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h3 : 3 ≤ 3 * 2 ^ m := by omega
  have hle := cycleGraph_le_outerplanarDualTriangulation m
  have hcyc_conn : (cycleGraph (3 * 2 ^ m)).Connected := by
    obtain ⟨k, hk⟩ : ∃ k, 3 * 2 ^ m = k + 1 := ⟨3 * 2 ^ m - 1, by omega⟩
    rw [hk]
    exact connected_cycleGraph_add_one
  have hconn : (outerplanarDualTriangulation m).Connected := hcyc_conn.mono hle
  refine ⟨hconn, fun v ↦ ?_⟩
  rw [hconn.isCutVertex_iff_not_preconnected]
  have hcyc_pre :
      ((cycleGraph (3 * 2 ^ m)).induce ({v}ᶜ : Set (Fin (3 * 2 ^ m)))).Preconnected :=
    not_not.mp ((hcyc_conn.isCutVertex_iff_not_preconnected.not).mp
      (not_isCutVertex_cycleGraph h3 v))
  exact not_not.mpr <|
    hcyc_pre.mono (G' := (outerplanarDualTriangulation m).induce ({v}ᶜ : Set _))
      fun x y hxy ↦ hle hxy

/-- Induced subgraph embedding lifting `outerplanarDualTriangulation m` onto the even vertices of
`outerplanarDualTriangulation (m + 1)`. -/
@[expose] def outerplanarDualTriangulationSuccEmb (m : ℕ) :
    outerplanarDualTriangulation m ↪g outerplanarDualTriangulation (m + 1) where
  toFun i := ⟨2 * i.val, by have hi := i.isLt; rw [Nat.pow_succ]; omega⟩
  inj' i j h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  map_rel_iff' := by
    intro i j
    change (outerplanarDualTriangulation (m + 1)).Adj
        ⟨2 * i.val, _⟩ ⟨2 * j.val, _⟩ ↔
      (outerplanarDualTriangulation m).Adj i j
    rw [outerplanarDualTriangulation_succ_adj]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨i, j, rfl, rfl, h⟩⟩
    rcases h with hcyc | ⟨i', j', hi, hj, hadj⟩
    · rw [cycleGraph_adj', fin_sub_val, fin_sub_val] at hcyc
      have hpow : 3 * 2 ^ (m + 1) = 2 * (3 * 2 ^ m) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (3 * 2 ^ m) 2]
      change (if 2 * j.val ≤ 2 * i.val then 2 * i.val - 2 * j.val
        else 3 * 2 ^ (m + 1) + 2 * i.val - 2 * j.val) = 1 ∨
        (if 2 * i.val ≤ 2 * j.val then 2 * j.val - 2 * i.val
          else 3 * 2 ^ (m + 1) + 2 * j.val - 2 * i.val) = 1 at hcyc
      split_ifs at hcyc <;> omega
    · dsimp at hi hj
      have hi' : i = i' := Fin.ext (by omega)
      have hj' : j = j' := Fin.ext (by omega)
      rwa [hi', hj']

/-- Explicit formula for `outerplanarDualTriangulationSuccEmb`. -/
@[simp]
theorem outerplanarDualTriangulationSuccEmb_apply (m : ℕ) (i : Fin (3 * 2 ^ m)) :
    outerplanarDualTriangulationSuccEmb m i =
      ⟨2 * i.val, by have hi := i.isLt; rw [Nat.pow_succ]; omega⟩ := rfl

/-- Induced subgraph embedding of `outerplanarDualTriangulation m₁` into
`outerplanarDualTriangulation m₂` whenever `m₁ ≤ m₂`. -/
def outerplanarDualTriangulationMonoEmb {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    outerplanarDualTriangulation m₁ ↪g outerplanarDualTriangulation m₂ :=
  Nat.leRec .refl (fun m _ e ↦ e.trans (outerplanarDualTriangulationSuccEmb m)) h

/-- Graph minor monotonicity of `outerplanarDualTriangulation m` in `m`. -/
theorem isMinor_outerplanarDualTriangulation_of_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    IsMinor (outerplanarDualTriangulation m₁) (outerplanarDualTriangulation m₂) :=
  (outerplanarDualTriangulationMonoEmb h).isMinor

end DualTriangulation

/-! ### 2. Non-Crossing Vertex Orderings and Subgraph Embeddings into $\mathscr{T}^*_n$ -/

section NoncrossingOrdering

private lemma isOuterplanar_exists_noncrossingEdges_equiv_aux :
    ∀ (n : ℕ) {W : Type*} [Finite W] {G : SimpleGraph W},
      Nat.card W = n → G.IsOuterplanar →
        ∃ e : Fin (Nat.card W) ≃ W, (G.comap e.toEmbedding).HasNoncrossingEdges := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ G hcard hG
    let _ : Fintype W := Fintype.ofFinite W
    classical
    by_cases hn3 : n ≤ 3
    · let e : Fin (Nat.card W) ≃ W :=
        (finCongr (by rw [Nat.card_eq_fintype_card])).trans (Fintype.equivFin W).symm
      refine ⟨e, ?_⟩
      rintro ⟨i, j, k, l, hij, hjk, hkl, -, -⟩
      rw [Fin.lt_def] at hij hjk hkl
      have hl := l.isLt
      omega
    · have hn4 : 4 ≤ n := by omega
      have hneW : Nonempty W := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card W)).1
      by_cases hconn : G.Connected
      · by_cases hcut : ∃ v : W, G.IsCutVertex v
        · obtain ⟨v, hv⟩ := hcut
          obtain ⟨S₁, S₂, hcov, hint, hne₁, hne₂, hno_cross, -⟩ := hv.exists_vertex_cut_union
          have hv1 : v ∈ S₁ := ((Set.ext_iff.mp hint v).mpr rfl).1
          have hv2 : v ∈ S₂ := ((Set.ext_iff.mp hint v).mpr rfl).2
          have hcard1_lt : Nat.card S₁ < n := by
            obtain ⟨y, hy2, hyv⟩ := hne₂
            have hy1 : y ∉ S₁ := fun hy1 ↦ hyv (Set.mem_singleton_iff.mp (hint ▸ ⟨hy1, hy2⟩))
            rw [← hcard, Nat.card_coe_set_eq, ← Set.ncard_univ]
            exact Set.ncard_lt_ncard ⟨Set.subset_univ S₁, fun h ↦ hy1 (h (Set.mem_univ y))⟩
              Set.finite_univ
          have hcard2_lt : Nat.card S₂ < n := by
            obtain ⟨x, hx1, hxv⟩ := hne₁
            have hx2 : x ∉ S₂ := fun hx2 ↦ hxv (Set.mem_singleton_iff.mp (hint ▸ ⟨hx1, hx2⟩))
            rw [← hcard, Nat.card_coe_set_eq, ← Set.ncard_univ]
            exact Set.ncard_lt_ncard ⟨Set.subset_univ S₂, fun h ↦ hx2 (h (Set.mem_univ x))⟩
              Set.finite_univ
          have hcard1_ge2 : 2 ≤ Nat.card S₁ := by
            obtain ⟨x, hx1, hxv⟩ := hne₁
            rw [Nat.card_coe_set_eq]
            have hsub : ({v, x} : Set W) ⊆ S₁ := by
              rintro z (rfl | rfl); exacts [hv1, hx1]
            have h2 : ({v, x} : Set W).ncard = 2 := Set.ncard_pair (Ne.symm hxv)
            rw [← h2]
            exact Set.ncard_le_ncard hsub (Set.toFinite S₁)
          have hcard2_ge2 : 2 ≤ Nat.card S₂ := by
            obtain ⟨y, hy2, hyv⟩ := hne₂
            rw [Nat.card_coe_set_eq]
            have hsub : ({v, y} : Set W) ⊆ S₂ := by
              rintro z (rfl | rfl); exacts [hv2, hy2]
            have h2 : ({v, y} : Set W).ncard = 2 := Set.ncard_pair (Ne.symm hyv)
            rw [← h2]
            exact Set.ncard_le_ncard hsub (Set.toFinite S₂)
          have hsum_card : Nat.card S₁ + Nat.card S₂ = Nat.card W + 1 := by
            have huc := Set.ncard_union_add_ncard_inter S₁ S₂
              (Set.toFinite S₁) (Set.toFinite S₂)
            rw [hcov, hint, Set.ncard_univ, Set.ncard_singleton,
              ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at huc
            omega
          obtain ⟨e₁', he₁'⟩ := ih (Nat.card S₁) hcard1_lt rfl (hG.induce S₁)
          obtain ⟨e₂', he₂'⟩ := ih (Nat.card S₂) hcard2_lt rfl (hG.induce S₂)
          let n₁ := Nat.card S₁
          let n₂ := Nat.card S₂
          let _ : NeZero n₁ := ⟨by omega⟩
          let _ : NeZero n₂ := ⟨by omega⟩
          let s₁ : Fin n₁ := e₁'.symm ⟨v, hv1⟩
          let s₂ : Fin n₂ := e₂'.symm ⟨v, hv2⟩
          let e₁ : Fin n₁ ≃ S₁ := (finCycle s₁).trans e₁'
          let e₂ : Fin n₂ ≃ S₂ := (finCycle s₂).trans e₂'
          have heq₁ : (G.induce S₁).comap e₁.toEmbedding =
              ((G.induce S₁).comap e₁'.toEmbedding).comap (finCycle s₁).toEmbedding := by
            ext u v; rfl
          have heq₂ : (G.induce S₂).comap e₂.toEmbedding =
              ((G.induce S₂).comap e₂'.toEmbedding).comap (finCycle s₂).toEmbedding := by
            ext u v; rfl
          have he₁_nc : ((G.induce S₁).comap e₁.toEmbedding).HasNoncrossingEdges :=
            heq₁ ▸ he₁'.comap_finCycle s₁
          have he₂_nc : ((G.induce S₂).comap e₂.toEmbedding).HasNoncrossingEdges :=
            heq₂ ▸ he₂'.comap_finCycle s₂
          have he₁_0 : (e₁ ⟨0, by omega⟩).1 = v := by
            have h0 : (⟨0, by omega⟩ : Fin n₁) = 0 := rfl
            rw [h0]
            change (e₁' (finCycle s₁ 0)).1 = v
            simp only [finCycle_apply, zero_add]
            exact congrArg Subtype.val (e₁'.apply_symm_apply ⟨v, hv1⟩)
          have he₂_0 : (e₂ ⟨0, by omega⟩).1 = v := by
            have h0 : (⟨0, by omega⟩ : Fin n₂) = 0 := rfl
            rw [h0]
            change (e₂' (finCycle s₂ 0)).1 = v
            simp only [finCycle_apply, zero_add]
            exact congrArg Subtype.val (e₂'.apply_symm_apply ⟨v, hv2⟩)
          let f : Fin (Nat.card W) → W := fun t ↦
            if ht : t.val < n₁ then (e₁ ⟨t.val, ht⟩).1
            else (e₂ ⟨t.val - (n₁ - 1), by omega⟩).1
          have hf_s1_diff : ∀ t : Fin (Nat.card W), 0 < t.val → t.val < n₁ → f t ∈ S₁ \ {v} := by
            intro t ht0 ht1
            simp only [f, ht1, ↓reduceDIte]
            refine ⟨(e₁ ⟨t.val, ht1⟩).2, fun htv ↦ ?_⟩
            have hsub : e₁ ⟨t.val, ht1⟩ = e₁ ⟨0, by omega⟩ := Subtype.ext (htv.trans he₁_0.symm)
            have hinj := congrArg Fin.val (e₁.injective hsub)
            dsimp at hinj
            omega
          have hf_s2_diff : ∀ t : Fin (Nat.card W), n₁ ≤ t.val → f t ∈ S₂ \ {v} := by
            intro t htn1
            have hnot : ¬ t.val < n₁ := by omega
            simp only [f, hnot, ↓reduceDIte]
            refine ⟨(e₂ ⟨t.val - (n₁ - 1), by omega⟩).2, fun htv ↦ ?_⟩
            have hsub : e₂ ⟨t.val - (n₁ - 1), by omega⟩ = e₂ ⟨0, by omega⟩ :=
              Subtype.ext (htv.trans he₂_0.symm)
            have hinj := congrArg Fin.val (e₂.injective hsub)
            dsimp at hinj
            omega
          have hf_inj : Function.Injective f := by
            intro t₁ t₂ heq
            by_cases h1 : t₁.val < n₁ <;> by_cases h2 : t₂.val < n₁
            · simp only [f, h1, h2, ↓reduceDIte] at heq
              have hinj := congrArg Fin.val (e₁.injective (Subtype.ext heq))
              exact Fin.ext (by simpa using hinj)
            · have ht₂ : f t₂ ∈ S₂ \ {v} := hf_s2_diff t₂ (by omega)
              have ht₁ : f t₁ ∈ S₁ := by simp only [f, h1, ↓reduceDIte]; exact (e₁ ⟨t₁.val, h1⟩).2
              have hv_eq : f t₁ ∈ S₁ ∩ S₂ := ⟨ht₁, heq ▸ ht₂.1⟩
              rw [hint, Set.mem_singleton_iff] at hv_eq
              exact False.elim (ht₂.2 (heq.symm.trans hv_eq))
            · have ht₁ : f t₁ ∈ S₂ \ {v} := hf_s2_diff t₁ (by omega)
              have ht₂ : f t₂ ∈ S₁ := by simp only [f, h2, ↓reduceDIte]; exact (e₁ ⟨t₂.val, h2⟩).2
              have hv_eq : f t₂ ∈ S₁ ∩ S₂ := ⟨ht₂, heq.symm ▸ ht₁.1⟩
              rw [hint, Set.mem_singleton_iff] at hv_eq
              exact False.elim (ht₁.2 (heq.trans hv_eq))
            · simp only [f, h1, h2, ↓reduceDIte] at heq
              have hinj := congrArg Fin.val (e₂.injective (Subtype.ext heq))
              dsimp at hinj
              exact Fin.ext (by omega)
          let e : Fin (Nat.card W) ≃ W :=
            Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
              ⟨hf_inj, by simp [Nat.card_eq_fintype_card]⟩)
          refine ⟨e, ?_⟩
          rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
          change G.Adj (f i) (f k) at hik
          change G.Adj (f j) (f l) at hjl
          rw [Fin.lt_def] at hij hjk hkl
          have case_s1 : ∀ {a b c d : Fin (Nat.card W)},
              a.val < b.val → b.val < c.val → c.val < d.val → d.val < n₁ →
              G.Adj (f a) (f c) → G.Adj (f b) (f d) → False := by
            intro a b c d hab hbc hcd hd hac hbd
            have hac' : ((G.induce S₁).comap e₁.toEmbedding).Adj
                ⟨a.val, by omega⟩ ⟨c.val, by omega⟩ := by
              change G.Adj (e₁ ⟨a.val, by omega⟩).1 (e₁ ⟨c.val, by omega⟩).1
              simpa [f, show a.val < n₁ by omega, show c.val < n₁ by omega] using hac
            have hbd' : ((G.induce S₁).comap e₁.toEmbedding).Adj
                ⟨b.val, by omega⟩ ⟨d.val, by omega⟩ := by
              change G.Adj (e₁ ⟨b.val, by omega⟩).1 (e₁ ⟨d.val, by omega⟩).1
              simpa [f, show b.val < n₁ by omega, show d.val < n₁ by omega] using hbd
            exact he₁_nc ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩,
              ⟨d.val, by omega⟩, Fin.lt_def.mpr hab, Fin.lt_def.mpr hbc, Fin.lt_def.mpr hcd,
              hac', hbd'⟩
          have case_s2 : ∀ {a b c d : Fin (Nat.card W)},
              (a.val = 0 ∨ n₁ ≤ a.val) → a.val < b.val → n₁ ≤ b.val → b.val < c.val →
              c.val < d.val → G.Adj (f a) (f c) → G.Adj (f b) (f d) → False := by
            intro a b c d ha hab hb hbc hcd hac hbd
            let idx : ∀ t : Fin (Nat.card W), t.val = 0 ∨ n₁ ≤ t.val → Fin n₂ := fun t ht ↦
              if ht0 : t.val = 0 then ⟨0, by omega⟩ else ⟨t.val - (n₁ - 1), by omega⟩
            have hidx_eq : ∀ (t : Fin (Nat.card W)) (ht : t.val = 0 ∨ n₁ ≤ t.val),
                (e₂ (idx t ht)).1 = f t := fun t ht ↦ by
              dsimp only [idx]
              split_ifs with ht0
              · have ht_lt : t.val < n₁ := by omega
                have ht_mk : (⟨t.val, ht_lt⟩ : Fin n₁) = ⟨0, by omega⟩ := Fin.ext ht0
                simp only [f, ht_lt, ↓reduceDIte, ht_mk, he₁_0, he₂_0]
              · have hnot : ¬ t.val < n₁ := by omega
                simp only [f, hnot, ↓reduceDIte]
            have hidx_lt : ∀ {t₁ t₂ : Fin (Nat.card W)} (h₁ : t₁.val = 0 ∨ n₁ ≤ t₁.val)
                (h₂ : n₁ ≤ t₂.val), t₁.val < t₂.val → idx t₁ h₁ < idx t₂ (Or.inr h₂) := by
              intro t₁ t₂ h₁ h₂ hlt
              rw [Fin.lt_def]
              dsimp only [idx]
              split_ifs <;> dsimp <;> omega
            have hac' : ((G.induce S₂).comap e₂.toEmbedding).Adj
                (idx a ha) (idx c (Or.inr (by omega))) := by
              change G.Adj (e₂ (idx a ha)).1 (e₂ (idx c (Or.inr (by omega)))).1
              rwa [hidx_eq a ha, hidx_eq c (Or.inr (by omega))]
            have hbd' : ((G.induce S₂).comap e₂.toEmbedding).Adj
                (idx b (Or.inr hb)) (idx d (Or.inr (by omega))) := by
              change G.Adj (e₂ (idx b (Or.inr hb))).1 (e₂ (idx d (Or.inr (by omega)))).1
              rwa [hidx_eq b (Or.inr hb), hidx_eq d (Or.inr (by omega))]
            exact he₂_nc ⟨idx a ha, idx b (Or.inr hb), idx c (Or.inr (by omega)),
              idx d (Or.inr (by omega)),
              hidx_lt ha hb hab,
              hidx_lt (Or.inr hb) (by omega) hbc,
              hidx_lt (Or.inr (by omega)) (by omega) hcd,
              hac', hbd'⟩
          by_cases hi0 : i.val = 0
          · by_cases hj1 : j.val < n₁
            · by_cases hl1 : l.val < n₁
              · exact case_s1 hij hjk hkl hl1 hik hjl
              · exact hno_cross _ (hf_s1_diff j (by omega) hj1) _
                  (hf_s2_diff l (by omega)) hjl
            · exact case_s2 (Or.inl hi0) hij (by omega) hjk hkl hik hjl
          · by_cases hi1 : i.val < n₁
            · by_cases hk1 : k.val < n₁
              · by_cases hl1 : l.val < n₁
                · exact case_s1 hij hjk hkl hl1 hik hjl
                · exact hno_cross _ (hf_s1_diff j (by omega) (by omega)) _
                    (hf_s2_diff l (by omega)) hjl
              · exact hno_cross _ (hf_s1_diff i (by omega) hi1) _
                  (hf_s2_diff k (by omega)) hik
            · exact case_s2 (Or.inr (by omega)) hij (by omega) hjk hkl hik hjl
        · push Not at hcut
          obtain ⟨v₀⟩ := hneW
          obtain ⟨e, -, hNI, -⟩ :=
            hG.exists_noncrossingInterval_equiv_of_not_isCutVertex hconn hcut (by omega) v₀
          exact ⟨e, hNI.hasNoncrossingEdges⟩
      · have hnot_pre : ¬ G.Preconnected := fun hpre ↦ hconn ⟨hpre⟩
        obtain ⟨U₁, U₂, hcov, hdisj, hno_adj, hlt₁, hlt₂⟩ :=
          exists_disjoint_separation_of_not_preconnected hnot_pre
        have hk_sum : Nat.card U₁ + Nat.card U₂ = Nat.card W := by
          have huc := Set.ncard_union_add_ncard_inter U₁ U₂
            (Set.toFinite U₁) (Set.toFinite U₂)
          rw [hcov, hdisj.inter_eq, Set.ncard_empty, Set.ncard_univ,
            ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at huc
          omega
        obtain ⟨e₁, he₁⟩ := ih (Nat.card U₁) (hcard ▸ hlt₁) rfl (hG.induce U₁)
        obtain ⟨e₂, he₂⟩ := ih (Nat.card U₂) (hcard ▸ hlt₂) rfl (hG.induce U₂)
        let k₁ := Nat.card U₁
        let f : Fin (Nat.card W) → W := fun t ↦
          if ht : t.val < k₁ then (e₁ ⟨t.val, ht⟩).1
          else (e₂ ⟨t.val - k₁, by omega⟩).1
        have hf_inj : Function.Injective f := by
          intro t₁ t₂ heq
          by_cases h1 : t₁.val < k₁ <;> by_cases h2 : t₂.val < k₁
          · simp only [f, h1, h2, ↓reduceDIte] at heq
            have hinj := congrArg Fin.val (e₁.injective (Subtype.ext heq))
            exact Fin.ext (by simpa using hinj)
          · simp only [f, h1, h2, ↓reduceDIte] at heq
            exact False.elim (Set.disjoint_left.mp hdisj
              (e₁ ⟨t₁.val, h1⟩).2 (heq ▸ (e₂ ⟨t₂.val - k₁, by omega⟩).2))
          · simp only [f, h1, h2, ↓reduceDIte] at heq
            exact False.elim (Set.disjoint_left.mp hdisj
              (e₁ ⟨t₂.val, h2⟩).2 (heq.symm ▸ (e₂ ⟨t₁.val - k₁, by omega⟩).2))
          · simp only [f, h1, h2, ↓reduceDIte] at heq
            have hinj := congrArg Fin.val (e₂.injective (Subtype.ext heq))
            dsimp at hinj
            exact Fin.ext (by omega)
        let e : Fin (Nat.card W) ≃ W :=
          Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
            ⟨hf_inj, by simp [Nat.card_eq_fintype_card]⟩)
        refine ⟨e, ?_⟩
        rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
        change G.Adj (f i) (f k) at hik
        change G.Adj (f j) (f l) at hjl
        rw [Fin.lt_def] at hij hjk hkl
        by_cases hi1 : i.val < k₁
        · have hk1 : k.val < k₁ := by
            by_contra hnk
            simp only [f, hi1, hnk, ↓reduceDIte] at hik
            exact hno_adj _ (e₁ ⟨i.val, hi1⟩).2 _ (e₂ ⟨k.val - k₁, by omega⟩).2 hik
          have hj1 : j.val < k₁ := by omega
          have hl1 : l.val < k₁ := by
            by_contra hnl
            simp only [f, hj1, hnl, ↓reduceDIte] at hjl
            exact hno_adj _ (e₁ ⟨j.val, hj1⟩).2 _ (e₂ ⟨l.val - k₁, by omega⟩).2 hjl
          have hik' : ((G.induce U₁).comap e₁.toEmbedding).Adj
              ⟨i.val, hi1⟩ ⟨k.val, hk1⟩ := by
            change G.Adj (e₁ ⟨i.val, hi1⟩).1 (e₁ ⟨k.val, hk1⟩).1
            simpa [f, hi1, hk1] using hik
          have hjl' : ((G.induce U₁).comap e₁.toEmbedding).Adj
              ⟨j.val, hj1⟩ ⟨l.val, hl1⟩ := by
            change G.Adj (e₁ ⟨j.val, hj1⟩).1 (e₁ ⟨l.val, hl1⟩).1
            simpa [f, hj1, hl1] using hjl
          exact he₁ ⟨⟨i.val, hi1⟩, ⟨j.val, hj1⟩, ⟨k.val, hk1⟩, ⟨l.val, hl1⟩,
            Fin.lt_def.mpr hij, Fin.lt_def.mpr hjk, Fin.lt_def.mpr hkl, hik', hjl'⟩
        · have hj1 : ¬ j.val < k₁ := by omega
          have hk1 : ¬ k.val < k₁ := by omega
          have hl1 : ¬ l.val < k₁ := by omega
          have hik' : ((G.induce U₂).comap e₂.toEmbedding).Adj
              ⟨i.val - k₁, by omega⟩ ⟨k.val - k₁, by omega⟩ := by
            change G.Adj (e₂ ⟨i.val - k₁, by omega⟩).1 (e₂ ⟨k.val - k₁, by omega⟩).1
            simpa [f, hi1, hk1] using hik
          have hjl' : ((G.induce U₂).comap e₂.toEmbedding).Adj
              ⟨j.val - k₁, by omega⟩ ⟨l.val - k₁, by omega⟩ := by
            change G.Adj (e₂ ⟨j.val - k₁, by omega⟩).1 (e₂ ⟨l.val - k₁, by omega⟩).1
            simpa [f, hj1, hl1] using hjl
          exact he₂ ⟨⟨i.val - k₁, by omega⟩, ⟨j.val - k₁, by omega⟩,
            ⟨k.val - k₁, by omega⟩, ⟨l.val - k₁, by omega⟩,
            Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega),
            Fin.lt_def.mpr (by dsimp; omega), hik', hjl'⟩

/-- Every finite outerplanar simple graph admits a bijection `e : Fin (Nat.card V) ≃ V` such
that `G.comap e.toEmbedding` has non-crossing edges. -/
theorem IsOuterplanar.exists_noncrossingEdges_equiv {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) :
    ∃ e : Fin (Nat.card V) ≃ V, (G.comap e.toEmbedding).HasNoncrossingEdges :=
  isOuterplanar_exists_noncrossingEdges_equiv_aux (Nat.card V) rfl hG

private lemma mul_pow_lt_succ_mul_pow {a t m : ℕ} (ha : (a + 1) * 2 ^ t < 3 * 2 ^ m) :
    a * 2 ^ t < 3 * 2 ^ m := by
  have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  rw [Nat.add_mul, Nat.one_mul] at ha
  omega

private lemma outerplanarDualTriangulation_dyadic_adj :
    ∀ (m t a : ℕ), t ≤ m → ∀ (ha : (a + 1) * 2 ^ t < 3 * 2 ^ m),
      (outerplanarDualTriangulation m).Adj
        ⟨a * 2 ^ t, mul_pow_lt_succ_mul_pow ha⟩
        ⟨(a + 1) * 2 ^ t, ha⟩
  | m, 0, a, _, ha => by
    apply cycleGraph_le_outerplanarDualTriangulation m
    rw [cycleGraph_adj']
    right
    rw [fin_sub_val]
    simp only [pow_zero, mul_one] at ha ⊢
    split_ifs <;> omega
  | 0, t + 1, _, htm, _ => absurd htm (by omega)
  | m + 1, t + 1, a, htm, ha => by
    rw [outerplanarDualTriangulation_succ_adj]
    right
    have ha' : (a + 1) * 2 ^ t < 3 * 2 ^ m := by
      rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc] at ha
      omega
    have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨⟨a * 2 ^ t, mul_pow_lt_succ_mul_pow ha'⟩, ⟨(a + 1) * 2 ^ t, ha'⟩, ?_, ?_,
      outerplanarDualTriangulation_dyadic_adj m t a (by omega) ha'⟩
    · dsimp; rw [hpow, Nat.mul_left_comm]
    · dsimp; rw [hpow, Nat.mul_left_comm]

private lemma exists_maximal_noncrossing_supergraph {n : ℕ} (H : SimpleGraph (Fin n))
    (hH : H.HasNoncrossingEdges) :
    ∃ H' : SimpleGraph (Fin n), H ≤ H' ∧ H'.HasNoncrossingEdges ∧
      ∀ K : SimpleGraph (Fin n), H' ≤ K → K.HasNoncrossingEdges → K = H' := by
  classical
  let M : ℕ := (Set.univ : Set (Sym2 (Fin n))).ncard
  let P : ℕ → Prop := fun d ↦
    ∃ K : SimpleGraph (Fin n), H ≤ K ∧ K.HasNoncrossingEdges ∧ K.edgeSet.ncard = M - d
  have hle_M : ∀ K : SimpleGraph (Fin n), K.edgeSet.ncard ≤ M := fun K ↦
    Set.ncard_le_ncard (Set.subset_univ K.edgeSet) (Set.finite_univ)
  have hex : ∃ d, P d := ⟨M - H.edgeSet.ncard, H, le_rfl, hH, by have := hle_M H; omega⟩
  let d₀ := Nat.find hex
  obtain ⟨H', hHH', hH'_nc, hH'_card⟩ := Nat.find_spec hex
  refine ⟨H', hHH', hH'_nc, fun K hH'K hK_nc ↦ ?_⟩
  have hsub : H'.edgeSet ⊆ K.edgeSet := fun e he ↦ by
    induction e with | h u v => exact K.mem_edgeSet.mpr (hH'K (H'.mem_edgeSet.mp he))
  have hlt_or_eq : H'.edgeSet.ncard = K.edgeSet.ncard := by
    by_contra hne
    have hss : H'.edgeSet ⊂ K.edgeSet :=
      ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hne (congrArg Set.ncard h)⟩
    have hlt : H'.edgeSet.ncard < K.edgeSet.ncard := Set.ncard_lt_ncard hss (Set.toFinite _)
    have hKM := hle_M K
    exact Nat.find_min hex (by omega : M - K.edgeSet.ncard < d₀)
      ⟨K, hHH'.trans hH'K, hK_nc, by omega⟩
  have heq_set : H'.edgeSet = K.edgeSet :=
    Set.eq_of_subset_of_ncard_le hsub hlt_or_eq.ge (Set.toFinite _)
  ext u v
  exact ⟨fun h ↦ H'.mem_edgeSet.mp (heq_set ▸ K.mem_edgeSet.mpr h), fun h ↦ hH'K h⟩

private lemma exists_crossing_edge_of_maximal_noncrossing {n : ℕ} {H' : SimpleGraph (Fin n)}
    (hH' : H'.HasNoncrossingEdges)
    (hmax : ∀ K : SimpleGraph (Fin n), H' ≤ K → K.HasNoncrossingEdges → K = H')
    {u v : Fin n} (huv : u < v) (hnadj : ¬ H'.Adj u v) :
    ∃ x y : Fin n, H'.Adj x y ∧
      ((x < u ∧ u < y ∧ y < v) ∨ (u < x ∧ x < v ∧ v < y)) := by
  let K : SimpleGraph (Fin n) :=
    { Adj := fun a b ↦ H'.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      symm := ⟨fun a b h ↦ by
        rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun a h ↦ by
        rcases h with h | ⟨rfl, he⟩ | ⟨rfl, he⟩
        · exact H'.loopless.irrefl a h
        · exact huv.ne he
        · exact huv.ne he.symm⟩ }
  have hle : H' ≤ K := fun _ _ h ↦ Or.inl h
  have hne : K ≠ H' := fun h ↦ hnadj (h ▸ (Or.inr (Or.inl ⟨rfl, rfl⟩) : K.Adj u v))
  have hnot_nc : ¬ K.HasNoncrossingEdges := fun hK ↦ hne (hmax K hle hK)
  rw [hasNoncrossingEdges_iff] at hnot_nc
  push Not at hnot_nc
  obtain ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩ := hnot_nc
  rcases hik with hik | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hjl with hjl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hH' ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩)
    · exact ⟨i, k, hik, Or.inl ⟨hij, hjk, hkl⟩⟩
    · exact absurd huv (not_lt.mpr (hjk.trans hkl).le)
  · rcases hjl with hjl | ⟨hju, hlv⟩ | ⟨hjv, hlu⟩
    · exact ⟨j, l, hjl, Or.inr ⟨hij, hjk, hkl⟩⟩
    · exact absurd hju.symm hij.ne
    · exact absurd hlu.symm (hij.trans (hjk.trans hkl)).ne
  · exact absurd huv (not_lt.mpr (hij.trans hjk).le)

private lemma maximal_noncrossing_adj_endpoints {n : ℕ} (hn : 2 ≤ n)
    {H' : SimpleGraph (Fin n)} (hH' : H'.HasNoncrossingEdges)
    (hmax : ∀ K : SimpleGraph (Fin n), H' ≤ K → K.HasNoncrossingEdges → K = H') :
    H'.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  by_contra hnadj
  have hlt : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
  obtain ⟨x, y, -, ⟨hx0, _, _⟩ | ⟨_, _, hny⟩⟩ :=
    exists_crossing_edge_of_maximal_noncrossing hH' hmax hlt hnadj
  · rw [Fin.lt_def] at hx0; dsimp at hx0; omega
  · rw [Fin.lt_def] at hny; have hy := y.isLt; dsimp at hny; omega

private lemma maximal_noncrossing_adj_succ {n : ℕ} {H' : SimpleGraph (Fin n)}
    (hH' : H'.HasNoncrossingEdges)
    (hmax : ∀ K : SimpleGraph (Fin n), H' ≤ K → K.HasNoncrossingEdges → K = H')
    (i : Fin n) (hi : i.val + 1 < n) :
    H'.Adj i ⟨i.val + 1, hi⟩ := by
  by_contra hnadj
  have hlt : i < ⟨i.val + 1, hi⟩ := Fin.lt_def.mpr (by dsimp; omega)
  obtain ⟨x, y, -, ⟨_, hiy, hy1⟩ | ⟨hix, hx1, _⟩⟩ :=
    exists_crossing_edge_of_maximal_noncrossing hH' hmax hlt hnadj
  · rw [Fin.lt_def] at hiy hy1; dsimp at hy1; omega
  · rw [Fin.lt_def] at hix hx1; dsimp at hx1; omega

private lemma maximal_noncrossing_interval_embedding {n m : ℕ} {H' : SimpleGraph (Fin n)}
    (hH' : H'.HasNoncrossingEdges)
    (hmax : ∀ K : SimpleGraph (Fin n), H' ≤ K → K.HasNoncrossingEdges → K = H') :
    ∀ (d : ℕ) (l r : Fin n) (t a : ℕ),
      r.val - l.val = d → 1 ≤ d → d ≤ t + 1 → t ≤ m →
      (ha : (a + 1) * 2 ^ t < 3 * 2 ^ m) →
      H'.Adj l r →
      ∃ f : Fin n → Fin (3 * 2 ^ m),
        f l = ⟨a * 2 ^ t, mul_pow_lt_succ_mul_pow ha⟩ ∧
        f r = ⟨(a + 1) * 2 ^ t, ha⟩ ∧
        (∀ x y : Fin n, l ≤ x → x < y → y ≤ r → f x < f y) ∧
        (∀ x y : Fin n, l ≤ x → x ≤ r → l ≤ y → y ≤ r → H'.Adj x y →
          (outerplanarDualTriangulation m).Adj (f x) (f y)) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro l r t a hd hd1 hdt htm ha hadj
    by_cases hbase : d = 1
    · have hl_lt : a * 2 ^ t < 3 * 2 ^ m := mul_pow_lt_succ_mul_pow ha
      let f : Fin n → Fin (3 * 2 ^ m) := fun x ↦
        if x = l then ⟨a * 2 ^ t, hl_lt⟩ else ⟨(a + 1) * 2 ^ t, ha⟩
      have hlr : l ≠ r := Fin.ne_of_lt (Fin.lt_def.mpr (by omega))
      refine ⟨f, by simp [f], by simp [f, hlr.symm], fun x y hlx hxy hyr ↦ ?_,
        fun x y hlx hxr hly hyr hxy ↦ ?_⟩
      · have hxl : x = l := Fin.ext (by
          rw [Fin.le_def] at hlx hyr; rw [Fin.lt_def] at hxy; omega)
        have hyr' : y = r := Fin.ext (by
          rw [Fin.le_def] at hlx hyr; rw [Fin.lt_def] at hxy; omega)
        subst hxl; subst hyr'
        simp only [f, ↓reduceIte, hlr.symm, Fin.lt_def]
        have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · have hcase : (x = l ∧ y = r) ∨ (x = r ∧ y = l) := by
          have hne := hxy.ne
          rw [Fin.le_def] at hlx hxr hly hyr
          rcases (by omega : x.val = l.val ∨ x.val = r.val) with hx | hx <;>
            rcases (by omega : y.val = l.val ∨ y.val = r.val) with hy | hy
          · exact absurd (Fin.ext (hx.trans hy.symm)) hne
          · exact Or.inl ⟨Fin.ext hx, Fin.ext hy⟩
          · exact Or.inr ⟨Fin.ext hx, Fin.ext hy⟩
          · exact absurd (Fin.ext (hx.trans hy.symm)) hne
        have hdy := outerplanarDualTriangulation_dyadic_adj m t a htm ha
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [f, hlr.symm] using hdy
        · simpa [f, hlr.symm] using hdy.symm
    · have hd2 : 2 ≤ d := by omega
      have ht1 : 1 ≤ t := by omega
      let t' := t - 1
      have htt : t = t' + 1 := by omega
      have ht'm : t' ≤ m := by omega
      let k₁ : Fin n := ⟨l.val + 1, by have := r.isLt; omega⟩
      have hk₁_adj : H'.Adj l k₁ := maximal_noncrossing_adj_succ hH' hmax l (by
        have := r.isLt; omega)
      let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ l < k ∧ k < r ∧ H'.Adj l k
      have hk₁_mem : k₁ ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [k₁]; omega),
          Fin.lt_def.mpr (by dsimp [k₁]; omega), hk₁_adj⟩
      have hS : S.Nonempty := ⟨k₁, hk₁_mem⟩
      let k := S.max' hS
      obtain ⟨hlk, hkr, hadj_lk⟩ := (Finset.mem_filter.mp (S.max'_mem hS)).2
      have hadj_kr : H'.Adj k r := by
        by_contra hnadj
        obtain ⟨x, y, hxy, ⟨hxk, hky, hyr⟩ | ⟨hkx, hxr, hry⟩⟩ :=
          exists_crossing_edge_of_maximal_noncrossing hH' hmax hkr hnadj
        · rcases lt_trichotomy x l with hxl | rfl | hlx
          · exact hH'.not_adj_of_lt hxl (hlk.trans hky) hyr hxy hadj
          · have hyS : y ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hlk.trans hky, hyr, hxy⟩
            exact absurd (S.le_max' y hyS) (not_le.mpr hky)
          · exact hH'.not_adj_of_lt hlx hxk hky hadj_lk hxy
        · exact hH'.not_adj_of_lt (hlk.trans hkx) hxr hry hadj hxy
      have hpow : 2 ^ t = 2 * 2 ^ t' := by rw [htt, Nat.pow_succ, Nat.mul_comm]
      have ha_top : (2 * a + 2) * 2 ^ t' < 3 * 2 ^ m := by
        have heq : (2 * a + 2) * 2 ^ t' = (a + 1) * 2 ^ t := by
          rw [hpow, show 2 * a + 2 = (a + 1) * 2 by omega, Nat.mul_assoc]
        rwa [heq]
      have ha_mid : (2 * a + 1) * 2 ^ t' < 3 * 2 ^ m := by
        have hpos : 1 ≤ 2 ^ t' := Nat.one_le_two_pow
        have hlt : (2 * a + 1) * 2 ^ t' < (2 * a + 2) * 2 ^ t' := by
          calc (2 * a + 1) * 2 ^ t' < (2 * a + 1) * 2 ^ t' + 2 ^ t' := by omega
            _ = (2 * a + 2) * 2 ^ t' := by rw [← Nat.succ_mul]
        exact hlt.trans ha_top
      have hdk1 : k.val - l.val < d := by
        rw [Fin.lt_def] at hlk hkr; omega
      have hdk2 : r.val - k.val < d := by
        rw [Fin.lt_def] at hlk hkr; omega
      obtain ⟨fL, hfL_l, hfL_k, hfL_mono, hfL_adj⟩ :=
        ih (k.val - l.val) hdk1 l k t' (2 * a) rfl
          (by rw [Fin.lt_def] at hlk; omega) (by rw [Fin.lt_def] at hkr; omega)
          ht'm ha_mid hadj_lk
      obtain ⟨fR, hfR_k, hfR_r, hfR_mono, hfR_adj⟩ :=
        ih (r.val - k.val) hdk2 k r t' (2 * a + 1) rfl
          (by rw [Fin.lt_def] at hkr; omega) (by rw [Fin.lt_def] at hlk; omega)
          ht'm ha_top hadj_kr
      let f : Fin n → Fin (3 * 2 ^ m) := fun x ↦ if x ≤ k then fL x else fR x
      have hf_l : f l = ⟨a * 2 ^ t, mul_pow_lt_succ_mul_pow ha⟩ := by
        change (if l ≤ k then fL l else fR l) = _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlk.le h, hfL_l]
        apply Fin.ext
        dsimp
        rw [hpow, ← Nat.mul_assoc]
        exact congrArg (· * 2 ^ t') (by omega)
      have hf_r : f r = ⟨(a + 1) * 2 ^ t, ha⟩ := by
        change (if r ≤ k then fL r else fR r) = _
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hkr), hfR_r]
        apply Fin.ext
        dsimp
        rw [hpow, ← Nat.mul_assoc]
        exact congrArg (· * 2 ^ t') (by omega)
      have hf_k_eq : fL k = fR k := hfL_k.trans hfR_k.symm
      refine ⟨f, hf_l, hf_r, fun x y hlx hxy hyr ↦ ?_, fun x y hlx hxr hly hyr hxy ↦ ?_⟩
      · by_cases hyk : y ≤ k
        · have hxk : x ≤ k := hxy.le.trans hyk
          simp only [f, hxk, hyk, ↓reduceIte]
          exact hfL_mono x y hlx hxy hyk
        · have hky : k < y := lt_of_not_ge hyk
          by_cases hxk : x ≤ k
          · simp only [f, hxk, hyk, ↓reduceIte]
            rcases eq_or_lt_of_le hxk with rfl | hxk_lt
            · rw [hf_k_eq]
              exact hfR_mono k y le_rfl hky hyr
            · exact (hfL_mono x k hlx hxk_lt le_rfl).trans
                (hf_k_eq ▸ hfR_mono k y le_rfl hky hyr)
          · have hkx : k < x := lt_of_not_ge hxk
            simp only [f, hxk, hyk, ↓reduceIte]
            exact hfR_mono x y hkx.le hxy hyr
      · wlog hxy_lt : x < y generalizing x y
        · rcases lt_trichotomy x y with h | rfl | h
          · exact absurd h hxy_lt
          · exact absurd rfl hxy.ne
          · exact (this y x hly hyr hlx hxr hxy.symm h).symm
        by_cases hboth_L : y ≤ k
        · have hxk : x ≤ k := hxy_lt.le.trans hboth_L
          simp only [f, hxk, hboth_L, ↓reduceIte]
          exact hfL_adj x y hlx hxk hly hboth_L hxy
        · have hky : k < y := lt_of_not_ge hboth_L
          by_cases hboth_R : k ≤ x
          · by_cases hxk_eq : x = k
            · subst hxk_eq
              simp only [f, le_rfl, hboth_L, ↓reduceIte, hf_k_eq]
              exact hfR_adj k y le_rfl hkr.le hky.le hyr hxy
            · have hkx : k < x := lt_of_le_of_ne hboth_R (Ne.symm hxk_eq)
              have hnot_x : ¬ x ≤ k := not_le.mpr hkx
              simp only [f, hnot_x, hboth_L, ↓reduceIte]
              exact hfR_adj x y hkx.le hxr hky.le hyr hxy
          · have hxk : x < k := lt_of_not_ge hboth_R
            rcases eq_or_lt_of_le hlx with rfl | hlx_lt
            · rcases eq_or_lt_of_le hyr with rfl | hyr_lt
              · rw [hf_l, hf_r]
                exact outerplanarDualTriangulation_dyadic_adj m t a htm ha
              · have hyS : y ∈ S := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hlk.trans hky, hyr_lt, hxy⟩
                exact absurd (S.le_max' y hyS) (not_le.mpr hky)
            · exact absurd hxy (hH'.not_adj_of_lt hlx_lt hxk hky hadj_lk)

/-- Every non-crossing simple graph on `Fin n` embeds as a subgraph copy into
`outerplanarDualTriangulation n`. -/
theorem HasNoncrossingEdges.exists_copy_outerplanarDualTriangulation {n : ℕ}
    {H : SimpleGraph (Fin n)} (hH : H.HasNoncrossingEdges) :
    Nonempty (Copy H (outerplanarDualTriangulation n)) := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact ⟨⟨⟨fun _ ↦ 0, fun {a b} hab ↦ absurd (Subsingleton.elim a b) hab.ne⟩,
      fun a b _ ↦ Subsingleton.elim a b⟩⟩
  · obtain ⟨H', hHH', hH'_nc, hmax⟩ := exists_maximal_noncrossing_supergraph H hH
    let l : Fin n := ⟨0, by omega⟩
    let r : Fin n := ⟨n - 1, by omega⟩
    have hadj_lr : H'.Adj l r := maximal_noncrossing_adj_endpoints hn2 hH'_nc hmax
    have hpow_lt : (0 + 1) * 2 ^ n < 3 * 2 ^ n := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    obtain ⟨f, -, -, hf_mono, hf_adj⟩ :=
      maximal_noncrossing_interval_embedding (m := n) hH'_nc hmax
        (n - 1) l r n 0 (by dsimp [l, r]) (by omega) (by omega) le_rfl hpow_lt hadj_lr
    have hlz : ∀ z : Fin n, l ≤ z := fun z ↦ Fin.le_def.mpr (by dsimp [l]; omega)
    have hzr : ∀ z : Fin n, z ≤ r := fun z ↦ Fin.le_def.mpr (by dsimp [r]; have := z.isLt; omega)
    have hf_inj : Function.Injective f := fun x y hxy ↦ by
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact absurd hxy (hf_mono x y (hlz x) hlt (hzr y)).ne
      · rfl
      · exact absurd hxy.symm (hf_mono y x (hlz y) hgt (hzr x)).ne
    have cpy : Copy H' (outerplanarDualTriangulation n) :=
      ⟨⟨f, fun {x y} hadj ↦ hf_adj x y (hlz x) (hzr x) (hlz y) (hzr y) hadj⟩, hf_inj⟩
    exact ⟨cpy.comp (Copy.ofLE H H' hHH')⟩

end NoncrossingOrdering

/-! ### 3. Universal Minor Omnivore and Unbounded Pathwidth -/

section OmnivoreAndPathwidth

/-- **Universal minor omnivore for finite outerplanar graphs**: every finite outerplanar simple
graph is a minor of `outerplanarDualTriangulation m` for some `m : ℕ` (namely `m = Nat.card V`).
-/
theorem IsOuterplanar.exists_isMinor_outerplanarDualTriangulation {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsOuterplanar) :
    ∃ m : ℕ, IsMinor G (outerplanarDualTriangulation m) := by
  obtain ⟨e, hNC⟩ := hG.exists_noncrossingEdges_equiv
  obtain ⟨cpy⟩ := hNC.exists_copy_outerplanarDualTriangulation
  let iso : G ≃g G.comap e.toEmbedding := { toEquiv := e.symm, map_rel_iff' := by simp }
  exact ⟨Nat.card V, (cpy.comp iso.toCopy).isMinor⟩

/-- **Minor-omnivore characterization of finite outerplanarity**: a finite simple graph `G` is
outerplanar if and only if `G` is a minor of `outerplanarDualTriangulation m` for some `m : ℕ`. -/
theorem isOuterplanar_iff_exists_isMinor_outerplanarDualTriangulation {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsOuterplanar ↔ ∃ m : ℕ, IsMinor G (outerplanarDualTriangulation m) :=
  ⟨IsOuterplanar.exists_isMinor_outerplanarDualTriangulation,
    fun ⟨m, hmin⟩ ↦ (isOuterplanar_outerplanarDualTriangulation m).of_isMinor hmin⟩

/-- The triangulations `outerplanarDualTriangulation m` achieve arbitrarily large pathwidth. -/
theorem exists_le_pathwidth_outerplanarDualTriangulation (B : ℕ) :
    ∃ m : ℕ, B ≤ (outerplanarDualTriangulation m).pathwidth := by
  obtain ⟨k, hk⟩ := exists_le_pathwidth_completeTernaryTree B
  obtain ⟨m, hmin⟩ :=
    (isAcyclic_completeTernaryTree k).isOuterplanar.exists_isMinor_outerplanarDualTriangulation
  exact ⟨m, hk.trans hmin.pathwidth_le⟩

end OmnivoreAndPathwidth

end SimpleGraph
