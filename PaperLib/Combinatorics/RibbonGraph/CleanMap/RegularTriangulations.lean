module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.CyclicCover
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.PlatonicMaps
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.TubeSurgeryDegree

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence and Classification of Closed Orientable Regular Triangulations

Constructs connected `k`-regular ribbon-graph triangulations (`PaperLib.RibbonGraph`) and closed
orientable `k`-regular polygonal triangulations (`TauCeti.SurfaceModel`) for every admissible
degree–genus pair `(k, g)`, completing the full existence and classification theorem for closed
orientable regular triangulations.

## Main declarations

* `PaperLib.RibbonGraph.exists_regular_ribbonGraph_of_genus`: constructs a connected `k`-regular
  ribbon-graph triangulation of genus `g` whenever `2 ≤ k` and either `k = 6, g = 1` or
  `k ≠ 6`, `(k - 6) ∣ 12 * (g - 1)`, and `0 < 12 * (1 - g) / (6 - k)`.
* `PaperLib.RibbonGraph.exists_regular_surfaceModel_of_genus`: transports the construction to closed
  orientable `k`-regular polygonal surface triangulations via `PaperLib.RibbonGraph.toSurfaceModel`.
* `TauCeti.SurfaceModel.exists_regular_surfaceModel_iff`: full necessity-and-sufficiency
  classification of admissible `(k, g)` pairs for closed orientable regular triangulations.
-/

public section

namespace PaperLib.RibbonGraph
open TauCeti

open RibbonGraphTriangulation

/-! ### Toroidal cyclic-cover bases and Families 1–6 -/

section Families

private theorem sameCycle_iff_exists_nat_pow {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (x y : α) : σ.SameCycle x y ↔ ∃ k : ℕ, (σ ^ k) x = y := by
  have _ := Fintype.ofFinite α
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k, hk⟩⟩
  have hpos : 0 < orderOf σ := orderOf_pos σ
  refine ⟨(n % (orderOf σ : ℤ)).toNat, ?_⟩
  rw [← hn, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by positivity))]
  conv_rhs => rw [← Int.emod_add_mul_ediv n (orderOf σ : ℤ), zpow_add, zpow_mul,
    zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]

private theorem card_filter_fin3 {p : Fin 3 → Prop} [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_three]

private abbrev tD (i : Fin 6) : torusTriangulation1.D := i

private theorem torusCover_vertexOf_iff (m : ℕ) (hm : 0 < m)
    (c : torusTriangulation1.D → ZMod m) (hc : torusTriangulation1.IsClosedCocycle c)
    (d₁ d₂ : Fin 6) (r₁ r₂ : ZMod m) :
    (torusTriangulation1.cyclicCover m hm c hc).vertexOf (tD d₁, r₁) =
      (torusTriangulation1.cyclicCover m hm c hc).vertexOf (tD d₂, r₂) ↔ r₁ = r₂ := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let N := torusTriangulation1.cyclicCover m hm c hc
  have hpow (k : ℕ) (d : torusTriangulation1.D) (r : ZMod m) :
      (N.rot ^ k) (d, r) = ((torusTriangulation1.rot ^ k) d, r) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change N.rot ((N.rot ^ k) (d, r)) = _
      rw [ih, torusTriangulation1.rot_cyclicCover, pow_succ']; rfl
  refine ⟨fun h ↦ ?_, fun hr ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow N.rot (tD d₁, r₁) (tD d₂, r₂)).mp
      (N.vertexOf_eq_vertexOf_iff.mp h)
    rw [hpow] at hk
    exact congrArg Prod.snd hk
  · subst hr
    have hex (x y : Fin 6) : ∃ k : Fin 6, (torusTriangulation1.rot ^ k.1) (tD x) = tD y := by
      fin_cases x <;> fin_cases y <;> first
        | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
        | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
    obtain ⟨k, hk⟩ := hex d₁ d₂
    exact N.vertexOf_eq_vertexOf_iff.mpr ⟨k.1, by rw [zpow_natCast, hpow, hk]⟩

private theorem torus_facePerm_apply (d : Fin 6) :
    torusTriangulation1.facePerm (tD d) = tD (d + 2) := by
  fin_cases d <;> decide

private def torusC2 : torusTriangulation1.D → ℤ :=
  fun d : Fin 6 ↦ (![1, 0, -1, -1, 0, 1] : Fin 6 → ℤ) d

private def torusC3 : torusTriangulation1.D → ℤ :=
  fun d : Fin 6 ↦ (![1, 2, 1, -1, -2, -1] : Fin 6 → ℤ) d

private theorem isClosedCocycle_torusC2 : torusTriangulation1.IsClosedCocycle torusC2 := by
  rw [torusTriangulation1.isClosedCocycle_iff_of_isTriangulation
    isTriangulation_torusTriangulation1]
  decide

private theorem isClosedCocycle_torusC3 : torusTriangulation1.IsClosedCocycle torusC3 := by
  rw [torusTriangulation1.isClosedCocycle_iff_of_isTriangulation
    isTriangulation_torusTriangulation1]
  decide

private theorem torusC2_unit_loop :
    torusTriangulation1.applyCocycleMoves torusC2 [false, true, true, true] (tD 0, 0) =
      (tD 0, 1) := by
  rw [torusTriangulation1.applyCocycleMoves_cons_false,
    torusTriangulation1.applyCocycleMoves_cons_true,
    torusTriangulation1.applyCocycleMoves_cons_true,
    torusTriangulation1.applyCocycleMoves_cons_true,
    torusTriangulation1.applyCocycleMoves_nil]
  decide

private theorem torusC3_unit_loop :
    torusTriangulation1.applyCocycleMoves torusC3 [false, true, true, true] (tD 0, 0) =
      (tD 0, 1) := by
  rw [torusTriangulation1.applyCocycleMoves_cons_false,
    torusTriangulation1.applyCocycleMoves_cons_true,
    torusTriangulation1.applyCocycleMoves_cons_true,
    torusTriangulation1.applyCocycleMoves_cons_true,
    torusTriangulation1.applyCocycleMoves_nil]
  decide

private theorem torusCover_base (m : ℕ) (hm : 0 < m) (c : torusTriangulation1.D → ℤ)
    (hc : torusTriangulation1.IsClosedCocycle c)
    (hloop : torusTriangulation1.applyCocycleMoves c [false, true, true, true] (tD 0, 0) =
      (tD 0, 1)) :
    let hc' := torusTriangulation1.isClosedCocycle_intCast m hc
    let M := torusTriangulation1.cyclicCover m hm _ hc'
    M.IsConnected ∧ M.IsTriangulation ∧ M.vertexCount = m ∧
      (∀ v : M.Vertex, M.vertexDegree v = 6) ∧
      (∀ (d : Fin 6) (r : ZMod m),
        M.facePerm (tD d, r) = (tD (d + 2), r + (c (tD d) : ZMod m))) ∧
      (∀ (d₁ d₂ : Fin 6) (r₁ r₂ : ZMod m),
        M.vertexOf (tD d₁, r₁) = M.vertexOf (tD d₂, r₂) ↔ r₁ = r₂) := by
  dsimp only
  let hc' := torusTriangulation1.isClosedCocycle_intCast m hc
  let M := torusTriangulation1.cyclicCover m hm _ hc'
  refine ⟨torusTriangulation1.isConnected_cyclicCover_intCast m hm c hc
      isConnected_torusTriangulation1 (tD 0) [false, true, true, true] hloop,
    torusTriangulation1.isTriangulation_cyclicCover m hm _ hc' isTriangulation_torusTriangulation1,
    by rw [torusTriangulation1.vertexCount_cyclicCover, vertexCount_torusTriangulation1, mul_one],
    fun v ↦ by
      obtain ⟨⟨d, r⟩, rfl⟩ := M.vertexOf_surjective v
      rw [torusTriangulation1.vertexDegree_cyclicCover, vertexDegree_torusTriangulation1],
    fun d r ↦ by rw [torusTriangulation1.facePerm_cyclicCover, torus_facePerm_apply],
    fun d₁ d₂ r₁ r₂ ↦ torusCover_vertexOf_iff m hm _ hc' d₁ d₂ r₁ r₂⟩

private theorem cyclicCover_of_tubeSurgery {M : RibbonGraph.{0}} {a₀ b₀ : M.D}
    (hne : M.faceOf a₀ ≠ M.faceOf b₀) (ha : M.faceDegree (M.faceOf a₀) = 3)
    (hb : M.faceDegree (M.faceOf b₀) = 3) (hc : M.IsConnected) (ht : M.IsTriangulation)
    {V₀ k : ℕ} (hV : M.vertexCount = V₀)
    (hdeg : ∀ v : (M.tubeSurgery a₀ b₀ hne ha hb).Vertex,
      (M.tubeSurgery a₀ b₀ hne ha hb).vertexDegree v = k)
    (q : ℕ) (hq : 0 < q) :
    ∃ C : RibbonGraph.{0}, C.IsConnected ∧ C.IsTriangulation ∧ C.vertexCount = q * V₀ ∧
      (∀ v : C.Vertex, C.vertexDegree v = k) := by
  let N := M.tubeSurgery a₀ b₀ hne ha hb
  obtain ⟨hcoc, _, hconn_cov⟩ := M.tubeSurgery_cocycle_connected hne ha hb hc
  let c : N.D → ZMod q := fun d ↦ (tubeSurgeryCocycle M d : ZMod q)
  have hcc : N.IsClosedCocycle c := N.isClosedCocycle_intCast q hcoc
  let C := N.cyclicCover q hq c hcc
  refine ⟨C, hconn_cov q hq, N.isTriangulation_cyclicCover q hq c hcc
    (M.isTriangulation_tubeSurgery hne ha hb ht), ?_, fun v ↦ ?_⟩
  · rw [N.vertexCount_cyclicCover q hq c hcc, (tubeSurgery_degree_formula hne ha hb).1, hV]
  · obtain ⟨⟨d, r⟩, rfl⟩ := C.vertexOf_surjective v
    rw [N.vertexDegree_cyclicCover q hq c hcc d r, hdeg (N.vertexOf d)]

/-! #### Family 1 (`V₀ = 1, k = 12 * m + 6, m ≥ 1`) -/

private def Fam1Inv (M : RibbonGraph.{0}) (k : ℕ) : Prop :=
  ∃ a₀ b₀ : M.D, M.IsConnected ∧ M.IsTriangulation ∧ M.vertexCount = 1 ∧
    (∀ v : M.Vertex, M.vertexDegree v = k) ∧ M.faceOf a₀ ≠ M.faceOf b₀ ∧
    M.faceDegree (M.faceOf a₀) = 3 ∧ M.faceDegree (M.faceOf b₀) = 3

private theorem fam1_succ {M : RibbonGraph.{0}} {k : ℕ} (hM : Fam1Inv M k) :
    ∃ (a₀ b₀ : M.D) (hne : M.faceOf a₀ ≠ M.faceOf b₀)
      (ha : M.faceDegree (M.faceOf a₀) = 3) (hb : M.faceDegree (M.faceOf b₀) = 3),
      Fam1Inv (M.tubeSurgery a₀ b₀ hne ha hb) (k + 12) := by
  obtain ⟨a₀, b₀, hc, ht, hV, hdeg, hneF, ha3, hb3⟩ := hM
  let N := M.tubeSurgery a₀ b₀ hneF ha3 hb3
  obtain ⟨hVN, hsurj, _, hdegF⟩ := tubeSurgery_degree_formula hneF ha3 hb3
  obtain ⟨hne', ha', hb', _, _⟩ := tubeSurgery_wall hneF ha3 hb3 0
  have hSub : Subsingleton M.Vertex :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [← M.vertexCount_def, hV])
  have hdeg' (v : N.Vertex) : N.vertexDegree v = k + 12 := by
    obtain ⟨d, rfl⟩ := hsurj v
    rw [hdegF d, hdeg (M.vertexOf d),
      show (Finset.univ.filter fun i : Fin 3 ↦
        M.vertexOf ((M.facePerm ^ i.1) a₀) = M.vertexOf d) = Finset.univ from by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Subsingleton.elim _ _,
      show (Finset.univ.filter fun j : Fin 3 ↦
        M.vertexOf ((M.facePerm ^ j.1) b₀) = M.vertexOf d) = Finset.univ from by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Subsingleton.elim _ _,
      Finset.card_univ, Fintype.card_fin]
  exact ⟨a₀, b₀, hneF, ha3, hb3, Sum.inl a₀, Sum.inl b₀,
    M.isConnected_tubeSurgery hneF ha3 hb3 hc,
    M.isTriangulation_tubeSurgery hneF ha3 hb3 ht, hVN.trans hV, hdeg', hne', ha', hb'⟩

private theorem fam1_step (n : ℕ) : ∃ M : RibbonGraph.{0}, Fam1Inv M (6 + 12 * n) := by
  induction n with
  | zero =>
    have ha3 : torusTriangulation1.faceDegree (torusTriangulation1.faceOf (tD 0)) = 3 :=
      (torusTriangulation1.isTriangulation_iff.mp isTriangulation_torusTriangulation1) _
    have hb3 : torusTriangulation1.faceDegree (torusTriangulation1.faceOf (tD 1)) = 3 :=
      (torusTriangulation1.isTriangulation_iff.mp isTriangulation_torusTriangulation1) _
    have hne : torusTriangulation1.faceOf (tD 0) ≠
        torusTriangulation1.faceOf (tD 1) := fun h ↦ by
      obtain ⟨i, hi⟩ := (mem_faceTri_iff_exists ha3 (tD 1)).mp h.symm
      fin_cases i <;> simp only [pow_zero, pow_one, pow_two, Equiv.Perm.one_apply,
        Equiv.Perm.mul_apply, torus_facePerm_apply] at hi <;> revert hi <;> decide
    exact ⟨torusTriangulation1, tD 0, tD 1, isConnected_torusTriangulation1,
      isTriangulation_torusTriangulation1, vertexCount_torusTriangulation1,
      fun v ↦ vertexDegree_torusTriangulation1 v, hne, ha3, hb3⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨_, _, _, _, _, hN⟩ := fam1_succ hM
    exact ⟨_, by simpa only [Nat.mul_succ, ← add_assoc] using hN⟩

private theorem family1_exists (m q : ℕ) (hm : 1 ≤ m) (hq : 0 < q) :
    ∃ C : RibbonGraph.{0}, C.IsConnected ∧ C.IsTriangulation ∧ C.vertexCount = q * 1 ∧
      (∀ v : C.Vertex, C.vertexDegree v = 12 * m + 6) := by
  obtain ⟨M, hM⟩ := fam1_step (m - 1)
  have hMc := hM
  obtain ⟨_, _, hc, htM, hV, _, _, _, _⟩ := hMc
  obtain ⟨a₀, b₀, hneF, ha3, hb3, _, _, _, _, _, hdeg', _, _, _⟩ := fam1_succ hM
  exact cyclicCover_of_tubeSurgery hneF ha3 hb3 hc htM hV
    (fun v ↦ (hdeg' v).trans (by omega)) q hq

/-! #### Family 2 (`V₀ = 2, k = 12 * t, t ≥ 1`) -/

private def Fam2Inv (M : RibbonGraph.{0}) (k : ℕ) : Prop :=
  ∃ (v₀ v₁ : M.Vertex) (a₀ b₀ : M.D),
    v₀ ≠ v₁ ∧ (∀ v : M.Vertex, v = v₀ ∨ v = v₁) ∧
    M.IsConnected ∧ M.IsTriangulation ∧ M.vertexCount = 2 ∧
    (∀ v : M.Vertex, M.vertexDegree v = k) ∧
    M.faceOf a₀ ≠ M.faceOf b₀ ∧ M.faceDegree (M.faceOf a₀) = 3 ∧
    M.faceDegree (M.faceOf b₀) = 3 ∧
    (M.vertexOf ((M.facePerm ^ 0) a₀) = v₀ ∧ M.vertexOf ((M.facePerm ^ 1) a₀) = v₀ ∧
      M.vertexOf ((M.facePerm ^ 2) a₀) = v₁) ∧
    (M.vertexOf ((M.facePerm ^ 0) b₀) = v₁ ∧ M.vertexOf ((M.facePerm ^ 1) b₀) = v₁ ∧
      M.vertexOf ((M.facePerm ^ 2) b₀) = v₀)

private theorem fam2_succ {M : RibbonGraph.{0}} {k : ℕ} (hM : Fam2Inv M k) :
    ∃ (a₀ b₀ : M.D) (hne : M.faceOf a₀ ≠ M.faceOf b₀)
      (ha : M.faceDegree (M.faceOf a₀) = 3) (hb : M.faceDegree (M.faceOf b₀) = 3),
      Fam2Inv (M.tubeSurgery a₀ b₀ hne ha hb) (k + 6) := by
  obtain ⟨v₀, v₁, a₀, b₀, hneV, hcov, hc, ht, hV, hdeg, hneF, ha3, hb3, haV, hbV⟩ := hM
  let N := M.tubeSurgery a₀ b₀ hneF ha3 hb3
  obtain ⟨hVN, hsurj, hinj, hdegF⟩ := tubeSurgery_degree_formula hneF ha3 hb3
  obtain ⟨hne', ha', hb', haV', hbV'⟩ := tubeSurgery_wall hneF ha3 hb3 0
  simp only [Fin.val_zero, Fin.val_one, zero_add, neg_zero, pow_zero, Equiv.Perm.one_apply,
    pow_one] at haV' hbV'
  simp only [pow_zero, Equiv.Perm.one_apply, pow_one] at haV hbV
  let v₀' := N.vertexOf (Sum.inl a₀); let v₁' := N.vertexOf (Sum.inl b₀)
  have hneV' : v₀' ≠ v₁' := fun h ↦ hneV (haV.1 ▸ hbV.1 ▸ (hinj a₀ b₀).mp h)
  have hcov' (v : N.Vertex) : v = v₀' ∨ v = v₁' := by
    obtain ⟨d, rfl⟩ := hsurj v
    rcases hcov (M.vertexOf d) with h | h
    · left; exact (hinj d a₀).mpr (h.trans haV.1.symm)
    · right; exact (hinj d b₀).mpr (h.trans hbV.1.symm)
  have hdeg' (v : N.Vertex) : N.vertexDegree v = k + 6 := by
    obtain ⟨d, rfl⟩ := hsurj v
    rw [hdegF d, hdeg (M.vertexOf d), card_filter_fin3, card_filter_fin3]
    rcases hcov (M.vertexOf d) with h | h <;>
      simp [h, haV.1, haV.2.1, haV.2.2, hbV.1, hbV.2.1, hbV.2.2, hneV, hneV.symm]
  refine ⟨a₀, b₀, hneF, ha3, hb3, v₀', v₁', Sum.inl a₀, Sum.inl b₀, hneV', hcov',
    M.isConnected_tubeSurgery hneF ha3 hb3 hc, M.isTriangulation_tubeSurgery hneF ha3 hb3 ht,
    hVN.trans hV, hdeg', hne', ha', hb', ?_, ?_⟩
  · simp only [pow_zero, pow_one]
    refine ⟨haV'.1, ?_, haV'.2.2⟩
    rw [haV'.2.1, hinj]; exact haV.2.1.trans haV.1.symm
  · simp only [pow_zero, pow_one]
    refine ⟨hbV'.1, ?_, hbV'.2.2⟩
    rw [hbV'.2.1, hinj]; exact hbV.2.1.trans hbV.1.symm

private theorem fam2_step (n : ℕ) : ∃ M : RibbonGraph.{0}, Fam2Inv M (6 + 6 * n) := by
  induction n with
  | zero =>
    obtain ⟨hconn, htri, hV, hdeg, hfp, hviff⟩ :=
      torusCover_base 2 (by decide) torusC2 isClosedCocycle_torusC2 torusC2_unit_loop
    let hc := torusTriangulation1.isClosedCocycle_intCast 2 isClosedCocycle_torusC2
    let M := torusTriangulation1.cyclicCover 2 (by decide) _ hc
    let v₀ : M.Vertex := M.vertexOf (tD 0, (0 : ZMod 2))
    let v₁ : M.Vertex := M.vertexOf (tD 0, (1 : ZMod 2))
    let a₀ : M.D := (tD 1, (0 : ZMod 2)); let b₀ : M.D := (tD 1, (1 : ZMod 2))
    have hneV : v₀ ≠ v₁ := fun h ↦ by have := (hviff 0 0 0 1).mp h; revert this; decide
    have hcov (v : M.Vertex) : v = v₀ ∨ v = v₁ := by
      obtain ⟨⟨d, r⟩, rfl⟩ := M.vertexOf_surjective v
      fin_cases r
      · left; exact (hviff d 0 0 0).mpr rfl
      · right; exact (hviff d 0 1 1).mpr rfl
    have hfa1 : M.facePerm a₀ = (tD 3, 0) := by
      change M.facePerm (tD 1, (0 : ZMod 2)) = _; rw [hfp]; exact Prod.ext (by decide) (by decide)
    have hfa2 : M.facePerm (M.facePerm a₀) = (tD 5, 1) := by
      rw [hfa1, hfp]; exact Prod.ext (by decide) (by decide)
    have hfb1 : M.facePerm b₀ = (tD 3, 1) := by
      change M.facePerm (tD 1, (1 : ZMod 2)) = _; rw [hfp]; exact Prod.ext (by decide) (by decide)
    have hfb2 : M.facePerm (M.facePerm b₀) = (tD 5, 0) := by
      rw [hfb1, hfp]; exact Prod.ext (by decide) (by decide)
    have ha3 : M.faceDegree (M.faceOf a₀) = 3 := (M.isTriangulation_iff.mp htri) _
    have hb3 : M.faceDegree (M.faceOf b₀) = 3 := (M.isTriangulation_iff.mp htri) _
    have hneF : M.faceOf a₀ ≠ M.faceOf b₀ := fun h ↦ by
      obtain ⟨i, hi⟩ := (mem_faceTri_iff_exists ha3 b₀).mp h.symm
      fin_cases i
      · exact absurd (congrArg Prod.snd hi) (by decide)
      · rw [pow_one, hfa1] at hi; exact absurd (congrArg Prod.fst hi) (by decide)
      · rw [pow_two, Equiv.Perm.mul_apply, hfa2] at hi
        exact absurd (congrArg Prod.fst hi) (by decide)
    refine ⟨M, v₀, v₁, a₀, b₀, hneV, hcov, hconn, htri, hV,
      fun v ↦ (hdeg v).trans (by omega), hneF, ha3, hb3, ?_, ?_⟩
    · refine ⟨(hviff 1 0 0 0).mpr rfl, ?_, ?_⟩
      · rw [pow_one, hfa1]; exact (hviff 3 0 0 0).mpr rfl
      · rw [pow_two, Equiv.Perm.mul_apply, hfa2]; exact (hviff 5 0 1 1).mpr rfl
    · refine ⟨(hviff 1 0 1 1).mpr rfl, ?_, ?_⟩
      · rw [pow_one, hfb1]; exact (hviff 3 0 1 1).mpr rfl
      · rw [pow_two, Equiv.Perm.mul_apply, hfb2]; exact (hviff 5 0 0 0).mpr rfl
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨_, _, _, _, _, hN⟩ := fam2_succ hM
    exact ⟨_, by simpa only [Nat.mul_succ, ← add_assoc] using hN⟩

private theorem family2_exists (t q : ℕ) (ht : 1 ≤ t) (hq : 0 < q) :
    ∃ C : RibbonGraph.{0}, C.IsConnected ∧ C.IsTriangulation ∧ C.vertexCount = q * 2 ∧
      (∀ v : C.Vertex, C.vertexDegree v = 12 * t) := by
  obtain ⟨M, hM⟩ := fam2_step (2 * t - 2)
  have hMc := hM
  obtain ⟨_, _, _, _, _, _, hc, htM, hV, _, _, _, _, _, _⟩ := hMc
  obtain ⟨a₀, b₀, hneF, ha3, hb3, _, _, _, _, _, _, _, _, _, hdeg', _, _, _, _, _⟩ :=
    fam2_succ hM
  exact cyclicCover_of_tubeSurgery hneF ha3 hb3 hc htM hV
    (fun v ↦ (hdeg' v).trans (by omega)) q hq

/-! #### Family 3 (`V₀ = 3, k = 4 * t + 6, t ≥ 1`) -/

private def Fam3Inv (M : RibbonGraph.{0}) (k : ℕ) : Prop :=
  ∃ (v₀ v₁ v₂ : M.Vertex) (a₀ b₀ : M.D),
    v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂ ∧ (∀ v : M.Vertex, v = v₀ ∨ v = v₁ ∨ v = v₂) ∧
    M.IsConnected ∧ M.IsTriangulation ∧ M.vertexCount = 3 ∧
    (∀ v : M.Vertex, M.vertexDegree v = k) ∧
    M.faceOf a₀ ≠ M.faceOf b₀ ∧ M.faceDegree (M.faceOf a₀) = 3 ∧
    M.faceDegree (M.faceOf b₀) = 3 ∧
    (M.vertexOf ((M.facePerm ^ 0) a₀) = v₀ ∧ M.vertexOf ((M.facePerm ^ 1) a₀) = v₁ ∧
      M.vertexOf ((M.facePerm ^ 2) a₀) = v₂) ∧
    (M.vertexOf ((M.facePerm ^ 0) b₀) = v₀ ∧ M.vertexOf ((M.facePerm ^ 1) b₀) = v₁ ∧
      M.vertexOf ((M.facePerm ^ 2) b₀) = v₂)

private theorem fam3_succ {M : RibbonGraph.{0}} {k : ℕ} (hM : Fam3Inv M k) :
    ∃ (a₀ b₀ : M.D) (hne : M.faceOf a₀ ≠ M.faceOf b₀)
      (ha : M.faceDegree (M.faceOf a₀) = 3) (hb : M.faceDegree (M.faceOf b₀) = 3),
      Fam3Inv (M.tubeSurgery a₀ b₀ hne ha hb) (k + 4) := by
  obtain ⟨v₀, v₁, v₂, a₀, b₀, h01, h02, h12, hcov, hc, ht, hV, hdeg, hneF, ha3, hb3,
    haV, hbV⟩ := hM
  let N := M.tubeSurgery a₀ b₀ hneF ha3 hb3
  obtain ⟨hVN, hsurj, hinj, hdegF⟩ := tubeSurgery_degree_formula hneF ha3 hb3
  obtain ⟨hne', ha', hb', haV', hbV'⟩ := tubeSurgery_wall hneF ha3 hb3 2
  simp only [Fin.val_two, show ((2 : Fin 3) + 1).1 = 0 from rfl,
    show (-(2 : Fin 3)).1 = 1 from rfl] at haV' hbV'
  simp only [pow_zero, Equiv.Perm.one_apply, pow_one] at haV hbV
  let a' : N.D := Sum.inl ((M.facePerm ^ 2) a₀); let b' : N.D := Sum.inl ((M.facePerm ^ 2) b₀)
  let v₀' := N.vertexOf a'; let v₁' := N.vertexOf (Sum.inl a₀)
  let v₂' := N.vertexOf (Sum.inl (M.facePerm b₀))
  have hne01' : v₀' ≠ v₁' := fun h ↦ h02 (haV.1 ▸ haV.2.2 ▸ ((hinj _ _).mp h).symm)
  have hne02' : v₀' ≠ v₂' := fun h ↦ h12 (hbV.2.1 ▸ haV.2.2 ▸ ((hinj _ _).mp h).symm)
  have hne12' : v₁' ≠ v₂' := fun h ↦ h01 (haV.1 ▸ hbV.2.1 ▸ (hinj _ _).mp h)
  have hcov' (v : N.Vertex) : v = v₀' ∨ v = v₁' ∨ v = v₂' := by
    obtain ⟨d, rfl⟩ := hsurj v
    rcases hcov (M.vertexOf d) with h | h | h
    · right; left; exact (hinj _ _).mpr (h.trans haV.1.symm)
    · right; right; exact (hinj _ _).mpr (h.trans hbV.2.1.symm)
    · left; exact (hinj _ _).mpr (h.trans haV.2.2.symm)
  have hdeg' (v : N.Vertex) : N.vertexDegree v = k + 4 := by
    obtain ⟨d, rfl⟩ := hsurj v
    rw [hdegF d, hdeg (M.vertexOf d), card_filter_fin3, card_filter_fin3]
    rcases hcov (M.vertexOf d) with h | h | h <;>
      simp [h, haV.1, haV.2.1, haV.2.2, hbV.1, hbV.2.1, hbV.2.2,
        h01, h02, h12, h01.symm, h02.symm, h12.symm]
  have haV'' : N.vertexOf ((N.facePerm ^ 0) a') = v₀' ∧ N.vertexOf ((N.facePerm ^ 1) a') = v₁' ∧
      N.vertexOf ((N.facePerm ^ 2) a') = v₂' := by
    refine ⟨haV'.1, ?_, ?_⟩
    · simpa [a', v₁'] using haV'.2.1
    · simpa [a', v₂'] using haV'.2.2
  have hbV'' : N.vertexOf ((N.facePerm ^ 0) b') = v₀' ∧ N.vertexOf ((N.facePerm ^ 1) b') = v₁' ∧
      N.vertexOf ((N.facePerm ^ 2) b') = v₂' := by
    refine ⟨?_, ?_, ?_⟩
    · exact hbV'.1.trans ((hinj _ _).mpr (hbV.2.2.trans haV.2.2.symm))
    · refine hbV'.2.1.trans ?_; rw [pow_zero, Equiv.Perm.one_apply]
      exact (hinj _ _).mpr (hbV.1.trans haV.1.symm)
    · refine hbV'.2.2.trans ?_; rw [pow_one]
      exact (hinj _ _).mpr (haV.2.1.trans hbV.2.1.symm)
  exact ⟨a₀, b₀, hneF, ha3, hb3, v₀', v₁', v₂', a', b', hne01', hne02', hne12', hcov',
    M.isConnected_tubeSurgery hneF ha3 hb3 hc, M.isTriangulation_tubeSurgery hneF ha3 hb3 ht,
    hVN.trans hV, hdeg', hne', ha', hb', haV'', hbV''⟩

private theorem fam3_step (n : ℕ) : ∃ M : RibbonGraph.{0}, Fam3Inv M (6 + 4 * n) := by
  induction n with
  | zero =>
    obtain ⟨hconn, htri, hV, hdeg, hfp, hviff⟩ :=
      torusCover_base 3 (by decide) torusC3 isClosedCocycle_torusC3 torusC3_unit_loop
    let hc := torusTriangulation1.isClosedCocycle_intCast 3 isClosedCocycle_torusC3
    let M := torusTriangulation1.cyclicCover 3 (by decide) _ hc
    let v₀ : M.Vertex := M.vertexOf (tD 0, (0 : ZMod 3))
    let v₁ : M.Vertex := M.vertexOf (tD 0, (1 : ZMod 3))
    let v₂ : M.Vertex := M.vertexOf (tD 0, (2 : ZMod 3))
    let a₀ : M.D := (tD 0, (0 : ZMod 3)); let b₀ : M.D := (tD 4, (0 : ZMod 3))
    have h01 : v₀ ≠ v₁ := fun h ↦ by have := (hviff 0 0 0 1).mp h; revert this; decide
    have h02 : v₀ ≠ v₂ := fun h ↦ by have := (hviff 0 0 0 2).mp h; revert this; decide
    have h12 : v₁ ≠ v₂ := fun h ↦ by have := (hviff 0 0 1 2).mp h; revert this; decide
    have hcov (v : M.Vertex) : v = v₀ ∨ v = v₁ ∨ v = v₂ := by
      obtain ⟨⟨d, r⟩, rfl⟩ := M.vertexOf_surjective v
      fin_cases r
      · left; exact (hviff d 0 0 0).mpr rfl
      · right; left; exact (hviff d 0 1 1).mpr rfl
      · right; right; exact (hviff d 0 2 2).mpr rfl
    have hfa1 : M.facePerm a₀ = (tD 2, 1) := by
      change M.facePerm (tD 0, (0 : ZMod 3)) = _; rw [hfp]; exact Prod.ext (by decide) (by decide)
    have hfa2 : M.facePerm (M.facePerm a₀) = (tD 4, 2) := by
      rw [hfa1, hfp]; exact Prod.ext (by decide) (by decide)
    have hfb1 : M.facePerm b₀ = (tD 0, 1) := by
      change M.facePerm (tD 4, (0 : ZMod 3)) = _; rw [hfp]; exact Prod.ext (by decide) (by decide)
    have hfb2 : M.facePerm (M.facePerm b₀) = (tD 2, 2) := by
      rw [hfb1, hfp]; exact Prod.ext (by decide) (by decide)
    have ha3 : M.faceDegree (M.faceOf a₀) = 3 := (M.isTriangulation_iff.mp htri) _
    have hb3 : M.faceDegree (M.faceOf b₀) = 3 := (M.isTriangulation_iff.mp htri) _
    have hneF : M.faceOf a₀ ≠ M.faceOf b₀ := fun h ↦ by
      obtain ⟨i, hi⟩ := (mem_faceTri_iff_exists ha3 b₀).mp h.symm
      fin_cases i
      · exact absurd (congrArg Prod.fst hi) (by decide)
      · rw [pow_one, hfa1] at hi; exact absurd (congrArg Prod.fst hi) (by decide)
      · rw [pow_two, Equiv.Perm.mul_apply, hfa2] at hi
        exact absurd (congrArg Prod.snd hi) (by decide)
    refine ⟨M, v₀, v₁, v₂, a₀, b₀, h01, h02, h12, hcov, hconn, htri, hV,
      fun v ↦ (hdeg v).trans (by omega), hneF, ha3, hb3, ?_, ?_⟩
    · refine ⟨(hviff 0 0 0 0).mpr rfl, ?_, ?_⟩
      · rw [pow_one, hfa1]; exact (hviff 2 0 1 1).mpr rfl
      · rw [pow_two, Equiv.Perm.mul_apply, hfa2]; exact (hviff 4 0 2 2).mpr rfl
    · refine ⟨(hviff 4 0 0 0).mpr rfl, ?_, ?_⟩
      · rw [pow_one, hfb1]
      · rw [pow_two, Equiv.Perm.mul_apply, hfb2]; exact (hviff 2 0 2 2).mpr rfl
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨_, _, _, _, _, hN⟩ := fam3_succ hM
    exact ⟨_, by simpa only [Nat.mul_succ, ← add_assoc] using hN⟩

private theorem family3_exists (t q : ℕ) (ht : 1 ≤ t) (hq : 0 < q) :
    ∃ C : RibbonGraph.{0}, C.IsConnected ∧ C.IsTriangulation ∧ C.vertexCount = q * 3 ∧
      (∀ v : C.Vertex, C.vertexDegree v = 4 * t + 6) := by
  obtain ⟨M, hM⟩ := fam3_step (t - 1)
  have hMc := hM
  obtain ⟨_, _, _, _, _, _, _, _, _, hc, htM, hV, _, _, _, _, _, _⟩ := hMc
  obtain ⟨a₀, b₀, hneF, ha3, hb3, _, _, _, _, _, _, _, _, _, _, _, _, hdeg',
    _, _, _, _, _⟩ := fam3_succ hM
  exact cyclicCover_of_tubeSurgery hneF ha3 hb3 hc htM hV
    (fun v ↦ (hdeg' v).trans (by omega)) q hq

/-! #### Family 4 (`V₀ = 4, k = 6 * r + 9, r ≥ 0`) -/

private def Fam4Inv (M : RibbonGraph.{0}) (k : ℕ) : Prop :=
  ∃ (vs : Fin 4 → M.Vertex) (fs : Fin 4 → M.D),
    M.IsConnected ∧ M.IsTriangulation ∧ M.vertexCount = 4 ∧
    (∀ v : M.Vertex, M.vertexDegree v = k) ∧
    Function.Injective vs ∧ (∀ v : M.Vertex, ∃ i : Fin 4, v = vs i) ∧
    (Pairwise fun i j ↦ M.faceOf (fs i) ≠ M.faceOf (fs j)) ∧
    (∀ i : Fin 4, M.faceDegree (M.faceOf (fs i)) = 3) ∧
    (M.vertexOf ((M.facePerm ^ 0) (fs 0)), M.vertexOf ((M.facePerm ^ 1) (fs 0)),
      M.vertexOf ((M.facePerm ^ 2) (fs 0))) = (vs 0, vs 1, vs 2) ∧
    (M.vertexOf ((M.facePerm ^ 0) (fs 1)), M.vertexOf ((M.facePerm ^ 1) (fs 1)),
      M.vertexOf ((M.facePerm ^ 2) (fs 1))) = (vs 2, vs 3, vs 0) ∧
    (M.vertexOf ((M.facePerm ^ 0) (fs 2)), M.vertexOf ((M.facePerm ^ 1) (fs 2)),
      M.vertexOf ((M.facePerm ^ 2) (fs 2))) = (vs 1, vs 0, vs 3) ∧
    (M.vertexOf ((M.facePerm ^ 0) (fs 3)), M.vertexOf ((M.facePerm ^ 1) (fs 3)),
      M.vertexOf ((M.facePerm ^ 2) (fs 3))) = (vs 3, vs 2, vs 1)

private theorem fam4_double {M : RibbonGraph.{0}} {k : ℕ} (hM : Fam4Inv M k) :
    ∃ (N₁ : RibbonGraph.{0}) (c₀ d₀ : N₁.D) (hne : N₁.faceOf c₀ ≠ N₁.faceOf d₀)
      (hc₀ : N₁.faceDegree (N₁.faceOf c₀) = 3) (hd₀ : N₁.faceDegree (N₁.faceOf d₀) = 3),
      N₁.IsConnected ∧ N₁.IsTriangulation ∧ N₁.vertexCount = 4 ∧
      Fam4Inv (N₁.tubeSurgery c₀ d₀ hne hc₀ hd₀) (k + 6) := by
  obtain ⟨vs, fs, hc, ht, hV, hdeg, hvinj, hvcov, hfdisj, hfdeg, hf0, hf1, hf2, hf3⟩ := hM
  simp only [pow_zero, Equiv.Perm.one_apply, pow_one, Prod.mk.injEq] at hf0 hf1 hf2 hf3
  have h01 := hfdisj (by decide : (0 : Fin 4) ≠ 1)
  have h20 := hfdisj (by decide : (2 : Fin 4) ≠ 0)
  have h21 := hfdisj (by decide : (2 : Fin 4) ≠ 1)
  have h30 := hfdisj (by decide : (3 : Fin 4) ≠ 0)
  have h31 := hfdisj (by decide : (3 : Fin 4) ≠ 1)
  have h23 := hfdisj (by decide : (2 : Fin 4) ≠ 3)
  let N₁ := M.tubeSurgery (fs 0) (fs 1) h01 (hfdeg 0) (hfdeg 1)
  have hV1 := tubeSurgery_degree_formula h01 (hfdeg 0) (hfdeg 1)
  have hW1 := tubeSurgery_wall h01 (hfdeg 0) (hfdeg 1) 0
  have hO2 := tubeSurgery_outside_face h01 (hfdeg 0) (hfdeg 1) h20 h21 (hfdeg 2)
  have hO3 := tubeSurgery_outside_face h01 (hfdeg 0) (hfdeg 1) h30 h31 (hfdeg 3)
  let N₂ := N₁.tubeSurgery (Sum.inl (fs 2)) (Sum.inl (fs 3))
    (hO2.2.2.2.2 (fs 3) h23) hO2.1 hO3.1
  have hV2 := tubeSurgery_degree_formula (hO2.2.2.2.2 (fs 3) h23) hO2.1 hO3.1
  have hW2 := tubeSurgery_wall (hO2.2.2.2.2 (fs 3) h23) hO2.1 hO3.1 0
  simp only [Fin.val_zero, Fin.val_one, zero_add, neg_zero] at hW1 hW2
  have hO0 := tubeSurgery_outside_face (hO2.2.2.2.2 (fs 3) h23) hO2.1 hO3.1
    hO2.2.2.1.symm hO3.2.2.1.symm hW1.2.1
  have hO1 := tubeSurgery_outside_face (hO2.2.2.2.2 (fs 3) h23) hO2.1 hO3.1
    hO2.2.2.2.1.symm hO3.2.2.2.1.symm hW1.2.2.1
  let rep : Fin 4 → M.D := ![fs 0, fs 2, fs 1, fs 3]
  have hrep (i : Fin 4) : M.vertexOf (rep i) = vs i := by
    fin_cases i
    exacts [hf0.1, hf2.1, hf1.1, hf3.1]
  let vs' : Fin 4 → N₂.Vertex := fun i ↦ N₂.vertexOf (Sum.inl (Sum.inl (rep i)))
  let fs' : Fin 4 → N₂.D :=
    ![Sum.inl (Sum.inl (fs 0)), Sum.inl (Sum.inl (fs 1)),
      Sum.inl (Sum.inl (fs 2)), Sum.inl (Sum.inl (fs 3))]
  have hvinj' : Function.Injective vs' := fun i j hij ↦ by
    apply hvinj; rw [← hrep i, ← hrep j]; exact (hV1.2.2.1 _ _).mp ((hV2.2.2.1 _ _).mp hij)
  have hvcov' (v : N₂.Vertex) : ∃ i : Fin 4, v = vs' i := by
    obtain ⟨d₁, rfl⟩ := hV2.2.1 v; obtain ⟨d, hd⟩ := hV1.2.1 (N₁.vertexOf d₁)
    obtain ⟨i, hi⟩ := hvcov (M.vertexOf d)
    refine ⟨i, (hV2.2.2.1 _ _).mpr ?_⟩; rw [hd]; exact (hV1.2.2.1 _ _).mpr (hi.trans (hrep i).symm)
  have hdeg1 (d : M.D) (i : Fin 4) (hd : M.vertexOf d = vs i) :
      N₁.vertexDegree (N₁.vertexOf (Sum.inl d)) = k + if i = 0 ∨ i = 2 then 4 else 2 := by
    rw [hV1.2.2.2 d, hdeg (M.vertexOf d), card_filter_fin3, card_filter_fin3]
    fin_cases i <;>
      simp [hd, hf0.1, hf0.2.1, hf0.2.2, hf1.1, hf1.2.1, hf1.2.2, hvinj.eq_iff]
  have hpow0 {α : Type} (f : Equiv.Perm α) (x : α) : (f ^ 0) x = x := by rw [pow_zero]; rfl
  have hdeg2 (v : N₂.Vertex) : N₂.vertexDegree v = k + 6 := by
    obtain ⟨i, rfl⟩ := hvcov' v
    rw [hV2.2.2.2 (Sum.inl (rep i)), hdeg1 (rep i) i (hrep i), card_filter_fin3, card_filter_fin3]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have c20 : (N₁.facePerm ^ 0) (Sum.inl (fs 2)) = Sum.inl (fs 2) := hpow0 _ _
    have c21 : (N₁.facePerm ^ 1) (Sum.inl (fs 2)) = Sum.inl (M.facePerm (fs 2)) := by
      rw [hO2.2.1 1, pow_one]
    have c22 := hO2.2.1 2
    have c30 : (N₁.facePerm ^ 0) (Sum.inl (fs 3)) = Sum.inl (fs 3) := hpow0 _ _
    have c31 : (N₁.facePerm ^ 1) (Sum.inl (fs 3)) = Sum.inl (M.facePerm (fs 3)) := by
      rw [hO3.2.1 1, pow_one]
    have c32 := hO3.2.1 2
    have hvN1 (x : M.D) (q : Fin 4) (hx : M.vertexOf x = vs q) :
        N₁.vertexOf (Sum.inl x) = N₁.vertexOf (Sum.inl (rep q)) :=
      (hV1.2.2.1 _ _).mpr (hx.trans (hrep q).symm)
    have hneN1 {p q : Fin 4} :
        N₁.vertexOf (Sum.inl (rep p)) = N₁.vertexOf (Sum.inl (rep q)) ↔ p = q :=
      ⟨fun e ↦ hvinj ((hrep p).symm.trans (((hV1.2.2.1 _ _).mp e).trans (hrep q))),
        fun e ↦ by rw [e]⟩
    dsimp only [N₁] at c20 c21 c22 c30 c31 c32 hvN1 hneN1
    simp only [c20, c21, c22, c30, c31, c32, hvN1 _ _ hf2.1, hvN1 _ _ hf2.2.1,
      hvN1 _ _ hf2.2.2, hvN1 _ _ hf3.1, hvN1 _ _ hf3.2.1, hvN1 _ _ hf3.2.2, hneN1]
    fin_cases i <;> simp
  have hlift {x : N₁.D} {y : M.D} (h : N₁.vertexOf x = N₁.vertexOf (Sum.inl y)) :
      N₂.vertexOf (Sum.inl x) = N₂.vertexOf (Sum.inl (Sum.inl y)) := by
    obtain ⟨d, hd⟩ := hV1.2.1 (N₁.vertexOf x)
    exact (hV2.2.2.1 _ _).mpr
      (hd.trans ((hV1.2.2.1 _ _).mpr ((hV1.2.2.1 _ _).mp (hd.symm.trans h))))
  have hmap (x : M.D) (q : Fin 4) (hx : M.vertexOf x = vs q) :
      N₂.vertexOf (Sum.inl (Sum.inl x)) = vs' q :=
    (hV2.2.2.1 _ _).mpr ((hV1.2.2.1 _ _).mpr (hx.trans (hrep q).symm))
  have hfsdisj : Pairwise fun i j ↦ N₂.faceOf (fs' i) ≠ N₂.faceOf (fs' j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact hO0.2.2.2.2 _ hW1.1
      | exact hO0.2.2.1 | exact hO0.2.2.2.1 | exact hO1.2.2.2.2 _ hW1.1.symm
      | exact hO1.2.2.1 | exact hO1.2.2.2.1 | exact hO0.2.2.1.symm
      | exact hO1.2.2.1.symm | exact hW2.1 | exact hO0.2.2.2.1.symm
      | exact hO1.2.2.2.1.symm | exact hW2.1.symm
  have hfsdeg (i : Fin 4) : N₂.faceDegree (N₂.faceOf (fs' i)) = 3 := by
    fin_cases i; exacts [hO0.1, hO1.1, hW2.2.1, hW2.2.2.1]
  have hcN1 := M.isConnected_tubeSurgery h01 (hfdeg 0) (hfdeg 1) hc
  have htN1 := M.isTriangulation_tubeSurgery h01 (hfdeg 0) (hfdeg 1) ht
  refine ⟨N₁, Sum.inl (fs 2), Sum.inl (fs 3), hO2.2.2.2.2 (fs 3) h23, hO2.1, hO3.1,
    hcN1, htN1, hV1.1.trans hV, vs', fs', N₁.isConnected_tubeSurgery _ _ _ hcN1,
    N₁.isTriangulation_tubeSurgery _ _ _ htN1,
    hV2.1.trans (hV1.1.trans hV), hdeg2, hvinj', hvcov', hfsdisj, hfsdeg, ?_, ?_, ?_, ?_⟩
  · change (N₂.vertexOf ((N₂.facePerm ^ 0) (Sum.inl (Sum.inl (fs 0)))),
      N₂.vertexOf ((N₂.facePerm ^ 1) (Sum.inl (Sum.inl (fs 0)))),
      N₂.vertexOf ((N₂.facePerm ^ 2) (Sum.inl (Sum.inl (fs 0))))) = (vs' 0, vs' 1, vs' 2)
    refine Prod.ext ((congrArg N₂.vertexOf (hpow0 _ _)).trans (hmap _ 0 hf0.1))
      (Prod.ext ?_ ?_)
    · dsimp only
      have hw1 := hW1.2.2.2.1.2.1
      rw [pow_one, hpow0, pow_one] at hw1
      rw [hO0.2.1 1, pow_one]
      exact (hlift hw1).trans (hmap _ 1 hf0.2.1)
    · dsimp only
      have hw2 := hW1.2.2.2.1.2.2
      rw [hpow0, hpow0] at hw2
      rw [hO0.2.1 2]
      exact (hlift hw2).trans (hmap _ 2 hf1.1)
  · change (N₂.vertexOf ((N₂.facePerm ^ 0) (Sum.inl (Sum.inl (fs 1)))),
      N₂.vertexOf ((N₂.facePerm ^ 1) (Sum.inl (Sum.inl (fs 1)))),
      N₂.vertexOf ((N₂.facePerm ^ 2) (Sum.inl (Sum.inl (fs 1))))) = (vs' 2, vs' 3, vs' 0)
    refine Prod.ext ((congrArg N₂.vertexOf (hpow0 _ _)).trans (hmap _ 2 hf1.1))
      (Prod.ext ?_ ?_)
    · dsimp only
      have hw1 := hW1.2.2.2.2.2.1
      rw [pow_one, hpow0, pow_one] at hw1
      rw [hO1.2.1 1, pow_one]
      exact (hlift hw1).trans (hmap _ 3 hf1.2.1)
    · dsimp only
      have hw2 := hW1.2.2.2.2.2.2
      rw [hpow0, hpow0] at hw2
      rw [hO1.2.1 2]
      exact (hlift hw2).trans (hmap _ 0 hf0.1)
  · change (N₂.vertexOf ((N₂.facePerm ^ 0) (Sum.inl (Sum.inl (fs 2)))),
      N₂.vertexOf ((N₂.facePerm ^ 1) (Sum.inl (Sum.inl (fs 2)))),
      N₂.vertexOf ((N₂.facePerm ^ 2) (Sum.inl (Sum.inl (fs 2))))) = (vs' 1, vs' 0, vs' 3)
    refine Prod.ext ((congrArg N₂.vertexOf (hpow0 _ _)).trans (hmap _ 1 hf2.1))
      (Prod.ext ?_ ?_)
    · dsimp only
      have hw1 := hW2.2.2.2.1.2.1
      have c21 : N₁.facePerm (Sum.inl (fs 2)) = Sum.inl (M.facePerm (fs 2)) := by
        have h := hO2.2.1 1; rw [pow_one, pow_one] at h; exact h
      simp only [pow_zero, pow_one] at hw1
      change N₂.vertexOf (N₂.facePerm (Sum.inl (Sum.inl (fs 2)))) =
        N₂.vertexOf (Sum.inl (N₁.facePerm (Sum.inl (fs 2)))) at hw1
      rw [pow_one, hw1, c21]
      exact hmap _ 0 hf2.2.1
    · dsimp only
      have hw2 := hW2.2.2.2.1.2.2
      simp only [pow_zero] at hw2
      change N₂.vertexOf ((N₂.facePerm ^ 2) (Sum.inl (Sum.inl (fs 2)))) =
        N₂.vertexOf (Sum.inl (Sum.inl (fs 3))) at hw2
      rw [hw2]
      exact hmap _ 3 hf3.1
  · change (N₂.vertexOf ((N₂.facePerm ^ 0) (Sum.inl (Sum.inl (fs 3)))),
      N₂.vertexOf ((N₂.facePerm ^ 1) (Sum.inl (Sum.inl (fs 3)))),
      N₂.vertexOf ((N₂.facePerm ^ 2) (Sum.inl (Sum.inl (fs 3))))) = (vs' 3, vs' 2, vs' 1)
    refine Prod.ext ((congrArg N₂.vertexOf (hpow0 _ _)).trans (hmap _ 3 hf3.1))
      (Prod.ext ?_ ?_)
    · dsimp only
      have hw1 := hW2.2.2.2.2.2.1
      have c31 : N₁.facePerm (Sum.inl (fs 3)) = Sum.inl (M.facePerm (fs 3)) := by
        have h := hO3.2.1 1; rw [pow_one, pow_one] at h; exact h
      simp only [pow_zero, pow_one] at hw1
      change N₂.vertexOf (N₂.facePerm (Sum.inl (Sum.inl (fs 3)))) =
        N₂.vertexOf (Sum.inl (N₁.facePerm (Sum.inl (fs 3)))) at hw1
      rw [pow_one, hw1, c31]
      exact hmap _ 2 hf3.2.1
    · dsimp only
      have hw2 := hW2.2.2.2.2.2.2
      simp only [pow_zero] at hw2
      change N₂.vertexOf ((N₂.facePerm ^ 2) (Sum.inl (Sum.inl (fs 3)))) =
        N₂.vertexOf (Sum.inl (Sum.inl (fs 2))) at hw2
      rw [hw2]
      exact hmap _ 1 hf2.1

private theorem fam4_step (r : ℕ) : ∃ M : RibbonGraph.{0}, Fam4Inv M (3 + 6 * r) := by
  induction r with
  | zero =>
    obtain ⟨hc, ht, hV, hdeg, _⟩ := tetraMap_regular_triangulation
    obtain ⟨vs, fs, hvinj, hvcov, hfdisj, hfdeg, hf0, hf1, hf2, hf3⟩ :=
      tetraMap_four_face_basis
    exact ⟨tetraMap, vs, fs, hc, ht, hV, hdeg, hvinj, hvcov, hfdisj, hfdeg,
      hf0, hf1, hf2, hf3⟩
  | succ r ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨_, _, _, _, _, _, _, _, _, hN⟩ := fam4_double hM
    exact ⟨_, by simpa only [Nat.mul_succ, ← add_assoc] using hN⟩

private theorem family4_exists (r q : ℕ) (hq : 0 < q) :
    ∃ C : RibbonGraph.{0}, C.IsConnected ∧ C.IsTriangulation ∧ C.vertexCount = q * 4 ∧
      (∀ v : C.Vertex, C.vertexDegree v = 6 * r + 9) := by
  obtain ⟨M, hM⟩ := fam4_step r
  obtain ⟨N₁, c₀, d₀, hne, hc₀, hd₀, hc1, ht1, hV1, _, _, _, _, _, hdeg2,
    _, _, _, _, _, _, _, _⟩ := fam4_double hM
  exact cyclicCover_of_tubeSurgery hne hc₀ hd₀ hc1 ht1 hV1
    (fun v ↦ (hdeg2 v).trans (by omega)) q hq

/-! #### Family 5 (`V₀ = 6, k = 6 + 2 * t, t ≥ 1`) -/

private def Fam5Inv (M : RibbonGraph.{0}) (k : ℕ) : Prop :=
  ∃ a₀ b₀ : M.D, M.IsConnected ∧ M.IsTriangulation ∧ M.vertexCount = 6 ∧
    (∀ v : M.Vertex, M.vertexDegree v = k) ∧
    M.faceOf a₀ ≠ M.faceOf b₀ ∧ M.faceDegree (M.faceOf a₀) = 3 ∧
    M.faceDegree (M.faceOf b₀) = 3 ∧
    Function.Injective (fun p : Fin 2 × Fin 3 ↦
      match p.1 with
      | 0 => M.vertexOf ((M.facePerm ^ p.2.1) a₀)
      | 1 => M.vertexOf ((M.facePerm ^ p.2.1) b₀))

private theorem fam5_succ {M : RibbonGraph.{0}} {k : ℕ} (hM : Fam5Inv M k) :
    ∃ (a₀ b₀ : M.D) (hne : M.faceOf a₀ ≠ M.faceOf b₀)
      (ha : M.faceDegree (M.faceOf a₀) = 3) (hb : M.faceDegree (M.faceOf b₀) = 3),
      Fam5Inv (M.tubeSurgery a₀ b₀ hne ha hb) (k + 2) := by
  obtain ⟨a₀, b₀, hc, ht, hV, hdeg, hneF, ha3, hb3, h6⟩ := hM
  let N := M.tubeSurgery a₀ b₀ hneF ha3 hb3
  obtain ⟨hVN, _, e, he, hda, hdb, _⟩ := M.vertexCount_and_degrees_tubeSurgery hneF ha3 hb3 h6
  obtain ⟨hne', ha', hb', h6'⟩ := M.tubeSurgery_wallFaces_disjoint hneF ha3 hb3 h6
  let phi : Fin 2 × Fin 3 → M.Vertex := fun p ↦ match p.1 with
    | 0 => M.vertexOf ((M.facePerm ^ p.2.1) a₀)
    | 1 => M.vertexOf ((M.facePerm ^ p.2.1) b₀)
  have hsurj : Function.Surjective phi :=
    ((Fintype.bijective_iff_injective_and_card phi).mpr ⟨h6, by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← M.vertexCount_def, hV]⟩).2
  have hdegN (v : N.Vertex) : N.vertexDegree v = k + 2 := by
    obtain ⟨⟨t, i⟩, hp⟩ := hsurj (e v)
    fin_cases t
    · have hv : v = N.vertexOf (Sum.inl ((M.facePerm ^ i.1) a₀)) :=
        e.injective (by rw [← hp, he])
      rw [hv, hda i, hdeg]
    · have hv : v = N.vertexOf (Sum.inl ((M.facePerm ^ i.1) b₀)) :=
        e.injective (by rw [← hp, he])
      rw [hv, hdb i, hdeg]
  exact ⟨a₀, b₀, hneF, ha3, hb3, Sum.inl a₀, Sum.inl (M.facePerm b₀),
    M.isConnected_tubeSurgery hneF ha3 hb3 hc,
    M.isTriangulation_tubeSurgery hneF ha3 hb3 ht, hVN.trans hV, hdegN, hne', ha', hb', h6'⟩

private theorem fam5_step (n : ℕ) : ∃ M : RibbonGraph.{0}, Fam5Inv M (6 + 2 * n) := by
  induction n with
  | zero =>
    obtain ⟨hconn, htri, hV, hdeg, hfp, hviff⟩ :=
      torusCover_base 6 (by decide) torusC3 isClosedCocycle_torusC3 torusC3_unit_loop
    let hc := torusTriangulation1.isClosedCocycle_intCast 6 isClosedCocycle_torusC3
    let M := torusTriangulation1.cyclicCover 6 (by decide) _ hc
    let a₀ : M.D := (tD 0, (0 : ZMod 6)); let b₀ : M.D := (tD 0, (3 : ZMod 6))
    have ha3 : M.faceDegree (M.faceOf a₀) = 3 := (M.isTriangulation_iff.mp htri) _
    have hb3 : M.faceDegree (M.faceOf b₀) = 3 := (M.isTriangulation_iff.mp htri) _
    have hfa1 : M.facePerm a₀ = (tD 2, 1) := by
      change M.facePerm (tD 0, (0 : ZMod 6)) = _; rw [hfp]; exact Prod.ext (by decide) (by decide)
    have hfa2 : M.facePerm (M.facePerm a₀) = (tD 4, 2) := by
      rw [hfa1, hfp]; exact Prod.ext (by decide) (by decide)
    have hfb1 : M.facePerm b₀ = (tD 2, 4) := by
      change M.facePerm (tD 0, (3 : ZMod 6)) = _; rw [hfp]; exact Prod.ext (by decide) (by decide)
    have hfb2 : M.facePerm (M.facePerm b₀) = (tD 4, 5) := by
      rw [hfb1, hfp]; exact Prod.ext (by decide) (by decide)
    have hneF : M.faceOf a₀ ≠ M.faceOf b₀ := fun h ↦ by
      obtain ⟨i, hi⟩ := (mem_faceTri_iff_exists ha3 b₀).mp h.symm
      fin_cases i
      · exact absurd (congrArg Prod.snd hi) (by decide)
      · rw [pow_one, hfa1] at hi; exact absurd (congrArg Prod.fst hi) (by decide)
      · rw [pow_two, Equiv.Perm.mul_apply, hfa2] at hi
        exact absurd (congrArg Prod.fst hi) (by decide)
    have h6 : Function.Injective (fun p : Fin 2 × Fin 3 ↦
        match p.1 with
        | 0 => M.vertexOf ((M.facePerm ^ p.2.1) a₀)
        | 1 => M.vertexOf ((M.facePerm ^ p.2.1) b₀)) := by
      intro p q hpq
      let g : Fin 2 × Fin 3 → ZMod 6 := ![0, 1, 2, 3, 4, 5] ∘
        (fun p : Fin 2 × Fin 3 ↦ ⟨3 * p.1.1 + p.2.1, by omega⟩)
      have hval (r : Fin 2 × Fin 3) : (match r.1 with
          | 0 => M.vertexOf ((M.facePerm ^ r.2.1) a₀)
          | 1 => M.vertexOf ((M.facePerm ^ r.2.1) b₀)) = M.vertexOf (tD 0, g r) := by
        rcases r with ⟨t, i⟩
        fin_cases t <;> fin_cases i <;> dsimp only
        · exact (hviff 0 0 0 0).mpr rfl
        · rw [pow_one, hfa1]; exact (hviff 2 0 1 1).mpr rfl
        · rw [pow_two, Equiv.Perm.mul_apply, hfa2]; exact (hviff 4 0 2 2).mpr rfl
        · exact (hviff 0 0 3 3).mpr rfl
        · rw [pow_one, hfb1]; exact (hviff 2 0 4 4).mpr rfl
        · rw [pow_two, Equiv.Perm.mul_apply, hfb2]; exact (hviff 4 0 5 5).mpr rfl
      dsimp only at hpq
      rw [hval p, hval q, hviff] at hpq
      rcases p with ⟨tp, ip⟩; rcases q with ⟨tq, iq⟩
      fin_cases tp <;> fin_cases ip <;> fin_cases tq <;> fin_cases iq <;>
        first | rfl | exact absurd hpq (by decide)
    exact ⟨M, a₀, b₀, hconn, htri, hV, fun v ↦ (hdeg v).trans (by omega), hneF, ha3, hb3, h6⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨_, _, _, _, _, hN⟩ := fam5_succ hM
    exact ⟨_, by simpa only [Nat.mul_succ, ← add_assoc] using hN⟩

private theorem family5_exists (t q : ℕ) (ht : 1 ≤ t) (hq : 0 < q) :
    ∃ C : RibbonGraph.{0}, C.IsConnected ∧ C.IsTriangulation ∧ C.vertexCount = q * 6 ∧
      (∀ v : C.Vertex, C.vertexDegree v = 6 + 2 * t) := by
  obtain ⟨M, hM⟩ := fam5_step (t - 1)
  have hMc := hM
  obtain ⟨_, _, hc, htM, hV, _, _, _, _, _⟩ := hMc
  obtain ⟨a₀, b₀, hneF, ha3, hb3, _, _, _, _, _, hdeg', _, _, _, _⟩ := fam5_succ hM
  exact cyclicCover_of_tubeSurgery hneF ha3 hb3 hc htM hV
    (fun v ↦ (hdeg' v).trans (by omega)) q hq

/-! #### Family 6 (`V₀ = 12, k = 7 + 2 * r, r ≥ 0`) -/

private def Fam6Inv (M : RibbonGraph.{0}) (k1 k2 : ℕ) : Prop :=
  ∃ F : Fin 4 → M.D, M.IsConnected ∧ M.IsTriangulation ∧ M.vertexCount = 12 ∧
    (Pairwise fun i j ↦ M.faceOf (F i) ≠ M.faceOf (F j)) ∧
    (∀ i : Fin 4, M.faceDegree (M.faceOf (F i)) = 3) ∧
    Function.Injective (fun p : Fin 4 × Fin 3 ↦ M.vertexOf ((M.facePerm ^ p.2.1) (F p.1))) ∧
    (∀ (t : Fin 2) (j : Fin 3),
      M.vertexDegree (M.vertexOf ((M.facePerm ^ j.1) (F ⟨t.1, by omega⟩))) = k1) ∧
    (∀ (t : Fin 2) (j : Fin 3),
      M.vertexDegree (M.vertexOf ((M.facePerm ^ j.1) (F ⟨t.1 + 2, by omega⟩))) = k2)

private theorem fam6_half_step {M : RibbonGraph.{0}} {k1 k2 : ℕ} (hM : Fam6Inv M k1 k2) :
    ∃ (a₀ b₀ : M.D) (hne : M.faceOf a₀ ≠ M.faceOf b₀)
      (ha : M.faceDegree (M.faceOf a₀) = 3) (hb : M.faceDegree (M.faceOf b₀) = 3),
      Fam6Inv (M.tubeSurgery a₀ b₀ hne ha hb) k2 (k1 + 2) := by
  obtain ⟨F, hc, ht, hV, hfdisj, hfdeg, h12, hdeg1, hdeg2⟩ := hM
  have h01 := hfdisj (by decide : (0 : Fin 4) ≠ 1)
  have h20 := hfdisj (by decide : (2 : Fin 4) ≠ 0)
  have h21 := hfdisj (by decide : (2 : Fin 4) ≠ 1)
  have h30 := hfdisj (by decide : (3 : Fin 4) ≠ 0)
  have h31 := hfdisj (by decide : (3 : Fin 4) ≠ 1)
  have h23 := hfdisj (by decide : (2 : Fin 4) ≠ 3)
  let N := M.tubeSurgery (F 0) (F 1) h01 (hfdeg 0) (hfdeg 1)
  have h6 : Function.Injective (fun p : Fin 2 × Fin 3 ↦
      match p.1 with
      | 0 => M.vertexOf ((M.facePerm ^ p.2.1) (F 0))
      | 1 => M.vertexOf ((M.facePerm ^ p.2.1) (F 1))) := fun p q hpq ↦ by
    let emb : Fin 2 × Fin 3 → Fin 4 × Fin 3 := fun r ↦ (⟨r.1.1, by omega⟩, r.2)
    have hval (r : Fin 2 × Fin 3) : (match r.1 with
        | 0 => M.vertexOf ((M.facePerm ^ r.2.1) (F 0))
        | 1 => M.vertexOf ((M.facePerm ^ r.2.1) (F 1))) =
        M.vertexOf ((M.facePerm ^ (emb r).2.1) (F (emb r).1)) := by
      rcases r with ⟨t, j⟩; fin_cases t <;> rfl
    have h := h12 (hval p |>.symm.trans (hpq.trans (hval q)))
    rcases p with ⟨tp, jp⟩; rcases q with ⟨tq, jq⟩
    have h1 : tp = tq := Fin.ext (by
      have hfst := congrArg (fun x : Fin 4 × Fin 3 ↦ x.1.1) h
      dsimp only [emb] at hfst; omega)
    exact Prod.ext h1 (congrArg (fun x : Fin 4 × Fin 3 ↦ x.2) h)
  obtain ⟨hVN, _, e, he, hda, hdb, hdo⟩ :=
    M.vertexCount_and_degrees_tubeSurgery h01 (hfdeg 0) (hfdeg 1) h6
  obtain ⟨hne', _, _, _⟩ := M.tubeSurgery_wallFaces_disjoint h01 (hfdeg 0) (hfdeg 1) h6
  have hW0 := tubeSurgery_wall h01 (hfdeg 0) (hfdeg 1) 0
  have hW1 := tubeSurgery_wall h01 (hfdeg 0) (hfdeg 1) 1
  simp only [Fin.val_zero, Fin.val_one, zero_add, neg_zero] at hW0 hW1
  have hO2 := tubeSurgery_outside_face h01 (hfdeg 0) (hfdeg 1) h20 h21 (hfdeg 2)
  have hO3 := tubeSurgery_outside_face h01 (hfdeg 0) (hfdeg 1) h30 h31 (hfdeg 3)
  let F' : Fin 4 → N.D
    | 0 => Sum.inl (F 2)
    | 1 => Sum.inl (F 3)
    | 2 => Sum.inl (F 0)
    | 3 => Sum.inl (M.facePerm (F 1))
  have hout_ne_l1 {c₀ : M.D}
      (hpow : ∀ k : ℕ, (N.facePerm ^ k) (Sum.inl c₀) = Sum.inl ((M.facePerm ^ k) c₀))
      (hdegc : N.faceDegree (N.faceOf (Sum.inl c₀)) = 3) (hc1 : M.faceOf c₀ ≠ M.faceOf (F 1)) :
      N.faceOf (Sum.inl c₀) ≠ N.faceOf (Sum.inl (M.facePerm (F 1))) := fun heq ↦ by
    obtain ⟨k, hk⟩ := (mem_faceTri_iff_exists hdegc (Sum.inl (M.facePerm (F 1)))).mp heq.symm
    rw [hpow] at hk
    exact hc1
      ((M.faceOf_eq_faceOf_iff.mpr ⟨k.1, (Sum.inl.inj hk).symm⟩).trans (M.faceOf_facePerm _))
  have hF'disj : Pairwise fun i j ↦ N.faceOf (F' i) ≠ N.faceOf (F' j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact hO2.2.2.2.2 (F 3) h23 | exact hO2.2.2.1
      | exact hout_ne_l1 hO2.2.1 hO2.1 h21 | exact (hO2.2.2.2.2 (F 3) h23).symm
      | exact hO3.2.2.1 | exact hout_ne_l1 hO3.2.1 hO3.1 h31 | exact hO2.2.2.1.symm
      | exact hO3.2.2.1.symm | exact hne'
      | exact (hout_ne_l1 hO2.2.1 hO2.1 h21).symm | exact (hout_ne_l1 hO3.2.1 hO3.1 h31).symm
      | exact hne'.symm
  have hF'deg (i : Fin 4) : N.faceDegree (N.faceOf (F' i)) = 3 := by
    fin_cases i
    · exact hO2.1
    · exact hO3.1
    · exact hW0.2.1
    · have h1 := hW1.2.2.1
      rw [pow_one] at h1
      exact h1
  let toM : Fin 4 × Fin 3 → Fin 4 × Fin 3
    | (0, j) => (2, j) | (1, j) => (3, j)
    | (2, 0) => (0, 0) | (2, 1) => (0, 1) | (2, 2) => (1, 0)
    | (3, 0) => (1, 1) | (3, 1) => (1, 2) | (3, 2) => (0, 2)
  let ofM : Fin 4 × Fin 3 → Fin 4 × Fin 3
    | (2, j) => (0, j) | (3, j) => (1, j)
    | (0, 0) => (2, 0) | (0, 1) => (2, 1) | (1, 0) => (2, 2)
    | (1, 1) => (3, 0) | (1, 2) => (3, 1) | (0, 2) => (3, 2)
  have hof_to : ∀ p : Fin 4 × Fin 3, ofM (toM p) = p := by decide
  have hmapN (p : Fin 4 × Fin 3) :
      e (N.vertexOf ((N.facePerm ^ p.2.1) (F' p.1))) =
        M.vertexOf ((M.facePerm ^ (toM p).2.1) (F (toM p).1)) := by
    rcases p with ⟨i, j⟩
    fin_cases i
    · simp only [F', toM]; rw [hO2.2.1, he]
    · simp only [F', toM]; rw [hO3.2.1, he]
    · fin_cases j
      · have hw := hW0.2.2.2.1.1
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hw
        simp only [F', toM, pow_zero, Equiv.Perm.coe_one]
        exact (congrArg e hw).trans (he _)
      · have hw := hW0.2.2.2.1.2.1
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq, pow_one] at hw
        simp only [F', toM, pow_one]
        exact (congrArg e hw).trans (he _)
      · have hw := hW0.2.2.2.1.2.2
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hw
        simp only [F', toM]
        exact (congrArg e hw).trans (he _)
    · fin_cases j
      · have hw := hW1.2.2.2.2.1
        simp only [pow_zero, Equiv.Perm.coe_one, pow_one] at hw
        simp only [F', toM, pow_zero, Equiv.Perm.coe_one]
        exact (congrArg e hw).trans (he _)
      · have hw := hW1.2.2.2.2.2.1
        simp only [pow_one] at hw
        simp only [F', toM, pow_one]
        exact (congrArg e hw).trans (he _)
      · have hw := hW1.2.2.2.2.2.2
        simp only [pow_one] at hw
        simp only [F', toM]
        exact (congrArg e hw).trans (he _)
  have h12' : Function.Injective (fun p : Fin 4 × Fin 3 ↦
      N.vertexOf ((N.facePerm ^ p.2.1) (F' p.1))) := fun p q hpq ↦ by
    have hm := h12 ((hmapN p).symm.trans ((congrArg e hpq).trans (hmapN q)))
    rw [← hof_to p, ← hof_to q, hm]
  have hdeg1' (t : Fin 2) (j : Fin 3) :
      N.vertexDegree (N.vertexOf ((N.facePerm ^ j.1) (F' ⟨t.1, by omega⟩))) = k2 := by
    have hinl : (N.facePerm ^ j.1) (F' ⟨t.1, by omega⟩) =
        Sum.inl ((M.facePerm ^ j.1) (F ⟨t.1 + 2, by omega⟩)) := by
      fin_cases t; exacts [hO2.2.1 j.1, hO3.2.1 j.1]
    rw [hinl, hdo ((M.facePerm ^ j.1) (F ⟨t.1 + 2, by omega⟩))
      (fun i h ↦ by
        have hEq := congrArg (fun p : Fin 4 × Fin 3 ↦ p.1.1)
          (h12 (a₁ := (⟨t.1 + 2, by omega⟩, j)) (a₂ := (0, i)) h)
        dsimp only at hEq; omega)
      (fun i h ↦ by
        have hEq := congrArg (fun p : Fin 4 × Fin 3 ↦ p.1.1)
          (h12 (a₁ := (⟨t.1 + 2, by omega⟩, j)) (a₂ := (1, i)) h)
        dsimp only at hEq; omega)]
    exact hdeg2 t j
  have hdeg2' (t : Fin 2) (j : Fin 3) :
      N.vertexDegree (N.vertexOf ((N.facePerm ^ j.1) (F' ⟨t.1 + 2, by omega⟩))) = k1 + 2 := by
    have hd0 (m : Fin 3) : M.vertexDegree (M.vertexOf ((M.facePerm ^ m.1) (F 0))) = k1 :=
      hdeg1 0 m
    have hd1 (m : Fin 3) : M.vertexDegree (M.vertexOf ((M.facePerm ^ m.1) (F 1))) = k1 :=
      hdeg1 1 m
    fin_cases t <;> fin_cases j
    · have hw := hW0.2.2.2.1.1
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hw
      simp only [F', pow_zero, Equiv.Perm.coe_one]
      have h := hda 0; rw [hd0 0] at h
      simpa using (congrArg N.vertexDegree hw).trans h
    · have hw := hW0.2.2.2.1.2.1
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq, pow_one] at hw
      simp only [F', pow_one]
      have h := hda 1; rw [hd0 1] at h
      simpa using (congrArg N.vertexDegree hw).trans h
    · have hw := hW0.2.2.2.1.2.2
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hw
      simp only [F']
      have h := hdb 0; rw [hd1 0] at h
      simpa using (congrArg N.vertexDegree hw).trans h
    · have hw := hW1.2.2.2.2.1
      simp only [pow_zero, Equiv.Perm.coe_one, pow_one] at hw
      simp only [F', pow_zero, Equiv.Perm.coe_one]
      have h := hdb 1; rw [hd1 1] at h
      simpa using (congrArg N.vertexDegree hw).trans h
    · have hw := hW1.2.2.2.2.2.1
      simp only [pow_one] at hw
      simp only [F', pow_one]
      have h := hdb 2; rw [hd1 2] at h
      simpa using (congrArg N.vertexDegree hw).trans h
    · have hw := hW1.2.2.2.2.2.2
      simp only [pow_one] at hw
      simp only [F']
      have h := hda 2; rw [hd0 2] at h
      simpa using (congrArg N.vertexDegree hw).trans h
  exact ⟨F 0, F 1, h01, hfdeg 0, hfdeg 1, F',
    M.isConnected_tubeSurgery h01 (hfdeg 0) (hfdeg 1) hc,
    M.isTriangulation_tubeSurgery h01 (hfdeg 0) (hfdeg 1) ht, hVN.trans hV,
    hF'disj, hF'deg, h12', hdeg1', hdeg2'⟩

private theorem fam6_step (n : ℕ) :
    ∃ M : RibbonGraph.{0}, Fam6Inv M (5 + 2 * (n / 2)) (5 + 2 * ((n + 1) / 2)) := by
  induction n with
  | zero =>
    obtain ⟨hc, ht, hV, hdeg, _⟩ := icoMap_regular_triangulation
    obtain ⟨F, hfdisj, hfdeg, h12⟩ := icoMap_four_face_basis
    exact ⟨icoMap, F, hc, ht, hV, hfdisj, hfdeg, h12, fun _ _ ↦ hdeg _, fun _ _ ↦ hdeg _⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨_, _, _, _, _, F', hc', ht', hV', hF'disj, hF'deg, h12', hdeg1', hdeg2'⟩ :=
      fam6_half_step hM
    have h2 : 5 + 2 * (n / 2) + 2 = 5 + 2 * ((n + 1 + 1) / 2) := by omega
    exact ⟨_, F', hc', ht', hV', hF'disj, hF'deg, h12', hdeg1', fun t j ↦ (hdeg2' t j).trans h2⟩

private theorem family6_exists (r q : ℕ) (hq : 0 < q) :
    ∃ C : RibbonGraph.{0}, C.IsConnected ∧ C.IsTriangulation ∧ C.vertexCount = q * 12 ∧
      (∀ v : C.Vertex, C.vertexDegree v = 7 + 2 * r) := by
  obtain ⟨M, hM⟩ := fam6_step (2 * r + 1)
  obtain ⟨F, hc, ht, hV, hfdisj, hfdeg, h12, hdeg1, hdeg2⟩ := hM
  have h01 := hfdisj (by decide : (0 : Fin 4) ≠ 1)
  have h6 : Function.Injective (fun p : Fin 2 × Fin 3 ↦
      match p.1 with
      | 0 => M.vertexOf ((M.facePerm ^ p.2.1) (F 0))
      | 1 => M.vertexOf ((M.facePerm ^ p.2.1) (F 1))) := fun p q hpq ↦ by
    let emb : Fin 2 × Fin 3 → Fin 4 × Fin 3 := fun r ↦ (⟨r.1.1, by omega⟩, r.2)
    have hval (s : Fin 2 × Fin 3) : (match s.1 with
        | 0 => M.vertexOf ((M.facePerm ^ s.2.1) (F 0))
        | 1 => M.vertexOf ((M.facePerm ^ s.2.1) (F 1))) =
        M.vertexOf ((M.facePerm ^ (emb s).2.1) (F (emb s).1)) := by
      rcases s with ⟨t, j⟩; fin_cases t <;> rfl
    have h := h12 (hval p |>.symm.trans (hpq.trans (hval q)))
    rcases p with ⟨tp, jp⟩; rcases q with ⟨tq, jq⟩
    have h1 : tp = tq := Fin.ext (by
      have hfst := congrArg (fun x : Fin 4 × Fin 3 ↦ x.1.1) h
      dsimp only [emb] at hfst; omega)
    exact Prod.ext h1 (congrArg (fun x : Fin 4 × Fin 3 ↦ x.2) h)
  let N := M.tubeSurgery (F 0) (F 1) h01 (hfdeg 0) (hfdeg 1)
  obtain ⟨_, _, e, he, hda, hdb, hdo⟩ :=
    M.vertexCount_and_degrees_tubeSurgery h01 (hfdeg 0) (hfdeg 1) h6
  have hsurj : Function.Surjective (fun p : Fin 4 × Fin 3 ↦
      M.vertexOf ((M.facePerm ^ p.2.1) (F p.1))) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h12, by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← M.vertexCount_def, hV]⟩).2
  have hdegN (v : N.Vertex) : N.vertexDegree v = 7 + 2 * r := by
    obtain ⟨⟨t, j⟩, hp⟩ := hsurj (e v)
    have hv : v = N.vertexOf (Sum.inl ((M.facePerm ^ j.1) (F t))) :=
      e.injective (by rw [he]; exact hp.symm)
    rw [hv]
    fin_cases t <;> dsimp only
    · change N.vertexDegree (N.vertexOf (Sum.inl ((M.facePerm ^ j.1) (F 0)))) = 7 + 2 * r
      rw [hda j]; exact (congrArg (· + 2) (hdeg1 0 j)).trans (by omega)
    · change N.vertexDegree (N.vertexOf (Sum.inl ((M.facePerm ^ j.1) (F 1)))) = 7 + 2 * r
      rw [hdb j]; exact (congrArg (· + 2) (hdeg1 1 j)).trans (by omega)
    · change N.vertexDegree (N.vertexOf (Sum.inl ((M.facePerm ^ j.1) (F 2)))) = 7 + 2 * r
      rw [hdo _ (fun i h ↦ by
          have hEq := congrArg (fun p : Fin 4 × Fin 3 ↦ p.1.1)
            (h12 (a₁ := (2, j)) (a₂ := (0, i)) h)
          dsimp only at hEq; omega)
        (fun i h ↦ by
          have hEq := congrArg (fun p : Fin 4 × Fin 3 ↦ p.1.1)
            (h12 (a₁ := (2, j)) (a₂ := (1, i)) h)
          dsimp only at hEq; omega)]
      exact (hdeg2 0 j).trans (by omega)
    · change N.vertexDegree (N.vertexOf (Sum.inl ((M.facePerm ^ j.1) (F 3)))) = 7 + 2 * r
      rw [hdo _ (fun i h ↦ by
          have hEq := congrArg (fun p : Fin 4 × Fin 3 ↦ p.1.1)
            (h12 (a₁ := (3, j)) (a₂ := (0, i)) h)
          dsimp only at hEq; omega)
        (fun i h ↦ by
          have hEq := congrArg (fun p : Fin 4 × Fin 3 ↦ p.1.1)
            (h12 (a₁ := (3, j)) (a₂ := (1, i)) h)
          dsimp only at hEq; omega)]
      exact (hdeg2 1 j).trans (by omega)
  exact cyclicCover_of_tubeSurgery h01 (hfdeg 0) (hfdeg 1) hc ht hV hdegN q hq

end Families

/-! ### Main existence and classification theorems -/

section Classification

private theorem genus_eq_of_regular_triangulation {M : RibbonGraph.{0}} {k V g : ℕ}
    (hc : M.IsConnected) (ht : M.IsTriangulation) (hV : M.vertexCount = V)
    (hreg : ∀ v : M.Vertex, M.vertexDegree v = k)
    (hrel : (V : ℤ) * ((k : ℤ) - 6) = 12 * ((g : ℤ) - 1)) : M.genus = g := by
  have hsum := M.euler_degree_sum_of_isTriangulation ht
  have hv : ∑ v : M.Vertex, (6 - (M.vertexDegree v : ℤ)) = (V : ℤ) * (6 - (k : ℤ)) := by
    rw [Finset.sum_congr rfl fun v _ ↦ by rw [hreg v], Finset.sum_const, Finset.card_univ,
      ← M.vertexCount_def, hV, nsmul_eq_mul]
  have hneg : (V : ℤ) * (6 - (k : ℤ)) = 12 * (1 - (g : ℤ)) := by
    rw [show (6 : ℤ) - k = -((k : ℤ) - 6) by ring, mul_neg, hrel]
    ring
  have hχ := hc.two_sub_two_mul_genus
  omega

private theorem mod_two_eq_one_of_coprime_even {a u : ℕ} (ha : 2 ∣ a) (hc : Nat.Coprime a u) :
    u % 2 = 1 := by
  by_contra he
  have h2u : 2 ∣ u := by omega
  have h2g : 2 ∣ Nat.gcd a u := Nat.dvd_gcd ha h2u
  rw [Nat.coprime_iff_gcd_eq_one.mp hc] at h2g; omega

private theorem exists_regular_ribbonGraph_of_seven_le {k g : ℕ} (hk : 7 ≤ k)
    (hdvd : ((k : ℤ) - 6) ∣ 12 * ((g : ℤ) - 1))
    (hpos : 0 < 12 * (1 - (g : ℤ)) / (6 - (k : ℤ))) :
    ∃ M : RibbonGraph.{0}, M.IsConnected ∧ M.IsTriangulation ∧
      (∀ v : M.Vertex, M.vertexDegree v = k) ∧ M.genus = g := by
  obtain ⟨Vz, hVz⟩ := hdvd
  have hVz_eq : 12 * (1 - (g : ℤ)) / (6 - (k : ℤ)) = Vz := by
    rw [show 12 * (1 - (g : ℤ)) = (6 - (k : ℤ)) * Vz by linarith]
    exact Int.mul_ediv_cancel_left Vz (by omega)
  have hVz_pos : 0 < Vz := hVz_eq ▸ hpos
  let V : ℕ := Vz.toNat
  have hV_pos : 1 ≤ V := by omega
  have hrel : (V : ℤ) * ((k : ℤ) - 6) = 12 * ((g : ℤ) - 1) := by
    have : (V : ℤ) = Vz := Int.toNat_of_nonneg hVz_pos.le
    rw [this]; linarith
  have hg2 : 2 ≤ g := by nlinarith
  have hrelN : V * (k - 6) = 12 * (g - 1) := by
    zify [show 6 ≤ k by omega, show 1 ≤ g by omega]; exact hrel
  let d := Nat.gcd 12 (k - 6); let V₀ := 12 / d; let u := (k - 6) / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd12 : d ∣ 12 := Nat.gcd_dvd_left _ _
  have hdk : d ∣ k - 6 := Nat.gcd_dvd_right _ _
  have h12_eq : V₀ * d = 12 := Nat.div_mul_cancel hd12
  have hk_eq : u * d = k - 6 := Nat.div_mul_cancel hdk
  have hu_pos : 1 ≤ u :=
    Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at hk_eq; omega
  have hcop : Nat.Coprime V₀ u := Nat.coprime_div_gcd_div_gcd hd_pos
  have hdvdV : V₀ ∣ V := by
    apply hcop.dvd_of_dvd_mul_right; refine ⟨g - 1, ?_⟩
    have hmul : V * (u * d) = (V₀ * d) * (g - 1) := by rw [hk_eq, h12_eq, hrelN]
    nlinarith
  let q := V / V₀
  have hV₀_pos : 0 < V₀ :=
    Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at h12_eq; omega
  have hqV₀ : q * V₀ = V := Nat.div_mul_cancel hdvdV
  have hq_pos : 0 < q :=
    Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at hqV₀; omega
  have hd_le : d ≤ 12 := Nat.le_of_dvd (by decide) hd12
  have hcases : ∃ M : RibbonGraph.{0}, M.IsConnected ∧ M.IsTriangulation ∧
      M.vertexCount = V ∧ (∀ v : M.Vertex, M.vertexDegree v = k) := by
    interval_cases d <;> norm_num [Nat.dvd_iff_mod_eq_zero] at hd12
    · have hV0 : V₀ = 12 := by omega
      have huo := mod_two_eq_one_of_coprime_even (by decide) (hV0 ▸ hcop)
      obtain ⟨r, hr⟩ : ∃ r, k = 7 + 2 * r := ⟨(u - 1) / 2, by omega⟩
      obtain ⟨C, hc, ht, hVc, hdegc⟩ := family6_exists r q hq_pos
      exact ⟨C, hc, ht, by rw [hVc, ← hV0, hqV₀], fun v ↦ (hdegc v).trans hr.symm⟩
    · have hV0 : V₀ = 6 := by omega
      obtain ⟨C, hc, ht, hVc, hdegc⟩ := family5_exists u q hu_pos hq_pos
      exact ⟨C, hc, ht, by rw [hVc, ← hV0, hqV₀], fun v ↦ (hdegc v).trans (by omega)⟩
    · have hV0 : V₀ = 4 := by omega
      have huo := mod_two_eq_one_of_coprime_even (by decide) (hV0 ▸ hcop)
      obtain ⟨r, hr⟩ : ∃ r, k = 6 * r + 9 := ⟨(u - 1) / 2, by omega⟩
      obtain ⟨C, hc, ht, hVc, hdegc⟩ := family4_exists r q hq_pos
      exact ⟨C, hc, ht, by rw [hVc, ← hV0, hqV₀], fun v ↦ (hdegc v).trans hr.symm⟩
    · have hV0 : V₀ = 3 := by omega
      obtain ⟨C, hc, ht, hVc, hdegc⟩ := family3_exists u q hu_pos hq_pos
      exact ⟨C, hc, ht, by rw [hVc, ← hV0, hqV₀], fun v ↦ (hdegc v).trans (by omega)⟩
    · have hV0 : V₀ = 2 := by omega
      have huo := mod_two_eq_one_of_coprime_even (by decide) (hV0 ▸ hcop)
      obtain ⟨t, ht_eq⟩ : ∃ t, 1 ≤ t ∧ k = 12 * t := ⟨(u + 1) / 2, by omega, by omega⟩
      obtain ⟨C, hc, ht, hVc, hdegc⟩ := family2_exists t q ht_eq.1 hq_pos
      exact ⟨C, hc, ht, by rw [hVc, ← hV0, hqV₀], fun v ↦ (hdegc v).trans ht_eq.2.symm⟩
    · have hV0 : V₀ = 1 := by omega
      obtain ⟨C, hc, ht, hVc, hdegc⟩ := family1_exists u q hu_pos hq_pos
      exact ⟨C, hc, ht, by rw [hVc, ← hV0, hqV₀], fun v ↦ (hdegc v).trans (by omega)⟩
  obtain ⟨M, hc, ht, hVM, hdegM⟩ := hcases
  exact ⟨M, hc, ht, hdegM, genus_eq_of_regular_triangulation hc ht hVM hdegM hrel⟩

/-- **Existence theorem for regular ribbon-graph triangulations**: for every integer pair `(k, g)`
satisfying `2 ≤ k` and either `(k = 6 ∧ g = 1)` or `k ≠ 6`, `(k - 6) ∣ 12 * (g - 1)`, and
`0 < 12 * (1 - g) / (6 - k)`, there exists a connected `k`-regular ribbon-graph triangulation `M`
of genus `g`. -/
theorem exists_regular_ribbonGraph_of_genus {k g : ℕ}
    (hcond : 2 ≤ k ∧ ((k = 6 ∧ g = 1) ∨
      (k ≠ 6 ∧ ((k : ℤ) - 6) ∣ 12 * ((g : ℤ) - 1) ∧
        0 < 12 * (1 - (g : ℤ)) / (6 - (k : ℤ))))) :
    ∃ M : RibbonGraph.{0}, M.IsConnected ∧ M.IsTriangulation ∧
      (∀ v : M.Vertex, M.vertexDegree v = k) ∧ M.genus = g := by
  rcases hcond with ⟨hk2, ⟨rfl, rfl⟩ | ⟨hk6, hdvd, hpos⟩⟩
  · exact ⟨torusTriangulation1, isConnected_torusTriangulation1,
      isTriangulation_torusTriangulation1, vertexDegree_torusTriangulation1,
      genus_eq_of_regular_triangulation isConnected_torusTriangulation1
        isTriangulation_torusTriangulation1 vertexCount_torusTriangulation1
        vertexDegree_torusTriangulation1 (by norm_num)⟩
  · by_cases hk7 : 7 ≤ k
    · exact exists_regular_ribbonGraph_of_seven_le hk7 hdvd hpos
    · have hg0 : g = 0 := by
        by_contra hgne
        have hdiv := Int.emod_add_mul_ediv (12 * (1 - (g : ℤ))) (6 - (k : ℤ))
        have hmod := Int.emod_nonneg (12 * (1 - (g : ℤ))) (by omega : (6 - (k : ℤ)) ≠ 0)
        have hgk : (1 : ℤ) ≤ g := by omega
        have hkk : (k : ℤ) ≤ 5 := by omega
        nlinarith
      subst hg0
      have hk_range : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk_range with rfl | rfl | rfl | rfl
      · obtain ⟨ht, hdeg, hg⟩ := triangleSphereMap_regular_triangulation
        exact ⟨triangleSphereMap, isConnected_triangleSphereMap, ht, hdeg, hg⟩
      · obtain ⟨hc, ht, _, hdeg, hg⟩ := tetraMap_regular_triangulation
        exact ⟨tetraMap, hc, ht, hdeg, hg⟩
      · obtain ⟨hc, ht, _, hdeg, hg⟩ := octMap_regular_triangulation
        exact ⟨octMap, hc, ht, hdeg, hg⟩
      · obtain ⟨hc, ht, _, hdeg, hg⟩ := icoMap_regular_triangulation
        exact ⟨icoMap, hc, ht, hdeg, hg⟩

/-- **Existence theorem for regular closed orientable surface triangulations**: for every
admissible `(k, g)` pair, `PaperLib.RibbonGraph.toSurfaceModel` yields a closed orientable
polygonal surface model whose faces are triangles, whose vertices all have degree `k`, and whose
genus is `g`. -/
theorem exists_regular_surfaceModel_of_genus {k g : ℕ}
    (hcond : 2 ≤ k ∧ ((k = 6 ∧ g = 1) ∨
      (k ≠ 6 ∧ ((k : ℤ) - 6) ∣ 12 * ((g : ℤ) - 1) ∧
        0 < 12 * (1 - (g : ℤ)) / (6 - (k : ℤ))))) :
    ∃ S : TauCeti.SurfaceModel.{0, 0, 0},
      S.IsClosed ∧ S.IsOrientable ∧ (∀ f : S.Face, S.sides f = 3) ∧
      (∀ v : S.graph.V, S.graph.vertexDegree v = k) ∧ S.genus = g := by
  obtain ⟨M, hc, ht, hreg, hg⟩ := exists_regular_ribbonGraph_of_genus hcond
  refine ⟨M.toSurfaceModel hc, M.isClosed_toSurfaceModel hc, M.isOrientable_toSurfaceModel hc,
    fun f ↦ (M.sides_toSurfaceModel hc f).trans ((M.isTriangulation_iff.mp ht) f),
    fun v ↦ (M.toSerreGraph_vertexDegree_eq v).trans (hreg v),
    (M.genus_toSurfaceModel hc).trans hg⟩

end Classification

end PaperLib.RibbonGraph

namespace TauCeti.SurfaceModel

/-- **Complete classification of closed orientable regular triangulations**: there exists a closed
orientable polygonal surface model whose faces are all triangles and whose vertices all have degree
`k` of genus `g` if and only if `2 ≤ k` and either `k = 6, g = 1` or `k ≠ 6`,
`(k - 6) ∣ 12 * (g - 1)`, and `0 < 12 * (1 - g) / (6 - k)`. -/
theorem exists_regular_surfaceModel_iff (k g : ℕ) :
    (∃ S : SurfaceModel.{0, 0, 0},
        S.IsClosed ∧ S.IsOrientable ∧ (∀ f : S.Face, S.sides f = 3) ∧
        (∀ v : S.graph.V, S.graph.vertexDegree v = k) ∧ S.genus = g) ↔
      2 ≤ k ∧ ((k = 6 ∧ g = 1) ∨
        (k ≠ 6 ∧ ((k : ℤ) - 6) ∣ 12 * ((g : ℤ) - 1) ∧
          0 < 12 * (1 - (g : ℤ)) / (6 - (k : ℤ)))) :=
  ⟨fun ⟨_, hS, ho, htri, hreg, hg⟩ ↦
      hg ▸ hS.regular_triangulation_genus_relation ho htri hreg,
    fun h ↦ PaperLib.RibbonGraph.exists_regular_surfaceModel_of_genus h⟩

end TauCeti.SurfaceModel
