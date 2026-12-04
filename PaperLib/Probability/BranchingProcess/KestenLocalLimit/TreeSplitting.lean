module

public import PaperLib.Probability.BranchingProcess.KestenLocalLimit.ProgenySeries
public import PaperLib.Probability.BranchingProcess.KestenLocalLimit.SubexponentialConvolution

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Depth-$R$ Tree-Splitting Identity for Multitype BGW Trees

Exact branching-property decomposition expressing the probability that a multitype
Bienaymé–Galton–Watson tree has finite weighted progeny $q$ and depth-$R$ truncation $F$ as the
product of the interior offspring probability weights of $F$ and the iterated discrete convolution
of the weighted progeny distributions rooted at the depth-$R$ frontier vertices of $F$.

## Main declarations

- `PaperLib.natConv_comm`, `PaperLib.natConv_assoc`, `PaperLib.listNatConv_append`,
  `PaperLib.listNatConv_perm`: commutativity, associativity, append, and permutation invariance of
  discrete convolutions on $\mathbb{N}$.
- `PaperLib.treeInteriorCost`, `PaperLib.treeInteriorWeight`, `PaperLib.treeFrontierTypes`:
  interior weighted cost, interior offspring probability product, and depth-$R$ frontier type list
  of a finite multitype tree.
- `PaperLib.multitypeBGWMeasure_truncTree_eq_listNatConv`: exact depth-$R$ tree-splitting identity
  for `multitypeBGWMeasure`.
- `PaperLib.pos_weightedProgenyProb_of_treeSplitting`: positivity of the total weighted progeny
  probability at the interior cost plus frontier shifts whenever the interior weight is positive.

## Source correspondence

- Stephenson (2018), *Local convergence of large critical multi-type Galton–Watson trees and
  applications to random maps*, J. Theor. Probab. 31 (2018), 159–205, Section 3.1:
  `PaperLib.multitypeBGWMeasure_truncTree_eq_listNatConv`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace PaperLib

/-! ### 1. Algebraic properties of `natConv` and `listNatConv` -/

section ConvAlgebra

theorem natConv_comm (p q : ℕ → ℝ) : natConv p q = natConv q p := by
  ext n
  simp only [natConv_def]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := Nat.sub_sub_self hk_le
  rw [hsub, hsub2, mul_comm]

theorem natConv_dirac_right (p : ℕ → ℝ) :
    natConv p (fun n ↦ if n = 0 then 1 else 0) = p := by
  ext n
  simp only [natConv_def, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single n (fun k hk hne ↦ by
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have : n - k ≠ 0 := by omega
      simp [this])
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h)]
  simp

theorem natConv_dirac_left (p : ℕ → ℝ) :
    natConv (fun n ↦ if n = 0 then 1 else 0) p = p := by
  rw [natConv_comm, natConv_dirac_right]

theorem natConv_assoc (p q r : ℕ → ℝ) :
    natConv (natConv p q) r = natConv p (natConv q r) := by
  ext n
  simp only [natConv_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨k₁, j₁⟩ hx₁ ⟨k₂, j₂⟩ hx₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    obtain ⟨rfl, hsub⟩ := heq
    have hk : k₁ = k₂ := by omega
    subst hk; rfl
  · rintro ⟨a, b⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    refine ⟨⟨a + b, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp
  · rintro ⟨k, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    have hsub : n - j - (k - j) = n - k := by omega
    rw [hsub, mul_assoc]

theorem listNatConv_append {ι : Type*} (p : ι → ℕ → ℝ) (L₁ L₂ : List ι) :
    listNatConv p (L₁ ++ L₂) = natConv (listNatConv p L₁) (listNatConv p L₂) := by
  induction L₁ with
  | nil =>
    have hnil : listNatConv p [] = fun n ↦ if n = 0 then 1 else 0 := funext (listNatConv_nil p)
    rw [List.nil_append, hnil, natConv_dirac_left]
  | cons i tl ih =>
    rw [List.cons_append, listNatConv_cons, listNatConv_cons, ih, natConv_assoc]

theorem listNatConv_perm {ι : Type*} (p : ι → ℕ → ℝ) {L₁ L₂ : List ι} (h : L₁.Perm L₂) :
    listNatConv p L₁ = listNatConv p L₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [listNatConv_cons, ih]
  | swap x y l =>
    simp only [listNatConv_cons, ← natConv_assoc]
    rw [natConv_comm (p y) (p x)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem listNatConv_nonneg {ι : Type*} {p : ι → ℕ → ℝ} (hp : ∀ i n, 0 ≤ p i n)
    (L : List ι) (n : ℕ) : 0 ≤ listNatConv p L n := by
  induction L generalizing n with
  | nil => rw [listNatConv_nil]; split_ifs <;> norm_num
  | cons i tl ih =>
    rw [listNatConv_cons]
    exact natConv_nonneg (hp i) ih n

theorem listNatConv_pos_of_pos {ι : Type*} {p : ι → ℕ → ℝ} (hp_nn : ∀ i n, 0 ≤ p i n)
    {b : ι → ℕ} (hb : ∀ i, 0 < p i (b i)) (L : List ι) :
    0 < listNatConv p L (L.map b).sum := by
  induction L with
  | nil => simp [listNatConv_nil]
  | cons i tl ih =>
    simp only [listNatConv_cons, List.map_cons, List.sum_cons, natConv_def]
    have hmem : b i ∈ Finset.range (b i + (tl.map b).sum + 1) :=
      Finset.mem_range.mpr (by omega)
    have hterm : 0 < p i (b i) * listNatConv p tl (b i + (tl.map b).sum - b i) := by
      rw [Nat.add_sub_cancel_left]
      exact mul_pos (hb i) ih
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (hp_nn i k) (listNatConv_nonneg hp_nn tl _)) hmem)

private def finConv : ∀ {m : ℕ}, (Fin m → ℕ → ℝ) → ℕ → ℝ
  | 0, _ => fun n ↦ if n = 0 then 1 else 0
  | _ + 1, f => natConv (f 0) (finConv (fun k ↦ f k.succ))

private lemma finConv_nonneg {m : ℕ} {f : Fin m → ℕ → ℝ} (hf : ∀ k n, 0 ≤ f k n) (n : ℕ) :
    0 ≤ finConv f n := by
  induction m generalizing n with
  | zero => simp only [finConv]; split_ifs <;> norm_num
  | succ m ih => exact natConv_nonneg (hf 0) (ih fun k ↦ hf k.succ) n

private lemma finConv_listNatConv {ι : Type*} (p : ι → ℕ → ℝ) {m : ℕ} (Ls : Fin m → List ι) :
    finConv (fun k : Fin m ↦ listNatConv p (Ls k)) = listNatConv p (List.ofFn Ls).flatten := by
  induction m with
  | zero =>
    ext n
    simp [finConv, listNatConv_nil]
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, listNatConv_append]
    simp only [finConv, ih]

private lemma tsum_fin_prod_ennreal {m : ℕ} {f : Fin m → ℕ → ℝ} (hf : ∀ k n, 0 ≤ f k n) (s : ℕ) :
    (∑' d : Fin m → ℕ,
      if ∑ k : Fin m, d k = s then ∏ k : Fin m, ENNReal.ofReal (f k (d k)) else 0) =
    ENNReal.ofReal (finConv f s) := by
  induction m generalizing s with
  | zero =>
    rw [tsum_fintype, Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, finConv]
    by_cases hs : s = 0
    · subst hs; simp
    · have hs' : (0 : ℕ) ≠ s := Ne.symm hs
      simp [hs, hs']
  | succ m ih =>
    let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    rw [← e.tsum_eq, tsum_prod']
    have hinner : ∀ a : ℕ,
        (∑' d : Fin m → ℕ,
          if ∑ k : Fin (m + 1), e (a, d) k = s
          then ∏ k : Fin (m + 1), ENNReal.ofReal (f k (e (a, d) k)) else 0) =
        if a ≤ s then
          ENNReal.ofReal (f 0 a) * ENNReal.ofReal (finConv (fun k ↦ f k.succ) (s - a))
        else 0 := fun a ↦ by
      by_cases ha : a ≤ s
      · simp only [ha, ↓reduceIte]
        rw [← ih (fun k ↦ hf k.succ) (s - a), ← ENNReal.tsum_mul_left]
        refine tsum_congr fun d ↦ ?_
        have hsum : (∑ k : Fin (m + 1), e (a, d) k = s) ↔ (∑ k : Fin m, d k = s - a) := by
          simp only [e, Fin.sum_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
          omega
        have hprod : ∏ k : Fin (m + 1), ENNReal.ofReal (f k (e (a, d) k)) =
            ENNReal.ofReal (f 0 a) * ∏ k : Fin m, ENNReal.ofReal (f k.succ (d k)) := by
          simp [e, Fin.prod_univ_succ]
        by_cases hd : ∑ k : Fin m, d k = s - a
        · simp [hsum.mpr hd, hd, hprod]
        · have hd' : ∑ k : Fin (m + 1), e (a, d) k ≠ s := fun h ↦ hd (hsum.mp h)
          simp [hd, hd']
      · simp only [ha, ↓reduceIte]
        refine tsum_eq_zero_iff.mpr fun d ↦ ?_
        have hne : ∑ k : Fin (m + 1), e (a, d) k ≠ s := by
          simp only [e, Fin.sum_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
          omega
        simp [hne]
    simp_rw [hinner]
    rw [tsum_eq_sum (s := Finset.range (s + 1)) fun a ha ↦ by
      have hgt : ¬ a ≤ s := by simpa [Finset.mem_range] using ha
      simp [hgt]]
    simp only [finConv, natConv_def, ENNReal.ofReal_sum_of_nonneg fun a _ ↦
      mul_nonneg (hf 0 a) (finConv_nonneg (fun k ↦ hf k.succ) _)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hle : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp only [hle, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (hf 0 a)]

private lemma tsum_pi_prod_ennreal {α : Type*} {m : ℕ} (g : Fin m → α → ℝ≥0∞) :
    (∑' x : Fin m → α, ∏ k : Fin m, g k (x k)) = ∏ k : Fin m, ∑' y : α, g k y := by
  induction m with
  | zero => rw [tsum_fintype, Fintype.sum_unique]; simp
  | succ m ih =>
    let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) := Fin.consEquiv (fun _ ↦ α)
    rw [← e.tsum_eq, tsum_prod', Fin.prod_univ_succ, ← ih (fun k ↦ g k.succ)]
    simp_rw [show ∀ (y : α) (rest : Fin m → α),
        (∏ k : Fin (m + 1), g k (e (y, rest) k)) = g 0 y * ∏ k : Fin m, g k.succ (rest k) from
      fun y rest ↦ by simp [e, Fin.prod_univ_succ],
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

end ConvAlgebra

/-! ### 2. Interior cost, interior weight, frontier types, and root-child decomposition -/

section TreeDecomp

/-- Total weighted cost of all vertices of `F` at depth strictly less than `R`. -/
def treeInteriorCost {ι : Type*} (R : ℕ) (γ : ι → ℕ) (F : FiniteMultitypeTree ι) : ℕ :=
  ∑ v ∈ F.vertices.attach.filter (fun v ↦ v.1.length < R), γ (F.vertexType v.1 v.2)

/-- Product of offspring probabilities over all vertices of `F` at depth strictly less than `R`. -/
noncomputable def treeInteriorWeight {ι : Type*} (R : ℕ) (ζ : ι → PMF (List ι))
    (F : FiniteMultitypeTree ι) : ℝ :=
  ∏ v ∈ F.vertices.attach.filter (fun v ↦ v.1.length < R),
    (ζ (F.vertexType v.1 v.2) (F.childrenTypes v.1)).toReal

theorem treeInteriorWeight_def {ι : Type*} (R : ℕ) (ζ : ι → PMF (List ι))
    (F : FiniteMultitypeTree ι) :
    treeInteriorWeight R ζ F =
      ∏ v ∈ F.vertices.attach.filter (fun v ↦ v.1.length < R),
        (ζ (F.vertexType v.1 v.2) (F.childrenTypes v.1)).toReal := by rfl

/-- Ordered list of types of all vertices of `F` at exact depth `R`. -/
noncomputable def treeFrontierTypes {ι : Type*} (R : ℕ) (F : FiniteMultitypeTree ι) : List ι :=
  (F.vertices.attach.filter (fun u ↦ u.1.length = R)).toList.map (fun u ↦ F.vertexType u.1 u.2)

theorem treeInteriorWeight_nonneg {ι : Type*} (R : ℕ) (ζ : ι → PMF (List ι))
    (F : FiniteMultitypeTree ι) : 0 ≤ treeInteriorWeight R ζ F :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

@[simp]
theorem treeInteriorCost_zero {ι : Type*} (γ : ι → ℕ) (F : FiniteMultitypeTree ι) :
    treeInteriorCost 0 γ F = 0 := by
  simp [treeInteriorCost]

@[simp]
theorem treeInteriorWeight_zero {ι : Type*} (ζ : ι → PMF (List ι))
    (F : FiniteMultitypeTree ι) : treeInteriorWeight 0 ζ F = 1 := by
  simp [treeInteriorWeight]

theorem sum_map_treeFrontierTypes {ι : Type*} (R : ℕ) (F : FiniteMultitypeTree ι) (f : ι → ℝ) :
    ((treeFrontierTypes R F).map f).sum =
      ∑ u ∈ F.vertices.attach.filter (fun u ↦ u.1.length = R), f (F.vertexType u.1 u.2) := by
  simp only [treeFrontierTypes, List.map_map, Function.comp_def, Finset.sum_map_toList]

theorem treeFrontierTypes_eq_nil_iff {ι : Type*} (R : ℕ) (F : FiniteMultitypeTree ι) :
    treeFrontierTypes R F = [] ↔ F.vertices.attach.filter (fun u ↦ u.1.length = R) = ∅ := by
  simp [treeFrontierTypes]

private def rootSubtree {ι : Type*} (F : FiniteMultitypeTree ι) (k : Fin (F.outdegree [])) :
    FiniteMultitypeTree ι where
  vertices := (F.vertices.filter fun u ↦ u.head? = some k.1).image List.tail
  nil_mem := Finset.mem_image.mpr
    ⟨[k.1], Finset.mem_filter.mpr ⟨(F.singleton_mem_vertices_iff k.1).mpr k.2, rfl⟩, rfl⟩
  prefix_mem {u v} huv hv := by
    rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨hwV, hwh⟩
    cases w with
    | nil => simp at hwh
    | cons m w' =>
      simp only [List.head?_cons, Option.some.injEq] at hwh; subst hwh
      simp only [List.tail_cons] at huv
      rcases huv with ⟨z, rfl⟩
      exact Finset.mem_image.mpr
        ⟨k.1 :: u, Finset.mem_filter.mpr ⟨F.prefix_mem ⟨z, rfl⟩ hwV, rfl⟩, rfl⟩
  exists_outdegree u hu := by
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨hwV, hwh⟩
    cases w with
    | nil => simp at hwh
    | cons c w' =>
      simp only [List.head?_cons, Option.some.injEq] at hwh; subst hwh
      simp only [List.tail_cons]
      refine ⟨F.outdegree (k.1 :: w'), fun m ↦ ?_⟩
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨hvV, hvh⟩, hvtail⟩
        cases v with
        | nil => simp at hvh
        | cons c' v' =>
          simp only [List.head?_cons, Option.some.injEq] at hvh; subst hvh
          simp only [List.tail_cons] at hvtail; subst hvtail
          exact (F.snoc_mem_vertices_iff (k.1 :: w') m).mp (by simpa using hvV)
      · intro hm
        exact ⟨k.1 :: (w' ++ [m]),
          ⟨(F.snoc_mem_vertices_iff (k.1 :: w') m).mpr hm, rfl⟩, rfl⟩
  label u := F.label (k.1 :: u)
  label_isSome_iff u := by
    rw [F.label_isSome_iff (k.1 :: u)]
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · intro h; exact ⟨k.1 :: u, ⟨h, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨hwV, hwh⟩, rfl⟩
      cases w with
      | nil => simp at hwh
      | cons m w' =>
        simp only [List.head?_cons, Option.some.injEq] at hwh; subst hwh
        exact hwV

private def rootSubtreeList {ι : Type*} (F : FiniteMultitypeTree ι) :
    List (FiniteMultitypeTree ι) :=
  List.ofFn (rootSubtree F)

private lemma ofRootChildren_rootSubtreeList {ι : Type*} (F : FiniteMultitypeTree ι) :
    FiniteMultitypeTree.ofRootChildren F.rootType (rootSubtreeList F) = F := by
  apply FiniteMultitypeTree.ext; intro u
  cases u with
  | nil => simp
  | cons k rest =>
    rw [FiniteMultitypeTree.label_ofRootChildren_cons]
    by_cases hk : k < F.outdegree []
    · have hk' : k < (rootSubtreeList F).length := by simpa [rootSubtreeList] using hk
      rw [List.getElem?_eq_getElem hk']
      simp [rootSubtreeList, rootSubtree]
    · have hk' : (rootSubtreeList F).length ≤ k := by
        simpa [rootSubtreeList] using Nat.le_of_not_lt hk
      rw [List.getElem?_eq_none hk', Option.bind_none, eq_comm, F.label_eq_none_iff]
      intro hm
      exact hk ((F.singleton_mem_vertices_iff k).mp (F.prefix_mem ⟨rest, rfl⟩ hm))

private lemma depth_subtrees_le_of_depth_le_succ {ι : Type*} {R : ℕ}
    {i : ι} {subF : List (FiniteMultitypeTree ι)}
    (hdepth : (FiniteMultitypeTree.ofRootChildren i subF).depth ≤ R + 1)
    (k : Fin subF.length) : (subF[k.1]).depth ≤ R := by
  rw [FiniteMultitypeTree.depth_def]
  refine Finset.sup_le fun u hu ↦ ?_
  have hmem : k.1 :: u ∈ (FiniteMultitypeTree.ofRootChildren i subF).vertices :=
    (FiniteMultitypeTree.cons_mem_vertices_ofRootChildren i subF k.1 u).mpr ⟨k.2, hu⟩
  have hle := (FiniteMultitypeTree.ofRootChildren i subF).length_le_depth hmem
  simp only [List.length_cons] at hle
  omega

private lemma truncTree_succ_eq_ofRootChildren_iff {ι : Type*} (R : ℕ) (i : ι)
    (subF : List (FiniteMultitypeTree ι)) (G : FiniteMultitypeTree ι) :
    truncTree (R + 1) G.toMultitypePlaneTree = FiniteMultitypeTree.ofRootChildren i subF ↔
      G.rootType = i ∧
      ∃ hlen : G.outdegree [] = subF.length,
        ∀ k : Fin subF.length,
          truncTree R (rootSubtree G ⟨k.1, hlen.symm ▸ k.2⟩).toMultitypePlaneTree = subF[k.1] := by
  let F := FiniteMultitypeTree.ofRootChildren i subF
  constructor
  · intro h
    have hroot : G.rootType = i := by
      have := congrArg FiniteMultitypeTree.rootType h
      simpa [F] using this
    have hlen : G.outdegree [] = subF.length := by
      have hout : (truncTree (R + 1) G.toMultitypePlaneTree).outdegree [] = G.outdegree [] := by
        rw [FiniteMultitypeTree.outdegree_eq_iff]; intro m
        rw [List.nil_append, mem_vertices_truncTree_iff,
          FiniteMultitypeTree.vertices_toMultitypePlaneTree, Finset.mem_coe,
          G.singleton_mem_vertices_iff m]
        simp
      have hFout : F.outdegree [] = subF.length :=
        FiniteMultitypeTree.outdegree_ofRootChildren_nil i subF
      rw [← hout, h, hFout]
    refine ⟨hroot, hlen, fun k ↦ ?_⟩
    apply FiniteMultitypeTree.ext; intro u
    have hlu := congrArg (fun T : FiniteMultitypeTree ι ↦ T.label (k.1 :: u)) h
    simp only [label_truncTree, FiniteMultitypeTree.label_toMultitypePlaneTree, List.length_cons,
      Nat.add_le_add_iff_right, FiniteMultitypeTree.label_ofRootChildren_cons,
      List.getElem?_eq_getElem k.2, Option.bind_some] at hlu
    simpa [rootSubtree] using hlu
  · rintro ⟨hroot, hlen, hsub⟩
    apply FiniteMultitypeTree.ext; intro u
    cases u with
    | nil =>
      simp [hroot]
    | cons k rest =>
      simp only [label_truncTree, FiniteMultitypeTree.label_toMultitypePlaneTree, List.length_cons,
        Nat.add_le_add_iff_right, FiniteMultitypeTree.label_ofRootChildren_cons]
      by_cases hk : k < subF.length
      · rw [List.getElem?_eq_getElem hk, Option.bind_some]
        have := congrArg (fun T : FiniteMultitypeTree ι ↦ T.label rest) (hsub ⟨k, hk⟩)
        simpa [rootSubtree] using this
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.bind_none]
        split_ifs with hle
        · rw [G.label_eq_none_iff]; intro hm
          have h1 : k < G.outdegree [] :=
            (G.singleton_mem_vertices_iff k).mp (G.prefix_mem ⟨rest, rfl⟩ hm)
          omega
        · rfl

private lemma finiteTreeWeightCost_ofRootChildren {ι : Type*} [Fintype ι]
    (γ : ι → ℕ) (i : ι) (L : List (FiniteMultitypeTree ι)) :
    finiteTreeWeightCost γ (FiniteMultitypeTree.ofRootChildren i L) =
      γ i + (L.map (finiteTreeWeightCost γ)).sum := by
  classical
  simp only [finiteTreeWeightCost_def, FiniteMultitypeTree.typeCount_ofRootChildren, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · trans ∑ l : ι, if i = l then γ l else 0
    · exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
    · simp
  · induction L with
    | nil => simp
    | cons S rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
      rw [finiteTreeWeightCost_def]

private lemma vertexType_ofRootChildren_cons {ι : Type*} (i : ι)
    (subF : List (FiniteMultitypeTree ι)) {k : ℕ} (hk : k < subF.length) {u : List ℕ}
    (hu : u ∈ (subF[k]).vertices)
    (hku : k :: u ∈ (FiniteMultitypeTree.ofRootChildren i subF).vertices) :
    (FiniteMultitypeTree.ofRootChildren i subF).vertexType (k :: u) hku =
      (subF[k]).vertexType u hu := by
  apply Option.some.inj
  rw [← (FiniteMultitypeTree.ofRootChildren i subF).label_eq_some_vertexType hku,
    ← (subF[k]).label_eq_some_vertexType hu, FiniteMultitypeTree.label_ofRootChildren_cons,
    List.getElem?_eq_getElem hk, Option.bind_some]

private lemma treeInteriorCost_ofRootChildren {ι : Type*} (R : ℕ) (γ : ι → ℕ) (i : ι)
    (subF : List (FiniteMultitypeTree ι)) :
    treeInteriorCost (R + 1) γ (FiniteMultitypeTree.ofRootChildren i subF) =
      γ i + ∑ k : Fin subF.length, treeInteriorCost R γ (subF[k.1]) := by
  let F := FiniteMultitypeTree.ofRootChildren i subF
  let S_F := F.vertices.attach.filter (fun v ↦ v.1.length < R + 1)
  let S_k : ∀ k : Fin subF.length, Finset {u // u ∈ (subF[k.1]).vertices} := fun k ↦
    (subF[k.1]).vertices.attach.filter (fun v ↦ v.1.length < R)
  have hnil : ⟨[], F.nil_mem⟩ ∈ S_F := by simp [S_F]
  rw [treeInteriorCost, ← Finset.add_sum_erase _ _ hnil]
  have hroot : F.vertexType [] F.nil_mem = i := by simp [F]
  rw [hroot]
  congr 1
  symm
  rw [show (∑ k : Fin subF.length, treeInteriorCost R γ (subF[k.1])) =
      ∑ p ∈ (Finset.univ : Finset (Fin subF.length)).sigma S_k,
        γ ((subF[p.1.1]).vertexType p.2.1 p.2.2) from by
    rw [Finset.sum_sigma]; rfl]
  refine Finset.sum_bij (fun p _ ↦
      ⟨p.1.1 :: p.2.1, (FiniteMultitypeTree.cons_mem_vertices_ofRootChildren i subF p.1.1 p.2.1).mpr
        ⟨p.1.2, p.2.2⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, ⟨u, hu⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, S_k, Finset.mem_filter,
      Finset.mem_attach] at hp
    simp only [Finset.mem_erase, ne_eq, Subtype.mk.injEq, List.cons_ne_nil, not_false_eq_true,
      S_F, Finset.mem_filter, Finset.mem_attach, List.length_cons, Nat.add_lt_add_iff_right,
      true_and, hp]
  · rintro ⟨k₁, ⟨u₁, hu₁⟩⟩ _ ⟨k₂, ⟨u₂, hu₂⟩⟩ _ heq
    simp only [Subtype.mk.injEq, List.cons.injEq] at heq
    obtain ⟨hk, hu⟩ := heq
    have hk' : k₁ = k₂ := Fin.ext hk
    subst hk'; subst hu; rfl
  · rintro ⟨v, hv⟩ hvm
    simp only [Finset.mem_erase, ne_eq, Subtype.mk.injEq, S_F, Finset.mem_filter,
      Finset.mem_attach, true_and] at hvm
    cases v with
    | nil => exact absurd rfl hvm.1
    | cons k rest =>
      have hk_mem := (FiniteMultitypeTree.cons_mem_vertices_ofRootChildren i subF k rest).mp hv
      refine ⟨⟨⟨k, hk_mem.1⟩, ⟨rest, hk_mem.2⟩⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, S_k, Finset.mem_filter,
        Finset.mem_attach, List.length_cons, Nat.add_lt_add_iff_right] at hvm ⊢
      exact hvm.2
  · rintro ⟨k, ⟨u, hu⟩⟩ _
    exact (congrArg γ (vertexType_ofRootChildren_cons i subF k.2 hu _)).symm

private lemma treeInteriorWeight_ofRootChildren {ι : Type*} (R : ℕ) (ζ : ι → PMF (List ι))
    (i : ι) (subF : List (FiniteMultitypeTree ι)) :
    treeInteriorWeight (R + 1) ζ (FiniteMultitypeTree.ofRootChildren i subF) =
      (ζ i (subF.map FiniteMultitypeTree.rootType)).toReal *
        ∏ k : Fin subF.length, treeInteriorWeight R ζ (subF[k.1]) := by
  let F := FiniteMultitypeTree.ofRootChildren i subF
  let S_F := F.vertices.attach.filter (fun v ↦ v.1.length < R + 1)
  let S_k : ∀ k : Fin subF.length, Finset {u // u ∈ (subF[k.1]).vertices} := fun k ↦
    (subF[k.1]).vertices.attach.filter (fun v ↦ v.1.length < R)
  have hnil : ⟨[], F.nil_mem⟩ ∈ S_F := by simp [S_F]
  rw [treeInteriorWeight, ← Finset.mul_prod_erase _ _ hnil]
  have hroot : F.vertexType [] F.nil_mem = i := by simp [F]
  have hch : F.childrenTypes [] = subF.map FiniteMultitypeTree.rootType :=
    FiniteMultitypeTree.childrenTypes_ofRootChildren_nil i subF
  rw [hroot, hch]
  congr 1
  symm
  rw [show (∏ k : Fin subF.length, treeInteriorWeight R ζ (subF[k.1])) =
      ∏ p ∈ (Finset.univ : Finset (Fin subF.length)).sigma S_k,
        (ζ ((subF[p.1.1]).vertexType p.2.1 p.2.2) ((subF[p.1.1]).childrenTypes p.2.1)).toReal from
    by rw [Finset.prod_sigma]; rfl]
  refine Finset.prod_bij (fun p _ ↦
      ⟨p.1.1 :: p.2.1, (FiniteMultitypeTree.cons_mem_vertices_ofRootChildren i subF p.1.1 p.2.1).mpr
        ⟨p.1.2, p.2.2⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, ⟨u, hu⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, S_k, Finset.mem_filter,
      Finset.mem_attach] at hp
    simp only [Finset.mem_erase, ne_eq, Subtype.mk.injEq, List.cons_ne_nil, not_false_eq_true,
      S_F, Finset.mem_filter, Finset.mem_attach, List.length_cons, Nat.add_lt_add_iff_right,
      true_and, hp]
  · rintro ⟨k₁, ⟨u₁, hu₁⟩⟩ _ ⟨k₂, ⟨u₂, hu₂⟩⟩ _ heq
    simp only [Subtype.mk.injEq, List.cons.injEq] at heq
    obtain ⟨hk, hu⟩ := heq
    have hk' : k₁ = k₂ := Fin.ext hk
    subst hk'; subst hu; rfl
  · rintro ⟨v, hv⟩ hvm
    simp only [Finset.mem_erase, ne_eq, Subtype.mk.injEq, S_F, Finset.mem_filter,
      Finset.mem_attach, true_and] at hvm
    cases v with
    | nil => exact absurd rfl hvm.1
    | cons k rest =>
      have hk_mem := (FiniteMultitypeTree.cons_mem_vertices_ofRootChildren i subF k rest).mp hv
      refine ⟨⟨⟨k, hk_mem.1⟩, ⟨rest, hk_mem.2⟩⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, S_k, Finset.mem_filter,
        Finset.mem_attach, List.length_cons, Nat.add_lt_add_iff_right] at hvm ⊢
      exact hvm.2
  · rintro ⟨k, ⟨u, hu⟩⟩ _
    rw [vertexType_ofRootChildren_cons i subF k.2 hu _,
      FiniteMultitypeTree.childrenTypes_ofRootChildren_cons i subF k.2 u]

private lemma count_map_toList {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (x : β) :
    (S.toList.map f).count x = (S.filter (fun a ↦ f a = x)).card := by
  classical
  rw [List.count_eq_countP, List.countP_map]
  have h1 : ∀ l : List α, l.Nodup →
      l.countP (fun a ↦ (f a == x)) = (l.toFinset.filter (fun a ↦ f a = x)).card := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hl
      rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert, ih hl.2]
      by_cases hax : f a = x
      · simp only [hax, beq_self_eq_true, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp [hl.1]), add_comm]
      · simp [hax, beq_false_of_ne hax]
  simpa [Finset.toList_toFinset, Function.comp_def] using h1 S.toList (Finset.nodup_toList S)

private lemma treeFrontierTypes_ofRootChildren_perm {ι : Type*} (R : ℕ) (i : ι)
    (subF : List (FiniteMultitypeTree ι)) :
    (treeFrontierTypes (R + 1) (FiniteMultitypeTree.ofRootChildren i subF)).Perm
      (List.ofFn fun k : Fin subF.length ↦ treeFrontierTypes R (subF[k.1])).flatten := by
  classical
  let F := FiniteMultitypeTree.ofRootChildren i subF
  rw [List.perm_iff_count]
  intro x
  rw [treeFrontierTypes, count_map_toList, List.count_flatten, List.map_ofFn, List.sum_ofFn]
  simp_rw [Function.comp_apply, treeFrontierTypes, count_map_toList]
  let S_F := (F.vertices.attach.filter (fun u ↦ u.1.length = R + 1)).filter
    (fun u ↦ F.vertexType u.1 u.2 = x)
  let S_k : ∀ k : Fin subF.length, Finset {u // u ∈ (subF[k.1]).vertices} := fun k ↦
    ((subF[k.1]).vertices.attach.filter (fun u ↦ u.1.length = R)).filter
      (fun u ↦ (subF[k.1]).vertexType u.1 u.2 = x)
  change S_F.card = ∑ k : Fin subF.length, (S_k k).card
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ ↦
      ⟨p.1.1 :: p.2.1, (FiniteMultitypeTree.cons_mem_vertices_ofRootChildren i subF p.1.1 p.2.1).mpr
        ⟨p.1.2, p.2.2⟩⟩) ?_ ?_ ?_
  · rintro ⟨k, ⟨u, hu⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, S_k, Finset.mem_filter,
      Finset.mem_attach] at hp
    simp only [S_F, Finset.mem_filter, Finset.mem_attach, true_and, List.length_cons,
      Nat.add_right_cancel_iff]
    exact ⟨hp.1, by rw [vertexType_ofRootChildren_cons i subF k.2 hu _]; exact hp.2⟩
  · rintro ⟨k₁, ⟨u₁, hu₁⟩⟩ _ ⟨k₂, ⟨u₂, hu₂⟩⟩ _ heq
    simp only [Subtype.mk.injEq, List.cons.injEq] at heq
    obtain ⟨hk, hu⟩ := heq
    have hk' : k₁ = k₂ := Fin.ext hk
    subst hk'; subst hu; rfl
  · rintro ⟨v, hv⟩ hvm
    simp only [S_F, Finset.mem_filter, Finset.mem_attach, true_and] at hvm
    cases v with
    | nil => simp at hvm
    | cons k rest =>
      have hk_mem := (FiniteMultitypeTree.cons_mem_vertices_ofRootChildren i subF k rest).mp hv
      refine ⟨⟨⟨k, hk_mem.1⟩, ⟨rest, hk_mem.2⟩⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, S_k, Finset.mem_filter,
        Finset.mem_attach, List.length_cons, Nat.add_right_cancel_iff] at hvm ⊢
      exact ⟨hvm.1, by
        rw [← vertexType_ofRootChildren_cons i subF hk_mem.1 hk_mem.2 hv]; exact hvm.2⟩

private lemma treeInteriorCost_le_finiteTreeWeightCost {ι : Type*} [Fintype ι]
    (γ : ι → ℕ) (R : ℕ) (F G : FiniteMultitypeTree ι)
    (htr : truncTree R G.toMultitypePlaneTree = F) :
    treeInteriorCost R γ F ≤ finiteTreeWeightCost γ G := by
  classical
  let S_sub := F.vertices.attach.filter (fun v ↦ v.1.length < R)
  have hsub_v : ∀ v ∈ S_sub, v.1 ∈ G.vertices := fun v hv ↦ by
    have h1 : v.1 ∈ (truncTree R G.toMultitypePlaneTree).vertices := htr.symm ▸ v.2
    have h2 : v.1 ∈ G.toMultitypePlaneTree.vertices :=
      ((mem_vertices_truncTree_iff R G.toMultitypePlaneTree v.1).mp h1).1
    rwa [FiniteMultitypeTree.vertices_toMultitypePlaneTree, Finset.mem_coe] at h2
  have hvt_eq : ∀ v (hv : v ∈ S_sub),
      F.vertexType v.1 v.2 = G.vertexType v.1 (hsub_v v hv) := fun v hv ↦ by
    have h1 : (truncTree R G.toMultitypePlaneTree).label v.1 = F.label v.1 :=
      congrArg (fun T ↦ T.label v.1) htr
    have hv_lt : v.1.length < R := (Finset.mem_filter.mp hv).2
    simp only [label_truncTree, FiniteMultitypeTree.label_toMultitypePlaneTree,
      hv_lt.le, ↓reduceIte] at h1
    apply Option.some.inj
    rw [← F.label_eq_some_vertexType v.2, ← G.label_eq_some_vertexType (hsub_v v hv), h1]
  have hle : treeInteriorCost R γ F ≤
      ∑ v ∈ G.vertices.attach, γ (G.vertexType v.1 v.2) := by
    calc treeInteriorCost R γ F
        = ∑ v ∈ S_sub.attach, γ (G.vertexType v.1.1 (hsub_v v.1 v.2)) := by
          rw [treeInteriorCost, ← Finset.sum_attach S_sub]
          exact Finset.sum_congr rfl fun v _ ↦ congrArg γ (hvt_eq v.1 v.2)
      _ = ∑ u ∈ S_sub.attach.image
            (fun v : {x // x ∈ S_sub} ↦ (⟨v.1.1, hsub_v v.1 v.2⟩ :
              {w // w ∈ G.vertices})), γ (G.vertexType u.1 u.2) := by
          rw [Finset.sum_image]
          rintro ⟨⟨u₁, _⟩, _⟩ _ ⟨⟨u₂, _⟩, _⟩ _ heq
          simp only [Subtype.mk.injEq] at heq
          exact Subtype.ext (Subtype.ext heq)
      _ ≤ ∑ u ∈ G.vertices.attach, γ (G.vertexType u.1 u.2) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcost_eq : finiteTreeWeightCost γ G =
      ∑ v ∈ G.vertices.attach, γ (G.vertexType v.1 v.2) := by
    rw [finiteTreeWeightCost_def]
    simp_rw [FiniteMultitypeTree.typeCount_def]
    have hpart_v : ∑ l : ι, γ l *
          (G.vertices.filter (fun u ↦ G.label u = some l)).card =
        ∑ l : ι, ∑ u ∈ G.vertices.attach.filter
          (fun u ↦ G.vertexType u.1 u.2 = l), γ (G.vertexType u.1 u.2) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hcard_eq : (G.vertices.attach.filter
          (fun u ↦ G.vertexType u.1 u.2 = l)).card =
          (G.vertices.filter (fun u ↦ G.label u = some l)).card := by
        refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
        · rintro ⟨u, hu⟩ hmem
          simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hmem ⊢
          exact ⟨hu, by rw [G.label_eq_some_vertexType hu, hmem]⟩
        · rintro ⟨u₁, _⟩ _ ⟨u₂, _⟩ _ h; exact Subtype.ext h
        · rintro u hmem
          simp only [Finset.mem_filter] at hmem
          refine ⟨⟨u, hmem.1⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_attach, true_and]
          apply Option.some.inj
          rw [← G.label_eq_some_vertexType hmem.1, hmem.2]
      rw [Finset.sum_congr rfl (fun u hu ↦ by
          rw [(Finset.mem_filter.mp hu).2]), Finset.sum_const, smul_eq_mul,
        hcard_eq, mul_comm]
    rw [hpart_v, Finset.sum_fiberwise_of_maps_to
      (s := G.vertices.attach) (t := Finset.univ)
      (g := fun u ↦ G.vertexType u.1 u.2) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hcost_eq]; exact hle

end TreeDecomp

/-! ### 3. Depth-$R$ tree-splitting identity -/

section TreeSplittingTheorem

private lemma tsum_treeWeight_truncTree_eq {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (R : ℕ) :
    ∀ (F : FiniteMultitypeTree ι), F.depth ≤ R → ∀ (q : ℕ),
      (∑' G : FiniteMultitypeTree ι,
        ({G : FiniteMultitypeTree ι |
            truncTree R G.toMultitypePlaneTree = F ∧ finiteTreeWeightCost γ G = q}).indicator
          (treeWeight ζ) G) =
      if treeInteriorCost R γ F ≤ q then
        ENNReal.ofReal (treeInteriorWeight R ζ F *
          listNatConv (weightedProgenyProb ζ γ) (treeFrontierTypes R F)
            (q - treeInteriorCost R γ F))
      else 0 := by
  classical
  induction R with
  | zero =>
    intro F hdepth q
    have hF_vert : F.vertices = {[]} := by
      ext u
      simp only [Finset.mem_singleton]
      refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ F.nil_mem⟩
      have hlen : u.length = 0 := Nat.le_zero.mp ((F.length_le_depth hu).trans hdepth)
      exact List.eq_nil_of_length_eq_zero hlen
    have hF_eq : F = FiniteMultitypeTree.singleVertex F.rootType := by
      apply FiniteMultitypeTree.ext; intro u
      cases u with
      | nil => simp
      | cons _ _ =>
        rw [FiniteMultitypeTree.label_singleVertex_cons, F.label_eq_none_iff, hF_vert]; simp
    have heq_single : F.vertices.attach.filter (fun u ↦ u.1.length = 0) = {⟨[], F.nil_mem⟩} := by
      ext ⟨u, hu⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton,
        Subtype.mk.injEq]
      exact List.length_eq_zero_iff
    have hc0 : treeInteriorCost 0 γ F = 0 := by simp [treeInteriorCost]
    have hw0 : treeInteriorWeight 0 ζ F = 1 := by simp [treeInteriorWeight]
    have hL0 : treeFrontierTypes 0 F = [F.rootType] := by
      rw [treeFrontierTypes, heq_single, Finset.toList_singleton, List.map_singleton]
      simp
    rw [hc0, hw0, hL0, Nat.sub_zero, one_mul]
    simp only [Nat.zero_le, ↓reduceIte]
    have hconv1 : listNatConv (weightedProgenyProb ζ γ) [F.rootType] q =
        weightedProgenyProb ζ γ F.rootType q := by
      have hnil : listNatConv (weightedProgenyProb ζ γ) [] = fun n ↦ if n = 0 then 1 else 0 :=
        funext (listNatConv_nil _)
      rw [listNatConv_cons, hnil, natConv_dirac_right]
    rw [hconv1, ofReal_weightedProgenyProb]
    have hset0 : {T : MultitypePlaneTree ι | T.IsFinite ∧ ∑ l : ι, γ l * T.typeCount l = q} =
        {T : MultitypePlaneTree ι | ∃ G : FiniteMultitypeTree ι, G.toMultitypePlaneTree = T ∧
          finiteTreeWeightCost γ G = q} := by
      ext T
      simp only [Set.mem_ofPred_eq, MultitypePlaneTree.isFinite_iff_exists_finiteMultitypeTree]
      constructor
      · rintro ⟨⟨G, rfl⟩, hq⟩
        exact ⟨G, rfl, by simpa [finiteTreeWeightCost_def] using hq⟩
      · rintro ⟨G, rfl, hq⟩
        exact ⟨⟨G, rfl⟩, by simpa [finiteTreeWeightCost_def] using hq⟩
    rw [hset0, multitypeBGWMeasure_setOf_finite_eq_tsum]
    refine tsum_congr fun G ↦ ?_
    have htr0 : truncTree 0 G.toMultitypePlaneTree = F ↔ G.rootType = F.rootType := by
      constructor
      · intro h
        have := congrArg FiniteMultitypeTree.rootType h
        simpa using this
      · intro h
        rw [hF_eq]
        apply FiniteMultitypeTree.ext; intro u
        cases u with
        | nil => simp [h]
        | cons _ _ => simp
    simp [Set.indicator_apply, htr0]
  | succ R ih =>
    intro F hdepth q
    let i : ι := F.rootType
    let subF : List (FiniteMultitypeTree ι) := rootSubtreeList F
    have hF_eq : F = FiniteMultitypeTree.ofRootChildren i subF :=
      (ofRootChildren_rootSubtreeList F).symm
    have hdepth' : (FiniteMultitypeTree.ofRootChildren i subF).depth ≤ R + 1 := hF_eq ▸ hdepth
    have hsub_depth : ∀ k : Fin subF.length, (subF[k.1]).depth ≤ R :=
      depth_subtrees_le_of_depth_le_succ hdepth'
    let m : ℕ := subF.length
    have htsum_sub :
        (∑' G : FiniteMultitypeTree ι,
          ({G : FiniteMultitypeTree ι |
              truncTree (R + 1) G.toMultitypePlaneTree = F ∧
              finiteTreeWeightCost γ G = q}).indicator
            (treeWeight ζ) G) =
        ∑' tup : Fin m → FiniteMultitypeTree ι,
          if (∀ k : Fin m, truncTree R (tup k).toMultitypePlaneTree = subF[k.1]) ∧
              γ i + ∑ k : Fin m, finiteTreeWeightCost γ (tup k) = q
          then ζ i (subF.map FiniteMultitypeTree.rootType) * ∏ k : Fin m, treeWeight ζ (tup k)
          else 0 := by
      let emb : (Fin m → FiniteMultitypeTree ι) → FiniteMultitypeTree ι :=
        fun tup ↦ FiniteMultitypeTree.ofRootChildren i (List.ofFn tup)
      have hemb_inj : Function.Injective emb := by
        intro tup₁ tup₂ heq
        funext k
        apply FiniteMultitypeTree.ext; intro u
        have hlu := congrArg (fun T : FiniteMultitypeTree ι ↦ T.label (k.1 :: u)) heq
        simp only [emb, FiniteMultitypeTree.label_ofRootChildren_cons,
          List.getElem?_eq_getElem (by simp [k.2] : k.1 < (List.ofFn tup₁).length),
          List.getElem?_eq_getElem (by simp [k.2] : k.1 < (List.ofFn tup₂).length),
          List.getElem_ofFn, Option.bind_some] at hlu
        exact hlu
      have hsupp : Function.support (fun G : FiniteMultitypeTree ι ↦
            ({G : FiniteMultitypeTree ι |
                truncTree (R + 1) G.toMultitypePlaneTree = F ∧
                finiteTreeWeightCost γ G = q}).indicator
              (treeWeight ζ) G) ⊆ Set.range emb := by
        intro G hG
        have hcond : truncTree (R + 1) G.toMultitypePlaneTree = F ∧
            finiteTreeWeightCost γ G = q := by
          by_contra hnc; exact hG (by simp [hnc])
        rw [hF_eq, truncTree_succ_eq_ofRootChildren_iff] at hcond
        obtain ⟨⟨hroot, hlen, _⟩, _⟩ := hcond
        refine ⟨fun k ↦ rootSubtree G ⟨k.1, hlen.symm ▸ k.2⟩, ?_⟩
        dsimp only [emb]
        have hlist : List.ofFn (fun k : Fin m ↦ rootSubtree G ⟨k.1, hlen.symm ▸ k.2⟩) =
            rootSubtreeList G := by
          refine List.ext_getElem (by simp [rootSubtreeList, m, hlen]) fun k hk₁ hk₂ ↦ ?_
          simp [rootSubtreeList]
        rw [hlist, ← hroot, ofRootChildren_rootSubtreeList]
      rw [← tsum_subtype_eq_of_support_subset hsupp, tsum_range _ hemb_inj]
      refine tsum_congr fun tup ↦ ?_
      have htr_iff : truncTree (R + 1) (emb tup).toMultitypePlaneTree = F ↔
          ∀ k : Fin m, truncTree R (tup k).toMultitypePlaneTree = subF[k.1] := by
        conv_lhs => rw [hF_eq]
        rw [truncTree_succ_eq_ofRootChildren_iff]
        have hroot : (emb tup).rootType = i := FiniteMultitypeTree.rootType_ofRootChildren i _
        have hlen : (emb tup).outdegree [] = m := by
          simp [emb, FiniteMultitypeTree.outdegree_ofRootChildren_nil]
        refine ⟨fun ⟨_, _, hsub⟩ k ↦ ?_, fun hsub ↦ ⟨hroot, hlen, fun k ↦ ?_⟩⟩
        · have hsub_k : rootSubtree (emb tup) ⟨k.1, hlen.symm ▸ k.2⟩ = tup k := by
            apply FiniteMultitypeTree.ext; intro u
            simp [rootSubtree, emb, m, k.2]
          simpa [hsub_k] using hsub k
        · have hsub_k : rootSubtree (emb tup) ⟨k.1, hlen.symm ▸ k.2⟩ = tup k := by
            apply FiniteMultitypeTree.ext; intro u
            simp [rootSubtree, emb, m, k.2]
          simpa [hsub_k] using hsub k
      have hcost : finiteTreeWeightCost γ (emb tup) =
          γ i + ∑ k : Fin m, finiteTreeWeightCost γ (tup k) := by
        simp [emb, finiteTreeWeightCost_ofRootChildren, List.map_ofFn, List.sum_ofFn]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, htr_iff, hcost]
      by_cases hcond : (∀ k : Fin m, truncTree R (tup k).toMultitypePlaneTree = subF[k.1]) ∧
          γ i + ∑ k : Fin m, finiteTreeWeightCost γ (tup k) = q
      · rw [ite_eq_left hcond, ite_eq_left hcond]
        have hch_eq : (List.ofFn tup).map FiniteMultitypeTree.rootType =
            subF.map FiniteMultitypeTree.rootType := by
          refine List.ext_getElem (by simp [m]) fun k hk₁ hk₂ ↦ ?_
          have hk : k < m := by simpa [m] using hk₂
          have hrt := congrArg FiniteMultitypeTree.rootType (hcond.1 ⟨k, hk⟩)
          simpa using hrt
        simp only [emb, treeWeight_ofRootChildren, hch_eq, List.map_ofFn, List.prod_ofFn,
          Function.comp_def]
      · rw [ite_eq_right hcond, ite_eq_right hcond]
    have hc_eq : treeInteriorCost (R + 1) γ F =
        γ i + ∑ k : Fin m, treeInteriorCost R γ (subF[k.1]) := by
      conv_lhs => rw [hF_eq]
      exact treeInteriorCost_ofRootChildren R γ i subF
    have hw_eq : treeInteriorWeight (R + 1) ζ F =
        (ζ i (subF.map FiniteMultitypeTree.rootType)).toReal *
          ∏ k : Fin m, treeInteriorWeight R ζ (subF[k.1]) := by
      conv_lhs => rw [hF_eq]
      exact treeInteriorWeight_ofRootChildren R ζ i subF
    have hL_perm : (treeFrontierTypes (R + 1) F).Perm
        (List.ofFn fun k : Fin m ↦ treeFrontierTypes R (subF[k.1])).flatten := by
      conv_lhs => rw [hF_eq]
      exact treeFrontierTypes_ofRootChildren_perm R i subF
    rw [htsum_sub]
    by_cases hq_ge : treeInteriorCost (R + 1) γ F ≤ q
    · simp only [hq_ge, ↓reduceIte]
      let c_k : Fin m → ℕ := fun k ↦ treeInteriorCost R γ (subF[k.1])
      let w_k : Fin m → ℝ := fun k ↦ treeInteriorWeight R ζ (subF[k.1])
      let L_k : Fin m → List ι := fun k ↦ treeFrontierTypes R (subF[k.1])
      let s : ℕ := q - treeInteriorCost (R + 1) γ F
      have hpart : ∀ tup : Fin m → FiniteMultitypeTree ι,
          (if (∀ k : Fin m, truncTree R (tup k).toMultitypePlaneTree = subF[k.1]) ∧
              γ i + ∑ k : Fin m, finiteTreeWeightCost γ (tup k) = q
           then ζ i (subF.map FiniteMultitypeTree.rootType) * ∏ k : Fin m, treeWeight ζ (tup k)
           else 0) =
          ∑' d : Fin m → ℕ,
            if ∑ k : Fin m, d k = s then
              ζ i (subF.map FiniteMultitypeTree.rootType) *
                ∏ k : Fin m,
                  ({S : FiniteMultitypeTree ι |
                      truncTree R S.toMultitypePlaneTree = subF[k.1] ∧
                      finiteTreeWeightCost γ S = c_k k + d k}).indicator
                    (treeWeight ζ) (tup k)
            else 0 := fun tup ↦ by
        by_cases hcond : (∀ k : Fin m, truncTree R (tup k).toMultitypePlaneTree = subF[k.1]) ∧
            γ i + ∑ k : Fin m, finiteTreeWeightCost γ (tup k) = q
        · rw [ite_eq_left hcond]
          have hge_k : ∀ k : Fin m, c_k k ≤ finiteTreeWeightCost γ (tup k) :=
            fun k ↦ treeInteriorCost_le_finiteTreeWeightCost γ R (subF[k.1]) (tup k) (hcond.1 k)
          let d₀ : Fin m → ℕ := fun k ↦ finiteTreeWeightCost γ (tup k) - c_k k
          have hd₀_sum : ∑ k : Fin m, d₀ k = s := by
            have hadd : ∑ k : Fin m, (c_k k + d₀ k) =
                ∑ k : Fin m, finiteTreeWeightCost γ (tup k) :=
              Finset.sum_congr rfl fun k _ ↦ Nat.add_sub_of_le (hge_k k)
            rw [Finset.sum_add_distrib] at hadd
            have hq_eq : γ i + ∑ k : Fin m, finiteTreeWeightCost γ (tup k) = q := hcond.2
            have hc_eq' : treeInteriorCost (R + 1) γ F = γ i + ∑ k : Fin m, c_k k := hc_eq
            dsimp only [s]; omega
          rw [tsum_eq_single d₀ fun d hd ↦ ?_]
          · simp only [hd₀_sum, ↓reduceIte]
            congr 1
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            have hcost_k : finiteTreeWeightCost γ (tup k) = c_k k + d₀ k :=
              (Nat.add_sub_of_le (hge_k k)).symm
            simp [hcond.1 k, hcost_k]
          · split_ifs with hds
            · have hex : ∃ k : Fin m, d k ≠ d₀ k := by
                by_contra hall; push Not at hall; exact hd (funext hall)
              obtain ⟨k₀, hk₀⟩ := hex
              have hne_cost : finiteTreeWeightCost γ (tup k₀) ≠ c_k k₀ + d k₀ := by
                intro heq; apply hk₀; dsimp only [d₀]; omega
              have hzero : ({S : FiniteMultitypeTree ι |
                  truncTree R S.toMultitypePlaneTree = subF[k₀.1] ∧
                  finiteTreeWeightCost γ S = c_k k₀ + d k₀}).indicator
                  (treeWeight ζ) (tup k₀) = 0 := by
                simp [hne_cost]
              rw [Finset.prod_eq_zero (Finset.mem_univ k₀) hzero, mul_zero]
            · rfl
        · rw [ite_eq_right hcond]
          symm
          refine tsum_eq_zero_iff.mpr fun d ↦ ?_
          split_ifs with hds
          · by_cases hall : ∀ k : Fin m,
                truncTree R (tup k).toMultitypePlaneTree = subF[k.1] ∧
                  finiteTreeWeightCost γ (tup k) = c_k k + d k
            · exfalso; apply hcond
              refine ⟨fun k ↦ (hall k).1, ?_⟩
              have hsum : ∑ k : Fin m, finiteTreeWeightCost γ (tup k) =
                  ∑ k : Fin m, c_k k + ∑ k : Fin m, d k := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ ↦ (hall k).2
              have hc_eq' : treeInteriorCost (R + 1) γ F = γ i + ∑ k : Fin m, c_k k := hc_eq
              rw [hsum, hds]
              dsimp only [s]
              omega
            · push Not at hall
              obtain ⟨k₀, hk₀⟩ := hall
              have hzero : ({S : FiniteMultitypeTree ι |
                  truncTree R S.toMultitypePlaneTree = subF[k₀.1] ∧
                  finiteTreeWeightCost γ S = c_k k₀ + d k₀}).indicator
                  (treeWeight ζ) (tup k₀) = 0 := by
                simp only [Set.indicator_apply, Set.mem_ofPred_eq]
                split_ifs with h
                · exact absurd h.2 (hk₀ h.1)
                · rfl
              rw [Finset.prod_eq_zero (Finset.mem_univ k₀) hzero, mul_zero]
          · rfl
      simp_rw [hpart]
      rw [tsum_comm]
      have hstep : ∀ d : Fin m → ℕ,
          (∑' tup : Fin m → FiniteMultitypeTree ι,
            if ∑ k : Fin m, d k = s then
              ζ i (subF.map FiniteMultitypeTree.rootType) *
                ∏ k : Fin m,
                  ({S : FiniteMultitypeTree ι |
                      truncTree R S.toMultitypePlaneTree = subF[k.1] ∧
                      finiteTreeWeightCost γ S = c_k k + d k}).indicator
                    (treeWeight ζ) (tup k)
            else 0) =
          if ∑ k : Fin m, d k = s then
            ENNReal.ofReal (treeInteriorWeight (R + 1) ζ F) *
              ∏ k : Fin m, ENNReal.ofReal (listNatConv (weightedProgenyProb ζ γ) (L_k k) (d k))
          else 0 := fun d ↦ by
        by_cases hds : ∑ k : Fin m, d k = s
        · simp only [hds, ↓reduceIte]
          rw [ENNReal.tsum_mul_left, tsum_pi_prod_ennreal]
          have hih : ∀ k : Fin m,
              (∑' S : FiniteMultitypeTree ι,
                ({S : FiniteMultitypeTree ι |
                    truncTree R S.toMultitypePlaneTree = subF[k.1] ∧
                    finiteTreeWeightCost γ S = c_k k + d k}).indicator
                  (treeWeight ζ) S) =
              ENNReal.ofReal (w_k k) *
                ENNReal.ofReal (listNatConv (weightedProgenyProb ζ γ) (L_k k) (d k)) := fun k ↦ by
            rw [ih (subF[k.1]) (hsub_depth k) (c_k k + d k)]
            have hle_k : treeInteriorCost R γ (subF[k.1]) ≤ c_k k + d k := Nat.le_add_right _ _
            simp only [hle_k, ↓reduceIte]
            rw [Nat.add_sub_cancel_left,
              ENNReal.ofReal_mul (treeInteriorWeight_nonneg R ζ (subF[k.1]))]
          simp_rw [hih, Finset.prod_mul_distrib, ← mul_assoc]
          congr 1
          rw [hw_eq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
            ENNReal.ofReal_prod_of_nonneg fun k _ ↦ treeInteriorWeight_nonneg R ζ (subF[k.1])]
        · simp only [hds, ↓reduceIte, tsum_zero]
      simp_rw [hstep]
      have hpull : (∑' d : Fin m → ℕ,
            if ∑ k : Fin m, d k = s then
              ENNReal.ofReal (treeInteriorWeight (R + 1) ζ F) *
                ∏ k : Fin m, ENNReal.ofReal (listNatConv (weightedProgenyProb ζ γ) (L_k k) (d k))
            else 0) =
          ENNReal.ofReal (treeInteriorWeight (R + 1) ζ F) *
            ∑' d : Fin m → ℕ,
              if ∑ k : Fin m, d k = s then
                ∏ k : Fin m, ENNReal.ofReal (listNatConv (weightedProgenyProb ζ γ) (L_k k) (d k))
              else 0 := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun d ↦ by split_ifs <;> simp
      rw [hpull,
        tsum_fin_prod_ennreal
          (fun k n ↦ listNatConv_nonneg (weightedProgenyProb_nonneg ζ γ) (L_k k) n) s,
        finConv_listNatConv,
        ← listNatConv_perm (weightedProgenyProb ζ γ) hL_perm,
        ← ENNReal.ofReal_mul (treeInteriorWeight_nonneg (R + 1) ζ F)]
    · simp only [hq_ge, ↓reduceIte]
      refine tsum_eq_zero_iff.mpr fun tup ↦ ?_
      split_ifs with hcond
      · exfalso; apply hq_ge
        rw [hc_eq, ← hcond.2]
        exact Nat.add_le_add_left (Finset.sum_le_sum fun k _ ↦
          treeInteriorCost_le_finiteTreeWeightCost γ R (subF[k.1]) (tup k) (hcond.1 k)) _
      · rfl

/-- **Exact depth-$R$ tree-splitting identity**: for any finite tree `F` with `F.depth ≤ R` and
`F.rootType = j`, the BGW measure of finite trees with weighted progeny `q` and depth-`R`
truncation `F` equals `0` for `q < treeInteriorCost R γ F` and equals
`ENNReal.ofReal (treeInteriorWeight R ζ F * listNatConv (weightedProgenyProb ζ γ)
(treeFrontierTypes R F) (q - treeInteriorCost R γ F))` for `treeInteriorCost R γ F ≤ q`. -/
theorem multitypeBGWMeasure_truncTree_eq_listNatConv
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (j : ι) (R : ℕ) (F : FiniteMultitypeTree ι)
    (hdepth : F.depth ≤ R) (hroot : F.rootType = j) (q : ℕ) :
    multitypeBGWMeasure ζ j
      ({T : MultitypePlaneTree ι | T.IsFinite ∧ ∑ i : ι, γ i * T.typeCount i = q} ∩
        {T : MultitypePlaneTree ι | truncTree R T = F}) =
    if treeInteriorCost R γ F ≤ q then
      ENNReal.ofReal (treeInteriorWeight R ζ F *
        listNatConv (weightedProgenyProb ζ γ) (treeFrontierTypes R F)
          (q - treeInteriorCost R γ F))
    else 0 := by
  classical
  have hset : ({T : MultitypePlaneTree ι | T.IsFinite ∧ ∑ i : ι, γ i * T.typeCount i = q} ∩
      {T : MultitypePlaneTree ι | truncTree R T = F}) =
      {T : MultitypePlaneTree ι | ∃ G : FiniteMultitypeTree ι, G.toMultitypePlaneTree = T ∧
        truncTree R G.toMultitypePlaneTree = F ∧ finiteTreeWeightCost γ G = q} := by
    ext T
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
      MultitypePlaneTree.isFinite_iff_exists_finiteMultitypeTree]
    constructor
    · rintro ⟨⟨⟨G, rfl⟩, hq⟩, htr⟩
      exact ⟨G, rfl, htr, by simpa [finiteTreeWeightCost_def] using hq⟩
    · rintro ⟨G, rfl, htr, hq⟩
      exact ⟨⟨⟨G, rfl⟩, by simpa [finiteTreeWeightCost_def] using hq⟩, htr⟩
  rw [hset, multitypeBGWMeasure_setOf_finite_eq_tsum,
    ← tsum_treeWeight_truncTree_eq ζ γ R F hdepth q]
  refine tsum_congr fun G ↦ ?_
  by_cases hcond : truncTree R G.toMultitypePlaneTree = F ∧ finiteTreeWeightCost γ G = q
  · have hG_root : G.rootType = j := by
      have := congrArg FiniteMultitypeTree.rootType hcond.1
      simpa [hroot] using this
    simp [hcond, hG_root]
  · simp [hcond]

/-- If `F` has depth `≤ R`, root type `j`, and strictly positive interior weight, and `b : ι → ℕ`
witnesses positive weighted progeny probabilities for every type, then the total weighted progeny
probability from root type `j` is strictly positive at
`treeInteriorCost R γ F + ((treeFrontierTypes R F).map b).sum`. -/
theorem pos_weightedProgenyProb_of_treeSplitting
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (j : ι) (R : ℕ) (F : FiniteMultitypeTree ι)
    (hdepth : F.depth ≤ R) (hroot : F.rootType = j)
    (hW_pos : 0 < treeInteriorWeight R ζ F)
    {b : ι → ℕ} (hb : ∀ i, 0 < weightedProgenyProb ζ γ i (b i)) :
    0 < weightedProgenyProb ζ γ j
      (treeInteriorCost R γ F + ((treeFrontierTypes R F).map b).sum) := by
  let q := treeInteriorCost R γ F + ((treeFrontierTypes R F).map b).sum
  have hconv_pos : 0 < listNatConv (weightedProgenyProb ζ γ) (treeFrontierTypes R F)
      (q - treeInteriorCost R γ F) := by
    rw [show q - treeInteriorCost R γ F = ((treeFrontierTypes R F).map b).sum from
      Nat.add_sub_cancel_left _ _]
    exact listNatConv_pos_of_pos (weightedProgenyProb_nonneg ζ γ) hb _
  have hprod_pos : 0 < treeInteriorWeight R ζ F *
      listNatConv (weightedProgenyProb ζ γ) (treeFrontierTypes R F)
        (q - treeInteriorCost R γ F) := mul_pos hW_pos hconv_pos
  have hinter_pos : 0 < multitypeBGWMeasure ζ j
      ({T : MultitypePlaneTree ι | T.IsFinite ∧ ∑ i : ι, γ i * T.typeCount i = q} ∩
        {T : MultitypePlaneTree ι | truncTree R T = F}) := by
    rw [multitypeBGWMeasure_truncTree_eq_listNatConv ζ γ j R F hdepth hroot q]
    have hle : treeInteriorCost R γ F ≤ q := Nat.le_add_right _ _
    simp only [hle, ↓reduceIte]
    exact ENNReal.ofReal_pos.mpr hprod_pos
  have htot_pos : 0 < multitypeBGWMeasure ζ j
      {T : MultitypePlaneTree ι | T.IsFinite ∧ ∑ i : ι, γ i * T.typeCount i = q} :=
    lt_of_lt_of_le hinter_pos (measure_mono Set.inter_subset_left)
  rw [weightedProgenyProb_def]
  exact ENNReal.toReal_pos htot_pos.ne' (measure_ne_top _ _)

end TreeSplittingTheorem

end PaperLib
