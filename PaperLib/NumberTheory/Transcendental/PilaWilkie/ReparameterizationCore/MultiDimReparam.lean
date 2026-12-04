module

public import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.Defs

import PaperLib.Analysis.AnalyticOMinimality.CellSlicing
import PaperLib.Analysis.AnalyticOMinimality.PiecewiseSmooth
import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.BlockCounting
import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.GramSchmidtSelection
import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.MixedPartialBounds
import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.OneDimReparam
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Multivariate Uniform $C^r$ Yomdin–Gromov Reparameterization

Proves the multivariate uniform definable $C^r$ Yomdin–Gromov reparameterization theorem over an
arbitrary geometric o-minimal structure `D : Real.OMinimalStructure` on $\mathbb{R}$ under standard
Lean axioms.

## Main results

- `PaperLib.Real.OMinimalStructure.exists_uniform_reparam`: every `D`-definable family
  $X \subseteq \mathbb{R}^{p + n}$ of fiber dimension at most $m$ with fibers in $(0, 1)^n$ admits
  a uniform definable $C^r$ $m$-reparameterization in `D`.

## References

- Y. Yomdin, *Volume growth and entropy*, Israel J. Math. 57 (1987), no. 3, 285–300.
- M. Gromov, *Entropy, homology and semialgebraic geometry*, Astérisque 145–146 (1987), 225–240.
- J. Pila and A. J. Wilkie, *The rational points of a definable set*, Duke Math. J. 133 (2006),
  no. 3, 591–616.
-/

public section

open Filter Real Real.OMinimalStructure Set Topology

namespace PaperLib.Real

private lemma partialDeriv_eq {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i f x = deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i) := rfl

private lemma update_append_natAdd {p n : ℕ} (w : Fin p → ℝ) (y : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    Function.update (Fin.append w y) (Fin.natAdd p k) t =
      Fin.append w (Function.update y k t) := by
  ext q; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) q
  · simp [Function.update_of_ne (fun h : Fin.castAdd n a = Fin.natAdd p k ↦ by
      have := congrArg Fin.val h; simp at this; omega)]
  · by_cases hbk : b = k
    · subst hbk; simp
    · simp [Function.update_of_ne (fun h : Fin.natAdd p b = Fin.natAdd p k ↦ hbk <|
        Fin.ext (by have := congrArg Fin.val h; simp at this; omega)), Function.update_of_ne hbk]

private lemma snoc_last_add {p d : ℕ} (wu : Fin (p + d) → ℝ) (v : ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) wu v (Fin.last (p + d)) = v := by simp

private lemma snoc_append_eq {p d : ℕ} (w : Fin p → ℝ) (u : Fin d → ℝ) (v : ℝ) :
    Fin.snoc (Fin.append w u) v = Fin.append w (Fin.snoc u v) := by
  ext k; refine Fin.addCases (m := p) (n := d + 1) (fun a ↦ ?_)
    (fun b ↦ Fin.lastCases ?_ (fun c ↦ ?_) b) k
  · rw [Fin.append_left, show Fin.castAdd (d + 1) a = (Fin.castAdd d a).castSucc by ext; simp,
      Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right, Fin.snoc_last, show Fin.natAdd p (Fin.last d) = Fin.last (p + d) by
      ext; simp, snoc_last_add]
  · rw [Fin.append_right, Fin.snoc_castSucc, show Fin.natAdd p c.castSucc =
      (Fin.natAdd p c).castSucc by ext; simp, Fin.snoc_castSucc, Fin.append_right]

private lemma append_eq_snoc_init {p d : ℕ} (w : Fin p → ℝ) (y : Fin (d + 1) → ℝ) :
    Fin.append w y = Fin.snoc (Fin.append w (Fin.init y)) (y (Fin.last d)) := by
  rw [snoc_append_eq, Fin.snoc_init_self]

private lemma snoc_eq_append_one {m : ℕ} (w : Fin m → ℝ) (t : Fin 1 → ℝ) :
    Fin.snoc w (t 0) = Fin.append w t := by
  ext k; refine Fin.lastCases ?_ (fun a ↦ ?_) k
  · rw [Fin.snoc_last, show Fin.last m = Fin.natAdd m 0 by ext; simp, Fin.append_right]
  · rw [Fin.snoc_castSucc, show a.castSucc = Fin.castAdd 1 a by ext; simp, Fin.append_left]

private lemma splitLeft_init {p d : ℕ} (z : Fin (p + (d + 1)) → ℝ) :
    splitLeft (Fin.init z) = splitLeft (p := p) (n := d + 1) z :=
  funext fun _ ↦ congrArg z (Fin.ext rfl)

private lemma splitRight_init {p d : ℕ} (z : Fin (p + (d + 1)) → ℝ) :
    splitRight (p := p) (n := d) (Fin.init z) = Fin.init (splitRight (p := p) (n := d + 1) z) :=
  funext fun _ ↦ congrArg z (Fin.ext rfl)

private lemma last_eq_splitRight_last {p d : ℕ} (z : Fin (p + (d + 1)) → ℝ) :
    z (Fin.last (p + d)) = splitRight (p := p) (n := d + 1) z (Fin.last d) :=
  congrArg z (Fin.ext rfl)

namespace OMinimalStructure

private lemma isDefinableMap_append {D : OMinimalStructure} {m n₁ n₂ : ℕ}
    {A : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → Fin n₁ → ℝ} {g : (Fin m → ℝ) → Fin n₂ → ℝ}
    (hf : D.IsDefinableMap A f) (hg : D.IsDefinableMap A g) :
    D.IsDefinableMap A (fun z ↦ Fin.append (f z) (g z)) :=
  ⟨hf.1, fun k ↦ Fin.addCases
    (fun a ↦ (hf.2 a).congr fun _ _ ↦ by simp [Fin.append_left])
    (fun b ↦ (hg.2 b).congr fun _ _ ↦ by simp [Fin.append_right]) k⟩

private lemma isDefinableMap_snoc {D : OMinimalStructure} {m n : ℕ}
    {A : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → Fin n → ℝ} {g : (Fin m → ℝ) → ℝ}
    (hf : D.IsDefinableMap A f) (hg : D.IsDefinableFun A g) :
    D.IsDefinableMap A (fun z ↦ Fin.snoc (f z) (g z)) :=
  ⟨hf.1, fun k ↦ Fin.lastCases (hg.congr fun _ _ ↦ by simp)
    (fun a ↦ (hf.2 a).congr fun _ _ ↦ by simp) k⟩

private lemma isDefinableMap_splitLeft {D : OMinimalStructure} {p n : ℕ}
    {A : Set (Fin (p + n) → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinableMap A (splitLeft (p := p) (n := n)) :=
  ⟨hA, fun a ↦ IsDefinableFun.proj hA (Fin.castAdd n a)⟩

private lemma isDefinableMap_splitRight {D : OMinimalStructure} {p n : ℕ}
    {A : Set (Fin (p + n) → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinableMap A (splitRight (p := p) (n := n)) :=
  ⟨hA, fun b ↦ IsDefinableFun.proj hA (Fin.natAdd p b)⟩

private lemma isOpen_fiber_prod_cube {p n : ℕ} (P : Set (Fin p → ℝ)) (w : Fin p → ℝ) :
    IsOpen {y : Fin n → ℝ | Fin.append w y ∈
      {z | splitLeft z ∈ P ∧ splitRight z ∈ posUnitCube n}} := by
  by_cases hw : w ∈ P
  · rw [show {y | Fin.append w y ∈ _} = posUnitCube n by ext; simp [hw]]; exact isOpen_posUnitCube n
  · simp [hw]

private lemma isDefinable_cyl_Ioo {D : OMinimalStructure} {N : ℕ} {U : Set (Fin N → ℝ)}
    (hU : D.IsDefinable U) :
    D.IsDefinable {z : Fin (N + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last N) ∈ Ioo (0 : ℝ) 1} :=
  ((hU.preimage_coord Fin.castSucc).of_eq (by ext; rfl) :
      D.IsDefinable {z : Fin (N + 1) → ℝ | Fin.init z ∈ U}).inter
    (((IsDefinable.const_lt_coord D (0 : ℝ) (Fin.last N)).inter
      (IsDefinable.coord_lt_const D (Fin.last N) (1 : ℝ))).of_eq (by ext; simp) :
      D.IsDefinable {z : Fin (N + 1) → ℝ | z (Fin.last N) ∈ Ioo (0 : ℝ) 1})

private lemma isDefinableFun_iterPartial (D : OMinimalStructure) {p d r : ℕ}
    {P : Set (Fin p → ℝ)} {G : (Fin (p + (d + 1)) → ℝ) → ℝ}
    (hG_def : D.IsDefinableFun
      {z : Fin (p + (d + 1)) → ℝ | splitLeft z ∈ P ∧ splitRight z ∈ posUnitCube (d + 1)} G)
    (hG_cr : ∀ w ∈ P, ContDiffOn ℝ (r : WithTop ℕ∞)
      (fun y : Fin (d + 1) → ℝ ↦ G (Fin.append w y)) (posUnitCube (d + 1))) :
    ∀ {q : ℕ} (σ : Fin q → Fin (d + 1)), q ≤ r →
      D.IsDefinableFun
        {z : Fin (p + (d + 1)) → ℝ | splitLeft z ∈ P ∧ splitRight z ∈ posUnitCube (d + 1)}
        (fun z ↦ iterPartial σ (fun y ↦ G (Fin.append (splitLeft z) y)) (splitRight z))
  | 0, _, _ => hG_def.congr fun z _ ↦ by simp [iterPartial_zero, append_splitLeft_splitRight]
  | q + 1, σ, hqr => by
      let F : (Fin (p + (d + 1)) → ℝ) → ℝ :=
        fun z ↦ iterPartial (fun k ↦ σ k.succ) (fun y ↦ G (Fin.append (splitLeft z) y))
          (splitRight z)
      refine ((isDefinableFun_iterPartial D hG_def hG_cr (fun k ↦ σ k.succ)
        (Nat.le_of_succ_le hqr)).partialDeriv_right (isOpen_fiber_prod_cube P) (σ 0)
        fun z hz ↦ ?_).congr fun z _ ↦ ?_
      · have hF_cd : ContDiffOn ℝ 1 (fun y ↦ F (Fin.append (splitLeft z) y))
            (posUnitCube (d + 1)) :=
          ((contDiffOn_iterPartial (isOpen_posUnitCube (d + 1)) (fun k ↦ σ k.succ)
            (Nat.le_of_succ_le hqr) (hG_cr (splitLeft z) hz.1)).of_le
            (by exact_mod_cast (by omega : 1 ≤ r - q))).congr fun _ _ ↦ by
              simp only [F, splitLeft_append, splitRight_append]
        rw [show (fun t : ℝ ↦ F (Function.update z (Fin.natAdd p (σ 0)) t)) = fun t : ℝ ↦
            F (Fin.append (splitLeft z) (Function.update (splitRight z) (σ 0) t)) from
          funext fun _ ↦ by conv_lhs => rw [← append_splitLeft_splitRight z, update_append_natAdd]]
        exact (hasDerivAt_partialDeriv_of_contDiffOn_one (isOpen_posUnitCube (d + 1))
          hF_cd (splitRight z) hz.2 (σ 0)).differentiableAt
      · conv_lhs => rw [← append_splitLeft_splitRight z]
        simp only [partialDeriv_eq, Fin.append_right, update_append_natAdd, splitLeft_append,
          splitRight_append, iterPartial_succ]

private lemma isDefinable_fiberImage {D : OMinimalStructure} {p n n' : ℕ}
    {X : Set (Fin (p + n) → ℝ)} {f : (Fin (p + n) → ℝ) → (Fin n' → ℝ)}
    (hf : D.IsDefinableMap X f) :
    D.IsDefinable {z : Fin (p + n') → ℝ |
      ∃ y : Fin n → ℝ, Fin.append (splitLeft z) y ∈ X ∧
        f (Fin.append (splitLeft z) y) = splitRight z} :=
  (IsDefinable.image_map (isDefinableMap_append (isDefinableMap_splitLeft hf.1) hf) hf.1
    Subset.rfl).of_eq (by
    ext z; constructor
    · rintro ⟨u, huX, rfl⟩
      exact ⟨splitRight u, by simpa [splitLeft_append, append_splitLeft_splitRight] using huX,
        by simp [splitLeft_append, splitRight_append, append_splitLeft_splitRight]⟩
    · rintro ⟨y, hyX, hfy⟩
      exact ⟨Fin.append (splitLeft z) y, hyX, by
        simp [splitLeft_append, hfy, append_splitLeft_splitRight]⟩)

private lemma hasFiberDimLe_of_isSmoothCell {D : OMinimalStructure} {k p n d : ℕ}
    {τ : CellType (p + n)} {C : Set (Fin (p + n) → ℝ)} (hC : D.IsSmoothCell k τ C)
    (hdim : (CellType.rightSuffix (p := p) (n := n) τ).dim ≤ d) : HasFiberDimLe D d C := by
  rw [hasFiberDimLe_iff]; intro w τ' C' hC' hC'sub; obtain ⟨y₀, hy₀⟩ := hC'.nonempty
  exact (hC'.dim_le_and_eq_of_subset ((hC.of_le (Nat.zero_le k)).fiber_left w ⟨y₀, hC'sub hy₀⟩)
    hC'sub).1.trans hdim

private lemma isSmoothCell_bandBounded_of_dim_eq {D : OMinimalStructure} {r p d : ℕ}
    {τ : CellType (p + (d + 1))} {E : Set (Fin (p + (d + 1)) → ℝ)} (hE : D.IsSmoothCell r τ E)
    (hdim : (CellType.rightSuffix (p := p) (n := d + 1) τ).dim = d + 1)
    (hIoo : ∀ z ∈ E, z (Fin.last (p + d)) ∈ Ioo (0 : ℝ) 1) :
    ∃ (τ' : CellType (p + d)) (E' : Set (Fin (p + d) → ℝ)) (a b : (Fin (p + d) → ℝ) → ℝ),
      D.IsSmoothCell r τ' E' ∧ D.IsCellFunOn r τ' E' a ∧ D.IsCellFunOn r τ' E' b ∧
      (∀ wu ∈ E', 0 ≤ a wu ∧ a wu < b wu ∧ b wu ≤ 1) ∧
      E = {z : Fin (p + (d + 1)) → ℝ | Fin.init z ∈ E' ∧
        a (Fin.init z) < z (Fin.last (p + d)) ∧ z (Fin.last (p + d)) < b (Fin.init z)} := by
  cases hE with
  | graph hB hf =>
      rename_i τ' _ _
      have : (CellType.rightSuffix (p := p) (n := d + 1) (CellType.graph τ')).dim ≤ d :=
        (CellType.rightSuffix (p := p) (n := d) τ').dim_le
      omega
  | bandOpen hB =>
      rename_i B'; obtain ⟨wu, hwu⟩ := hB.nonempty
      have hmem : Fin.snoc wu (2 : ℝ) ∈ {z : Fin ((p + d) + 1) → ℝ | Fin.init z ∈ B'} := by
        dsimp only [mem_ofPred_eq]; rw [Fin.init_snoc]; exact hwu
      have hlt := (hIoo _ hmem).2; rw [snoc_last_add] at hlt; linarith
  | bandLower hB ha =>
      rename_i _ a; obtain ⟨wu, hwu⟩ := hB.nonempty
      have hlt := (hIoo (Fin.snoc wu (max 2 (a wu + 1))) ⟨by simpa using hwu, by
        rw [Fin.init_snoc, Fin.snoc_last]; linarith [le_max_right (2 : ℝ) (a wu + 1)]⟩).2
      rw [snoc_last_add] at hlt; linarith [le_max_left (2 : ℝ) (a wu + 1)]
  | bandUpper hB hb =>
      rename_i _ b; obtain ⟨wu, hwu⟩ := hB.nonempty
      have hgt := (hIoo (Fin.snoc wu (min (-1) (b wu - 1))) ⟨by simpa using hwu, by
        rw [Fin.init_snoc, Fin.snoc_last]; linarith [min_le_right (-1 : ℝ) (b wu - 1)]⟩).1
      rw [snoc_last_add] at hgt; linarith [min_le_left (-1 : ℝ) (b wu - 1)]
  | bandBounded hB ha hb hab =>
      rename_i τ' E' a b
      refine ⟨τ', E', a, b, hB, ha, hb, fun wu hwu ↦ ⟨?_, hab wu hwu, ?_⟩, rfl⟩
      · by_contra hlt; push Not at hlt; let v := min ((a wu + b wu) / 2) (a wu / 2)
        have hpos := (hIoo (Fin.snoc wu v) ⟨by simpa using hwu,
          by rw [Fin.init_snoc, Fin.snoc_last]
             exact lt_min (by linarith [hab wu hwu]) (by linarith),
          by rw [Fin.init_snoc, Fin.snoc_last]
             exact (min_le_left _ _).trans_lt (by linarith [hab wu hwu])⟩).1
        rw [snoc_last_add] at hpos; linarith [min_le_right ((a wu + b wu) / 2) (a wu / 2)]
      · by_contra hgt; push Not at hgt; let v := max ((a wu + b wu) / 2) ((b wu + 1) / 2)
        have hlt1 := (hIoo (Fin.snoc wu v) ⟨by simpa using hwu,
          by rw [Fin.init_snoc, Fin.snoc_last]
             exact lt_of_lt_of_le (by linarith [hab wu hwu]) (le_max_left _ _),
          by rw [Fin.init_snoc, Fin.snoc_last]
             exact max_lt (by linarith [hab wu hwu]) (by linarith)⟩).2
        rw [snoc_last_add] at hlt1; linarith [le_max_right ((a wu + b wu) / 2) ((b wu + 1) / 2)]

/-! ### Section 3: Stage `k → k + 1` Upgrade via Blow-Up Drop and Greedy Selection -/

private abbrev DerivIdx (d r k n : ℕ) : Type :=
  Fin n × Σ (m : Fin r), {τ : Fin m.1 → Fin (d + 1) // uCount τ = k}

private lemma isDefinableMap_projPd {D : OMinimalStructure} {p d : ℕ} {P : Set (Fin p → ℝ)}
    (hP : D.IsDefinable P) :
    D.IsDefinableMap {z : Fin (p + (d + 1)) →
      ℝ | splitLeft z ∈ P ∧ splitRight z ∈ posUnitCube (d + 1)}
      (fun z ↦ Fin.append (splitLeft z) (Fin.init (splitRight z))) :=
  let hDom := hP.prod (isDefinable_posUnitCube D (d + 1))
  isDefinableMap_append (isDefinableMap_splitLeft hDom)
    ⟨hDom, fun a ↦ IsDefinableFun.proj hDom (Fin.natAdd p a.castSucc)⟩

private lemma cyl_subset_prod {p d : ℕ} {P : Set (Fin p → ℝ)} {A : Set (Fin (p + d) → ℝ)}
    (hA : ∀ wu ∈ A, splitLeft wu ∈ P ∧ splitRight wu ∈ posUnitCube d) :
    {z : Fin (p + (d + 1)) → ℝ | Fin.init z ∈ A ∧ z (Fin.last (p + d)) ∈ Ioo (0 : ℝ) 1} ⊆
      {z : Fin (p + (d + 1)) → ℝ | splitLeft z ∈ P ∧ splitRight z ∈ posUnitCube (d + 1)} :=
  fun z hz ↦ ⟨by rw [← splitLeft_init (p := p) (d := d) z]; exact (hA _ hz.1).1, by
    rw [← Fin.snoc_init_self (splitRight (p := p) (n := d + 1) z)]
    exact snoc_mem_posUnitCube (by rw [← splitRight_init (p := p) (d := d) z]; exact (hA _ hz.1).2)
      (by rw [← last_eq_splitRight_last (p := p) (d := d) z]; exact hz.2)⟩

private lemma biUnion_filter_cellPartition {D : OMinimalStructure} {k m : ℕ}
    {A : Set (Fin m → ℝ)} {𝒟 : Finset (Set (Fin m → ℝ))} [DecidablePred (· ⊆ A)]
    (h𝒟 : D.IsSmoothCellPartition k 𝒟)
    (hcompat : ∀ C ∈ 𝒟, ∀ S ∈ ({A} : Finset _), C ⊆ S ∨ Disjoint C S) :
    A = ⋃ C ∈ 𝒟.filter (· ⊆ A), C := by
  ext x; constructor
  · intro hx; have hu := h𝒟.2.2; rw [Set.eq_univ_iff_forall] at hu
    obtain ⟨C, hC𝒟, hxC⟩ := Set.mem_iUnion₂.mp (hu x)
    exact Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC𝒟,
      (hcompat C hC𝒟 A (Finset.mem_singleton_self A)).resolve_right
        fun hd ↦ Set.disjoint_left.mp hd hxC hx⟩, hxC⟩
  · intro hx; obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hx; exact (Finset.mem_filter.mp hC).2 hxC

private lemma exists_reparam_graph_of_IH {D : OMinimalStructure} {d r p m : ℕ}
    (IH : ∀ (r p n : ℕ) {X : Set (Fin (p + n) → ℝ)}, D.IsDefinable X → HasFiberDimLe D d X →
      (∀ (w : Fin p → ℝ) (y : Fin n → ℝ), Fin.append w y ∈ X → y ∈ posUnitCube n) →
      HasUniformReparameterization D r d X)
    {U : Set (Fin (p + d) → ℝ)} (hU_cube : ∀ wu ∈ U, splitRight wu ∈ posUnitCube d)
    {G : (Fin (p + d) → ℝ) → (Fin m → ℝ)} (hG_def : D.IsDefinableMap U G)
    (hG_cube : ∀ wu ∈ U, G wu ∈ posUnitCube m) :
    ∃ (K : ℕ) (P : Fin K → Set (Fin p → ℝ)) (θ : Fin K → (Fin (p + d) → ℝ) → Fin d → ℝ)
      (η : Fin K → (Fin (p + d) → ℝ) → Fin m → ℝ), (∀ l, D.IsDefinable (P l)) ∧
      (∀ l, D.IsDefinableMap {z | splitLeft z ∈ P l ∧ splitRight z ∈ posUnitCube d} (θ l)) ∧
      (∀ l, D.IsDefinableMap {z | splitLeft z ∈ P l ∧ splitRight z ∈ posUnitCube d} (η l)) ∧
      (∀ l, ∀ w ∈ P l, IsSmoothBoundedParam r 1 (fun t ↦ θ l (Fin.append w t)) ∧
        IsSmoothBoundedParam r 1 (fun t ↦ η l (Fin.append w t)) ∧
        ∀ t ∈ posUnitCube d, Fin.append w (θ l (Fin.append w t)) ∈ U ∧
          η l (Fin.append w t) = G (Fin.append w (θ l (Fin.append w t)))) ∧
      (∀ (w : Fin p → ℝ) (u : Fin d → ℝ), Fin.append w u ∈ U → ∃ l, w ∈ P l ∧
        ∃ t ∈ posUnitCube d, θ l (Fin.append w t) = u ∧
          η l (Fin.append w t) = G (Fin.append w u)) := by
  let FG : (Fin (p + d) → ℝ) → Fin (d + m) → ℝ := fun wu ↦ Fin.append (splitRight wu) (G wu)
  have hFG := isDefinableMap_append (isDefinableMap_splitRight hG_def.1) hG_def
  obtain ⟨K, P, Θ, hP, hΘ_def, hΘ_bd, hΘ_cov⟩ := hasUniformReparameterization_iff.mp
    (IH r p (d + m) (isDefinable_fiberImage hFG)
      (HasFiberDimLe.image_of_isDefinableMap (hasFiberDimLe_ambient D U) hFG)
      fun w y ⟨u, huU, hEq⟩ ↦ by
        simp only [splitLeft_append, splitRight_append] at huU hEq; rw [← hEq]
        exact mem_posUnitCube_iff.mpr fun k' ↦ Fin.addCases
          (fun a ↦ by simpa [FG, Fin.append_left] using (mem_posUnitCube_iff.mp (hU_cube _ huU)) a)
          (fun b ↦ by simpa [FG, Fin.append_right] using (mem_posUnitCube_iff.mp (hG_cube _ huU)) b)
          k')
  refine ⟨K, P, fun l wu a ↦ Θ l wu (Fin.castAdd m a), fun l wu b ↦ Θ l wu (Fin.natAdd d b), hP,
    fun l ↦ ⟨(hΘ_def l).1, fun a ↦ (hΘ_def l).2 _⟩, fun l ↦ ⟨(hΘ_def l).1, fun b ↦ (hΘ_def l).2 _⟩,
    fun l w hw ↦ ?_, fun w u hu ↦ ?_⟩
  · obtain ⟨hcd, hder⟩ := isSmoothBoundedParam_iff.mp (hΘ_bd l w hw).1
    refine ⟨isSmoothBoundedParam_iff.mpr ⟨contDiffOn_pi.mpr fun _ ↦ contDiffOn_pi.mp hcd _,
        fun q hq x hx _ ↦ hder q hq x hx _⟩,
      isSmoothBoundedParam_iff.mpr ⟨contDiffOn_pi.mpr fun _ ↦ contDiffOn_pi.mp hcd _,
        fun q hq x hx _ ↦ hder q hq x hx _⟩, fun t ht ↦ ?_⟩
    obtain ⟨u, huU, hEq⟩ := (hΘ_bd l w hw).2 ht
    simp only [splitLeft_append, splitRight_append] at huU hEq
    have hθ : (fun a ↦ Θ l (Fin.append w t) (Fin.castAdd m a)) = u := funext fun a ↦ by
      simpa [FG, Fin.append_left, splitRight_append] using (congrFun hEq (Fin.castAdd m a)).symm
    dsimp only; rw [hθ]; refine ⟨huU, funext fun b ↦ ?_⟩
    simpa [FG, Fin.append_right] using (congrFun hEq (Fin.natAdd d b)).symm
  · obtain ⟨l, hlw, t, ht, hEq⟩ := Set.mem_iUnion₂.mp (hΘ_cov w (a := FG (Fin.append w u))
      ⟨u, by simpa [splitLeft_append] using hu, by simp [FG, splitLeft_append, splitRight_append]⟩)
    exact ⟨l, hlw, t, ht,
      (funext fun a ↦ by
        simpa [FG, Fin.append_left, splitRight_append] using congrFun hEq (Fin.castAdd m a)),
      (funext fun b ↦ by
        simpa [FG, Fin.append_right] using congrFun hEq (Fin.natAdd d b))⟩

private lemma hasUniformReparam_of_hasTupleBound {D : OMinimalStructure} {d : ℕ}
    (IH : ∀ (r p n : ℕ) {X : Set (Fin (p + n) → ℝ)}, D.IsDefinable X → HasFiberDimLe D d X →
      (∀ (w : Fin p → ℝ) (y : Fin n → ℝ), Fin.append w y ∈ X → y ∈ posUnitCube n) →
      HasUniformReparameterization D r d X) {r p n : ℕ} :
    ∀ (s k : ℕ), k + s = r → ∀ (M : ℝ), 1 ≤ M → ∀ (P : Set (Fin p → ℝ)), D.IsDefinable P →
      ∀ (H : (Fin (p + (d + 1)) → ℝ) → (Fin n → ℝ)),
        D.IsDefinableMap {z | splitLeft z ∈ P ∧ splitRight z ∈ posUnitCube (d + 1)} H →
        (∀ w ∈ P, ∀ y ∈ posUnitCube (d + 1), H (Fin.append w y) ∈ posUnitCube n) →
        (∀ w ∈ P, ∀ i : Fin n, HasTupleBound r k M (fun y ↦ H (Fin.append w y) i)) →
        HasUniformReparameterization D r (d + 1) {z : Fin (p + n) → ℝ | splitLeft z ∈ P ∧
          ∃ y ∈ posUnitCube (d + 1), H (Fin.append (splitLeft z) y) = splitRight z}
  | 0, k, hkr, M, hM, P, hP, H, hH_def, hH_cube, hH_bd => by
      obtain rfl : r = k := by omega
      refine hasUniformReparameterization_of_bounded (M := (d + 1 : ℝ) ^ r * M)
        (fun w y ⟨hwP, t, ht, hEq⟩ i ↦ by
          simp only [splitLeft_append, splitRight_append] at hwP hEq; rw [← hEq]
          exact (abs_lt_one_of_mem_posUnitCube (hH_cube w hwP t ht) i).le)
        1 (fun _ ↦ P) (fun _ ↦ H) (fun _ ↦ hP) (fun _ ↦ hH_def)
        (fun _ w hw ↦ ⟨isSmoothBoundedParam_of_hasTupleBound (by linarith) (hH_bd w hw),
          fun t ht ↦ ⟨by simpa using hw, t, ht, by simp⟩⟩)
        (fun w y ⟨hwP, t, ht, hEq⟩ ↦ by
          simp only [splitLeft_append, splitRight_append] at hwP hEq
          exact Set.mem_iUnion₂.mpr ⟨0, hwP, t, ht, hEq⟩)
  | s + 1, k, hkr, M, hM, P, hP, H, hH_def, hH_cube, hH_bd => by
      classical
      let Dom : Set (Fin (p + (d + 1)) → ℝ) :=
        {z | splitLeft z ∈ P ∧ splitRight z ∈ posUnitCube (d + 1)}
      let Y : Set (Fin (p + n) → ℝ) := {z | splitLeft z ∈ P ∧
        ∃ y ∈ posUnitCube (d + 1), H (Fin.append (splitLeft z) y) = splitRight z}
      let q : DerivIdx d r k n → (Fin (p + (d + 1)) → ℝ) → ℝ := fun idx z ↦
        iterPartial idx.2.2.1 (fun y ↦ H (Fin.append (splitLeft z) y) idx.1) (splitRight z)
      have hq_def : ∀ idx : DerivIdx d r k n, D.IsDefinableFun Dom (q idx) := fun idx ↦
        isDefinableFun_iterPartial D (hH_def.2 idx.1) (fun w hw ↦ (hH_bd w hw idx.1).contDiffOn)
          idx.2.2.1 (le_of_lt idx.2.1.2)
      have hq_c1 : ∀ (idx : DerivIdx d r k n) (w : Fin p → ℝ), w ∈ P →
          ContDiffOn ℝ 1 (fun y : Fin (d + 1) → ℝ ↦ q idx (Fin.append w y)) (posUnitCube (d + 1)) :=
        fun idx w hw ↦ ((contDiffOn_iterPartial (isOpen_posUnitCube (d + 1)) idx.2.2.1
          (le_of_lt idx.2.1.2) (hH_bd w hw idx.1).contDiffOn).of_le
          (by exact_mod_cast (by have := idx.2.1.2; omega : 1 ≤ r - idx.2.1.1))).congr
          fun _ _ ↦ by simp only [q, splitLeft_append, splitRight_append]
      have hq_bd : ∀ (idx : DerivIdx d r k n) (w : Fin p → ℝ), w ∈ P →
          ∀ y ∈ posUnitCube (d + 1), |q idx (Fin.append w y)| ≤ M ∧
            |partialDeriv (Fin.last d) (fun z ↦ q idx (Fin.append w z)) y| ≤ M :=
        fun idx w hw y hy ↦ ⟨by simpa only [q, splitLeft_append, splitRight_append] using
            (hH_bd w hw idx.1).abs_iterPartial_le idx.2.2.1 (le_of_lt idx.2.1.2) idx.2.2.2.le hy,
          by
          rw [show partialDeriv (Fin.last d) (fun z ↦ q idx (Fin.append w z)) y =
              iterPartial (Fin.cons (Fin.last d) idx.2.2.1) (fun z ↦ H (Fin.append w z) idx.1) y by
            simp only [q, splitLeft_append, splitRight_append, iterPartial_succ, Fin.cons_zero,
              Fin.cons_succ]]
          exact (hH_bd w hw idx.1).abs_iterPartial_le (Fin.cons (Fin.last d) idx.2.2.1)
            idx.2.1.2 (by rw [uCount_cons]; simp [idx.2.2.2]) hy⟩
      have hblow := fun idx : DerivIdx d r k n ↦
        hasFiberDimLe_blowup_locus D hP (hq_def idx) (hq_c1 idx) (hq_bd idx)
      let B : DerivIdx d r k n → Set (Fin (p + d) → ℝ) := fun idx ↦
        {z | splitLeft z ∈ P ∧ splitRight z ∈ posUnitCube d ∧
          ¬ ∃ B₀ : ℝ, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ a : Fin d,
            |partialDeriv a.castSucc
              (fun y ↦ q idx (Fin.append (splitLeft z) y)) (Fin.snoc (splitRight z) v)| ≤ B₀}
      let Ball : Set (Fin (p + d) → ℝ) := ⋃ idx : DerivIdx d r k n, B idx
      let BcylAll : Set (Fin (p + (d + 1)) → ℝ) :=
        ⋃ idx : DerivIdx d r k n, {z | Fin.init z ∈ B idx ∧ z (Fin.last (p + d)) ∈ Ioo (0 : ℝ) 1}
      have hBall_def : D.IsDefinable Ball :=
        (IsDefinable.biUnion_finset Finset.univ fun idx _ ↦ (hblow idx).1).of_eq
          (by simp only [Ball, Finset.mem_univ, Set.iUnion_true]; rfl)
      have hBcylAll_def : D.IsDefinable BcylAll :=
        (IsDefinable.biUnion_finset Finset.univ fun idx _ ↦ isDefinable_cyl_Ioo (hblow idx).1).of_eq
          (by simp only [BcylAll, Finset.mem_univ, Set.iUnion_true]; rfl)
      have hBcylAll_dim : HasFiberDimLe D d BcylAll :=
        (show BcylAll = ⋃ idx ∈ (Finset.univ : Finset (DerivIdx d r k n)),
            {z : Fin (p + (d + 1)) → ℝ | Fin.init z ∈ B idx ∧ z (Fin.last (p + d)) ∈ Ioo (0 : ℝ) 1}
            by simp only [BcylAll, Finset.mem_univ, Set.iUnion_true]) ▸
          HasFiberDimLe.biUnion Finset.univ (fun idx _ ↦ isDefinable_cyl_Ioo (hblow idx).1)
            fun idx _ ↦ (hblow idx).2
      have hBcylAll_sub : BcylAll ⊆ Dom := fun z hz ↦ by
        obtain ⟨idx, hzi⟩ := Set.mem_iUnion.mp hz
        exact cyl_subset_prod (A := B idx) (fun _ h ↦ ⟨h.1, h.2.1⟩) hzi
      have hHB_def : D.IsDefinableMap BcylAll H :=
        ⟨hBcylAll_def, fun i ↦ (hH_def.2 i).restrict hBcylAll_def hBcylAll_sub⟩
      let Ybad : Set (Fin (p + n) → ℝ) := {z | ∃ y : Fin (d + 1) → ℝ,
        Fin.append (splitLeft z) y ∈ BcylAll ∧ H (Fin.append (splitLeft z) y) = splitRight z}
      have hYbad_reparam : HasUniformReparameterization D r (d + 1) Ybad :=
        (IH r p n (isDefinable_fiberImage hHB_def)
          (HasFiberDimLe.image_of_isDefinableMap hBcylAll_dim hHB_def)
          fun w y ⟨t, htB, hEq⟩ ↦ by
            simp only [splitLeft_append, splitRight_append] at htB hEq; have htD := hBcylAll_sub htB
            simp only [Dom, mem_ofPred_eq, splitLeft_append, splitRight_append] at htD
            rw [← hEq]; exact hH_cube w htD.1 t htD.2).mono_dim (Nat.le_succ d)
      let Ugood : Set (Fin (p + d) → ℝ) :=
        {wu | splitLeft wu ∈ P ∧ splitRight wu ∈ posUnitCube d} \ Ball
      have hUgood_def : D.IsDefinable Ugood :=
        (hP.prod (isDefinable_posUnitCube D d)).inter hBall_def.compl
      have hpd_eq : ∀ (idx : DerivIdx d r k n) (w : Fin p → ℝ) (y : Fin (d + 1) → ℝ) (a : Fin d),
          partialDeriv (Fin.natAdd p a.castSucc) (q idx) (Fin.append w y) =
            partialDeriv a.castSucc (fun y' ↦ q idx (Fin.append w y')) y :=
        fun _ _ _ _ ↦ by simp only [partialDeriv_eq, Fin.append_right, update_append_natAdd]
      choose v_sel hv_def hv_mem hv_greedy using fun idx : DerivIdx d r k n ↦
        exists_definable_greedy_selection D hUgood_def
          ⟨isDefinable_cyl_Ioo hUgood_def, fun a ↦ ((hq_def idx).partialDeriv_right
            (isOpen_fiber_prod_cube P) a.castSucc fun z hz ↦ by
              rw [show (fun t : ℝ ↦ q idx (Function.update z (Fin.natAdd p a.castSucc) t)) =
                  fun t ↦ q idx (Fin.append (splitLeft z) (Function.update (splitRight z) a.castSucc
                    t)) from funext fun _ ↦ by
                  conv_lhs => rw [← append_splitLeft_splitRight z, update_append_natAdd]]
              exact (hasDerivAt_partialDeriv_of_contDiffOn_one (isOpen_posUnitCube (d + 1))
                (hq_c1 idx (splitLeft z) hz.1) (splitRight z) hz.2 a.castSucc).differentiableAt
            ).restrict (isDefinable_cyl_Ioo hUgood_def) (cyl_subset_prod fun _ h ↦ h.1)⟩
          fun wu hwu ↦ by
            obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ a : Fin d,
                |partialDeriv a.castSucc (fun y ↦ q idx (Fin.append (splitLeft wu) y))
                  (Fin.snoc (splitRight wu) v)| ≤ B₀ := by
              by_contra hno; exact hwu.2 (Set.mem_iUnion.mpr ⟨idx, hwu.1.1, hwu.1.2, hno⟩)
            exact ⟨B₀, fun v hv a ↦ by
              rw [show Fin.snoc wu v = Fin.append (splitLeft wu) (Fin.snoc (splitRight wu) v) by
                rw [← snoc_append_eq, append_splitLeft_splitRight], hpd_eq]; exact hB₀ v hv a⟩
      let eSel := Fintype.equivFin (DerivIdx d r k n × Fin d)
      let Nsel := Fintype.card (DerivIdx d r k n × Fin d)
      let Gsel : (Fin (p + d) → ℝ) → Fin (Nsel + Nsel) → ℝ := fun wu ↦ Fin.append
        (fun c ↦ v_sel (eSel.symm c).1 (eSel.symm c).2 wu)
        (fun c ↦ (q (eSel.symm c).1 (Fin.snoc wu (v_sel (eSel.symm c).1 (eSel.symm c).2 wu)) +
          M + 1) / (2 * M + 2))
      have hGsel_def : D.IsDefinableMap Ugood Gsel := isDefinableMap_append
        ⟨hUgood_def, fun c ↦ hv_def (eSel.symm c).1 (eSel.symm c).2⟩
        ⟨hUgood_def, fun c ↦ by
          let idx := (eSel.symm c).1; let s₀ := (eSel.symm c).2
          exact (((((hq_def idx).comp_map (isDefinableMap_snoc
            ⟨hUgood_def, fun a ↦ IsDefinableFun.proj hUgood_def a⟩ (hv_def idx s₀)) fun wu hwu ↦ by
              change Fin.snoc wu (v_sel idx s₀ wu) ∈ Dom
              rw [show Fin.snoc wu (v_sel idx s₀ wu) = Fin.append (splitLeft wu)
                (Fin.snoc (splitRight wu) (v_sel idx s₀ wu)) by
                rw [← snoc_append_eq, append_splitLeft_splitRight]]
              exact ⟨by simpa using hwu.1.1,
                by simpa using snoc_mem_posUnitCube hwu.1.2 (hv_mem idx wu hwu s₀)⟩).add
            (IsDefinableFun.const hUgood_def M)).add (IsDefinableFun.const hUgood_def 1)).mul
            (IsDefinableFun.const hUgood_def (2 * M + 2)⁻¹)).congr fun _ _ ↦ by
              simp [idx, s₀, div_eq_mul_inv]⟩
      obtain ⟨K, Pl, θl, ηl, hPl_def, hθl_def, _, hθη, hcov⟩ :=
        exists_reparam_graph_of_IH IH (U := Ugood) (fun _ h ↦ h.1.2) hGsel_def fun wu hwu ↦
          mem_posUnitCube_iff.mpr fun k' ↦ Fin.addCases
            (fun c ↦ by simpa [Gsel, Fin.append_left] using hv_mem _ wu hwu _)
            (fun c ↦ by
              dsimp only [Gsel]; rw [Fin.append_right, show Fin.snoc wu (v_sel _ _ wu) =
                Fin.append (splitLeft wu) (Fin.snoc (splitRight wu) (v_sel _ _ wu)) by
                rw [← snoc_append_eq, append_splitLeft_splitRight]]
              have hqle := abs_le.mp ((hq_bd (eSel.symm c).1 (splitLeft wu) hwu.1.1 _
                (snoc_mem_posUnitCube hwu.1.2 (hv_mem (eSel.symm c).1 wu hwu (eSel.symm c).2))).1)
              exact ⟨div_pos (by linarith) (by linarith),
                (div_lt_one (by linarith)).mpr (by linarith)⟩) k'
      let Hl : Fin K → (Fin (p + (d + 1)) → ℝ) → (Fin n → ℝ) := fun l z ↦
        H (Fin.append (splitLeft z) (Fin.snoc
          (θl l (Fin.append (splitLeft z) (Fin.init (splitRight z)))) (splitRight z (Fin.last d))))
      change HasUniformReparameterization D r (d + 1) Y
      rw [show Y = Ybad ∪ ⋃ l ∈ (Finset.univ : Finset (Fin K)),
          {z | splitLeft z ∈ Pl l ∧ ∃ y ∈ posUnitCube (d + 1),
            Hl l (Fin.append (splitLeft z) y) = splitRight z} by
        ext z; constructor
        · rintro ⟨hwP, y, hy, hHy⟩
          let w := splitLeft z; let wu := Fin.append w (Fin.init y)
          by_cases hB : wu ∈ Ball
          · left; obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp hB
            exact ⟨y, Set.mem_iUnion.mpr ⟨idx,
              by rw [append_eq_snoc_init, Fin.init_snoc]; exact hidx,
              by rw [append_eq_snoc_init, snoc_last_add]; exact (mem_posUnitCube_iff.mp hy) _⟩, hHy⟩
          · right
            obtain ⟨l, hlw, t, ht, hθeq, _⟩ := hcov w (Fin.init y)
              ⟨⟨by simpa [wu] using hwP, by simpa [wu] using init_mem_posUnitCube hy⟩,
                by simpa [wu] using hB⟩
            exact Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, hlw, Fin.snoc t (y (Fin.last d)),
              snoc_mem_posUnitCube ht ((mem_posUnitCube_iff.mp hy) (Fin.last d)), by
                simp only [Hl, w, splitLeft_append, splitRight_append, Fin.init_snoc, Fin.snoc_last,
                  hθeq, Fin.snoc_init_self, hHy]⟩
        · rintro (⟨y, hyB, hHy⟩ | hgood)
          · have hyD := hBcylAll_sub hyB
            simp only [Dom, mem_ofPred_eq, splitLeft_append, splitRight_append] at hyD
            exact ⟨hyD.1, y, hyD.2, hHy⟩
          · obtain ⟨l, _, hlw, y, hy, hHly⟩ := Set.mem_iUnion₂.mp hgood
            have hmem := ((hθη l (splitLeft z) hlw).2.2 (Fin.init y) (init_mem_posUnitCube hy)).1
            exact ⟨by simpa [splitLeft_append] using hmem.1.1,
              Fin.snoc (θl l (Fin.append (splitLeft z) (Fin.init y))) (y (Fin.last d)),
              snoc_mem_posUnitCube (by simpa [splitRight_append] using hmem.1.2)
                ((mem_posUnitCube_iff.mp hy) (Fin.last d)),
              by simpa only [Hl, splitLeft_append, splitRight_append] using hHly⟩]
      refine hYbad_reparam.union (HasUniformReparameterization.biUnion_finset Finset.univ fun l _ ↦
        hasUniformReparam_of_hasTupleBound IH s (k + 1) (by omega)
          (max M ((3 : ℝ) ^ d * (d : ℝ) * (3 * M + 2)) * (max 1 ((d : ℝ) * (2 : ℝ) ^ r)) ^ r)
          (by have := hM.trans (le_max_left M ((3 : ℝ) ^ d * (d : ℝ) * (3 * M + 2)))
              have := one_le_pow₀ (n := r) (le_max_left (1 : ℝ) ((d : ℝ) * (2 : ℝ) ^ r))
              nlinarith)
          (Pl l) (hPl_def l) (Hl l) ?_ ?_ ?_)
      · have hDoml := (hPl_def l).prod (isDefinable_posUnitCube D (d + 1))
        exact hH_def.comp (isDefinableMap_append (isDefinableMap_splitLeft hDoml)
          (isDefinableMap_snoc ((hθl_def l).comp (isDefinableMap_projPd (hPl_def l)) fun z hz ↦
              ⟨by simpa [splitLeft_append] using hz.1,
                by simpa [splitRight_append] using init_mem_posUnitCube hz.2⟩)
            (IsDefinableFun.proj hDoml (Fin.natAdd p (Fin.last d))))) fun z hz ↦ by
          have hmem := ((hθη l (splitLeft z) hz.1).2.2 (Fin.init (splitRight z))
            (init_mem_posUnitCube hz.2)).1
          refine ⟨by simpa [splitLeft_append] using hmem.1.1, ?_⟩; rw [splitRight_append]
          exact snoc_mem_posUnitCube (by simpa [splitRight_append] using hmem.1.2)
            ((mem_posUnitCube_iff.mp hz.2) (Fin.last d))
      · intro w hw y hy
        have hmem := ((hθη l w hw).2.2 (Fin.init y) (init_mem_posUnitCube hy)).1
        simpa only [Hl, splitLeft_append, splitRight_append] using
          hH_cube w (by simpa [splitLeft_append] using hmem.1.1) _
            (snoc_mem_posUnitCube (by simpa [splitRight_append] using hmem.1.2)
              ((mem_posUnitCube_iff.mp hy) (Fin.last d)))
      · intro w hw i; obtain ⟨hθ_bd, hη_bd, hmem_all⟩ := hθη l w hw
        have hwP : w ∈ P := by simpa [splitLeft_append] using (hmem_all (fun _ ↦ 1 / 2)
          (mem_posUnitCube_iff.mpr fun _ ↦ by norm_num)).1.1.1
        let θ : (Fin d → ℝ) → (Fin d → ℝ) := fun t ↦ θl l (Fin.append w t)
        have hθ_maps : MapsTo θ (posUnitCube d) (posUnitCube d) := fun t ht ↦ by
          simpa [θ, splitRight_append] using (hmem_all t ht).1.1.2
        rw [show (fun y : Fin (d + 1) → ℝ ↦ Hl l (Fin.append w y) i) =
            fun y ↦ H (Fin.append w (Fin.snoc (θ (Fin.init y)) (y (Fin.last d)))) i from
          funext fun y ↦ by simp [Hl, θ, splitLeft_append, splitRight_append]]
        refine hasTupleBound_comp_left (by linarith) (hH_bd w hwP i) hθ_bd hθ_maps
          fun m τ hm hτ p₀ z hz ↦ ?_
        let idx : DerivIdx d r k n := (i, ⟨⟨m, by omega⟩, ⟨τ, hτ⟩⟩)
        let g : (Fin (d + 1) → ℝ) → ℝ := fun y ↦ q idx (Fin.append w y)
        rw [show iterPartial τ (fun y ↦ H (Fin.append w y) i) = g from
          funext fun y ↦ by simp [g, q, idx, splitLeft_append, splitRight_append]]
        let vs : Fin d → (Fin d → ℝ) → ℝ := fun s₀ t ↦
          ηl l (Fin.append w t) (Fin.castAdd Nsel (eSel (idx, s₀)))
        let ws : Fin d → (Fin d → ℝ) → ℝ := fun s₀ t ↦
          (2 * M + 2) * ηl l (Fin.append w t) (Fin.natAdd Nsel (eSel (idx, s₀))) - (M + 1)
        have hr1 : 1 ≤ r := by omega
        have hη_cd := (isSmoothBoundedParam_iff.mp hη_bd).1
        have hpd_η : ∀ (j₀ : Fin (Nsel + Nsel)) (u : Fin d → ℝ), u ∈ posUnitCube d →
            ∀ p' : Fin d, |partialDeriv p' (fun t ↦ ηl l (Fin.append w t) j₀) u| ≤ 1 :=
          fun j₀ u hu p' ↦ by
            simpa only [iterPartial_succ, iterPartial_zero, Matrix.cons_val_zero] using
              abs_iterPartial_le_of_isSmoothBoundedParam hη_bd hr1 ![p'] hu j₀
        have hvs_eq : ∀ (s₀ : Fin d) (t : Fin d → ℝ), t ∈ posUnitCube d →
            vs s₀ t = v_sel idx s₀ (Fin.append w (θ t)) := fun s₀ t ht ↦ by
          have hc := congrFun (hmem_all t ht).2 (Fin.castAdd Nsel (eSel (idx, s₀)))
          dsimp only [Gsel] at hc; rw [Fin.append_left] at hc
          simpa [vs, θ, Equiv.symm_apply_apply] using hc
        have hws_eq : ∀ (s₀ : Fin d) (t : Fin d → ℝ), t ∈ posUnitCube d →
            g (Fin.snoc (θ t) (vs s₀ t)) = ws s₀ t := fun s₀ t ht ↦ by
          have hc := congrFun (hmem_all t ht).2 (Fin.natAdd Nsel (eSel (idx, s₀)))
          dsimp only [Gsel] at hc; rw [Fin.append_right] at hc
          simp only [Equiv.symm_apply_apply] at hc; dsimp only [ws, g]
          rw [hc, snoc_append_eq, ← hvs_eq s₀ t ht, mul_div_cancel₀ _ (by linarith)]; ring
        refine abs_partialDeriv_comp_phi_le_of_greedy (by linarith) (hq_c1 idx w hwP)
          (fun y hy ↦ (hq_bd idx w hwP y hy).2)
          ((isSmoothBoundedParam_iff.mp hθ_bd).1.of_le (by exact_mod_cast hr1)) hθ_maps
          (fun s₀ ↦ (contDiffOn_pi.mp hη_cd _).of_le (by exact_mod_cast hr1))
          (fun s₀ t ht ↦ hvs_eq s₀ t ht ▸ hv_mem idx (Fin.append w (θ t)) (hmem_all t ht).1 s₀)
          (fun s₀ u hu p' ↦ hpd_η _ u hu p')
          (fun s₀ u hu p' ↦ by
            rw [partialDeriv_congr_open (isOpen_posUnitCube d) p' (hws_eq s₀) hu]
            have hdw : partialDeriv p' (ws s₀) u = (2 * M + 2) * partialDeriv p'
                (fun t ↦ ηl l (Fin.append w t) (Fin.natAdd Nsel (eSel (idx, s₀)))) u :=
              (((hasDerivAt_partialDeriv_of_contDiffOn_one (isOpen_posUnitCube d)
                ((contDiffOn_pi.mp hη_cd _).of_le (by exact_mod_cast hr1)) u hu p').const_mul
                (2 * M + 2)).sub_const (M + 1)).deriv
            rw [hdw, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * M + 2)]
            exact (mul_le_mul_of_nonneg_left (hpd_η _ u hu p') (by linarith)).trans_eq (mul_one _))
          (fun u hu v hv z' ↦ by
            have hgr := hv_greedy idx (Fin.append w (θ u)) (hmem_all u hu).1 v hv z'
            simp only [snoc_append_eq, hpd_eq] at hgr; convert hgr using 2
            · congr 1; funext s₀; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hvsu := hvs_eq s₀ u hu; dsimp only [vs] at hvsu; rw [← hvsu]) p₀ hz

/-! ### Section 4: Outer Inductive Step and Main Multivariate Reparameterization Theorem -/

private lemma hasUniformReparam_of_oneDimPiece {D : OMinimalStructure} {d r p n : ℕ}
    (IH : ∀ (r p n : ℕ) {X : Set (Fin (p + n) → ℝ)}, D.IsDefinable X → HasFiberDimLe D d X →
      (∀ (w : Fin p → ℝ) (y : Fin n → ℝ), Fin.append w y ∈ X → y ∈ posUnitCube n) →
      HasUniformReparameterization D r d X)
    {Q : Set (Fin (p + d) → ℝ)} (hQ_cube : ∀ wu ∈ Q, splitRight wu ∈ posUnitCube d)
    {Φ : (Fin (p + (d + 1)) → ℝ) → (Fin n → ℝ)}
    (hΦ_def : D.IsDefinableMap
      {z : Fin (p + (d + 1)) → ℝ | Fin.init z ∈ Q ∧ z (Fin.last (p + d)) ∈ Ioo (0 : ℝ) 1} Φ)
    (hΦ_bd : ∀ wu ∈ Q, IsSmoothBoundedParam r 1 (fun t : Fin 1 → ℝ ↦ Φ (Fin.snoc wu (t 0))))
    (hΦ_cube : ∀ wu ∈ Q, ∀ v ∈ Ioo (0 : ℝ) 1, Φ (Fin.snoc wu v) ∈ posUnitCube n) :
    HasUniformReparameterization D r (d + 1) {z : Fin (p + n) → ℝ | ∃ y : Fin (d + 1) → ℝ,
      Fin.append (splitLeft z) (Fin.init y) ∈ Q ∧ y (Fin.last d) ∈ Ioo (0 : ℝ) 1 ∧
      Φ (Fin.append (splitLeft z) y) = splitRight z} := by
  classical
  let Dom : Set (Fin (p + (d + 1)) → ℝ) :=
    {z | Fin.init z ∈ Q ∧ z (Fin.last (p + d)) ∈ Ioo (0 : ℝ) 1}
  obtain ⟨𝒟, h𝒟, hcompat, _, hcellFun⟩ := exists_cellPartition_smooth_fin_nat (D := D) r {Dom}
    (fun _ hA ↦ (Finset.mem_singleton.mp hA) ▸ hΦ_def.1) (fun _ : Fin n ↦ Dom) (fun i z ↦ Φ z i)
    (fun i ↦ hΦ_def.2 i)
  have hDom_eq := biUnion_filter_cellPartition h𝒟 hcompat
  rw [show {z : Fin (p + n) → ℝ | ∃ y : Fin (d + 1) → ℝ,
      Fin.append (splitLeft z) (Fin.init y) ∈ Q ∧ y (Fin.last d) ∈ Ioo (0 : ℝ) 1 ∧
      Φ (Fin.append (splitLeft z) y) = splitRight z} =
      ⋃ E ∈ 𝒟.filter (· ⊆ Dom), {z : Fin (p + n) → ℝ | ∃ y : Fin (d + 1) → ℝ,
        Fin.append (splitLeft z) y ∈ E ∧ Φ (Fin.append (splitLeft z) y) = splitRight z} by
    ext z; constructor
    · rintro ⟨y, hyQ, hyv, hΦy⟩
      have hyDom : Fin.append (splitLeft z) y ∈ Dom :=
        ⟨by rw [append_eq_snoc_init, Fin.init_snoc]; exact hyQ,
         by rw [append_eq_snoc_init, snoc_last_add]; exact hyv⟩
      rw [hDom_eq] at hyDom; obtain ⟨E, hE, hyE⟩ := Set.mem_iUnion₂.mp hyDom
      exact Set.mem_iUnion₂.mpr ⟨E, hE, y, hyE, hΦy⟩
    · intro hz; obtain ⟨E, hE, y, hyE, hΦy⟩ := Set.mem_iUnion₂.mp hz
      have hyDom := (Finset.mem_filter.mp hE).2 hyE; rw [append_eq_snoc_init] at hyDom
      exact ⟨y, by simpa using hyDom.1, by simpa using hyDom.2, hΦy⟩]
  refine HasUniformReparameterization.biUnion_finset (𝒟.filter (· ⊆ Dom)) fun E hE ↦ ?_
  obtain ⟨hE𝒟, hEDom⟩ := Finset.mem_filter.mp hE; obtain ⟨τE, hEcell⟩ := h𝒟.1 E hE𝒟
  have hΦE_def : D.IsDefinableMap E Φ :=
    ⟨hEcell.isDefinable, fun i ↦ (hΦ_def.2 i).restrict hEcell.isDefinable hEDom⟩
  by_cases hdimE : (CellType.rightSuffix (p := p) (n := d + 1) τE).dim ≤ d
  · refine (IH r p n (isDefinable_fiberImage hΦE_def)
      (HasFiberDimLe.image_of_isDefinableMap (hasFiberDimLe_of_isSmoothCell hEcell hdimE) hΦE_def)
      fun w y ⟨t, htE, hEq⟩ ↦ ?_).mono_dim (Nat.le_succ d)
    simp only [splitLeft_append, splitRight_append] at htE hEq; have htDom := hEDom htE; rw [← hEq]
    rw [append_eq_snoc_init] at htDom ⊢; exact hΦ_cube _ (by simpa using htDom.1) _ (by simpa using
      htDom.2)
  · have hdim_eq : (CellType.rightSuffix (p := p) (n := d + 1) τE).dim = d + 1 := by
      have := (CellType.rightSuffix (p := p) (n := d + 1) τE).dim_le; omega
    obtain ⟨τ', E', a, b, hE', ha, hb, hab, hE_eq⟩ :=
      isSmoothCell_bandBounded_of_dim_eq hEcell hdim_eq fun z hz ↦ (hEDom hz).2
    have hE'Q : E' ⊆ Q := fun wu hwu ↦ by
      have hmid : Fin.snoc wu ((a wu + b wu) / 2) ∈ E := by
        rw [hE_eq]; exact ⟨by simp [hwu],
          by rw [Fin.init_snoc, snoc_last_add]; linarith [(hab wu hwu).2.1],
          by rw [Fin.init_snoc, snoc_last_add]; linarith [(hab wu hwu).2.1]⟩
      simpa using (hEDom hmid).1
    let Gab : (Fin (p + d) → ℝ) → Fin 2 → ℝ := fun wu ↦ ![(a wu + 1) / 3, (b wu + 1) / 3]
    obtain ⟨K, P₂, θ₂, η₂, hP₂_def, hθ₂_def, hη₂_def, hθη, hcov⟩ := exists_reparam_graph_of_IH IH
      (fun wu hwu ↦ hQ_cube wu (hE'Q hwu)) (G := Gab) ⟨hE'.isDefinable, fun j ↦ by
        fin_cases j
        · exact ((ha.1.add (IsDefinableFun.const hE'.isDefinable 1)).mul
            (IsDefinableFun.const hE'.isDefinable (3 : ℝ)⁻¹)).congr fun _ _ ↦ by
              simp [Gab, div_eq_mul_inv]
        · exact ((hb.1.add (IsDefinableFun.const hE'.isDefinable 1)).mul
            (IsDefinableFun.const hE'.isDefinable (3 : ℝ)⁻¹)).congr fun _ _ ↦ by
              simp [Gab, div_eq_mul_inv]⟩
      fun wu hwu ↦ mem_posUnitCube_iff.mpr fun j ↦ by
        obtain ⟨ha0, hab', hb1⟩ :=
          hab wu hwu; fin_cases j <;> simp [Gab] <;> constructor <;> linarith
    let α₂ : Fin K → (Fin (p + d) → ℝ) → ℝ := fun l wu ↦ 3 * η₂ l wu 0 - 1
    let β₂ : Fin K → (Fin (p + d) → ℝ) → ℝ := fun l wu ↦ 3 * η₂ l wu 1 - 1
    let ψ₂ : Fin K → (Fin (p + (d + 1)) → ℝ) → (Fin (d + 1) → ℝ) := fun l z ↦
      let wu := Fin.append (splitLeft z) (Fin.init (splitRight z))
      Fin.snoc (θ₂ l wu) (α₂ l wu + (β₂ l wu - α₂ l wu) * splitRight z (Fin.last d))
    let Hl : Fin K → (Fin (p + (d + 1)) → ℝ) → (Fin n → ℝ) :=
      fun l z ↦ Φ (Fin.append (splitLeft z) (ψ₂ l z))
    have hθ₂_mem : ∀ (l : Fin K) (w : Fin p → ℝ), w ∈ P₂ l → ∀ t ∈ posUnitCube d,
        Fin.append w (θ₂ l (Fin.append w t)) ∈ E' ∧
        α₂ l (Fin.append w t) = a (Fin.append w (θ₂ l (Fin.append w t))) ∧
        β₂ l (Fin.append w t) = b (Fin.append w (θ₂ l (Fin.append w t))) := fun l w hw t ht ↦ by
      obtain ⟨hE'm, hη⟩ := (hθη l w hw).2.2 t ht
      have h0 := congrFun hη 0; have h1 := congrFun hη 1
      simp only [Gab, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact ⟨hE'm, by dsimp only [α₂]; rw [h0]; ring, by dsimp only [β₂]; rw [h1]; ring⟩
    have hψ₂_mem : ∀ (l : Fin K) (w : Fin p → ℝ), w ∈ P₂ l → ∀ y ∈ posUnitCube (d + 1),
        Fin.append w (ψ₂ l (Fin.append w y)) ∈ E := fun l w hw y hy ↦ by
      obtain ⟨hE'm, hα, hβ⟩ := hθ₂_mem l w hw (Fin.init y) (init_mem_posUnitCube hy)
      obtain ⟨_, hab', _⟩ := hab _ hE'm; obtain ⟨hv0, hv1⟩ :=
        (mem_posUnitCube_iff.mp hy) (Fin.last d)
      rw [hE_eq]; dsimp only [ψ₂]; simp only [splitLeft_append, splitRight_append]
      rw [← snoc_append_eq]
      exact ⟨by simpa using hE'm, by rw [Fin.init_snoc, snoc_last_add, hα, hβ]; nlinarith,
        by rw [Fin.init_snoc, snoc_last_add, hα, hβ]; nlinarith⟩
    rw [show {z : Fin (p + n) → ℝ | ∃ y : Fin (d + 1) → ℝ,
        Fin.append (splitLeft z) y ∈ E ∧ Φ (Fin.append (splitLeft z) y) = splitRight z} =
        ⋃ l ∈ (Finset.univ : Finset (Fin K)), {z : Fin (p + n) → ℝ |
          splitLeft z ∈ P₂ l ∧ ∃ y ∈ posUnitCube (d + 1),
            Hl l (Fin.append (splitLeft z) y) = splitRight z} by
      ext z; constructor
      · rintro ⟨y, hyE, hΦy⟩
        have hyE' := hyE; rw [hE_eq, append_eq_snoc_init] at hyE'
        let w := splitLeft z; let u := Fin.init y; let v := y (Fin.last d)
        obtain ⟨h1', h2', h3'⟩ := hyE'
        rw [Fin.init_snoc] at h1' h2' h3'; rw [snoc_last_add] at h2' h3'
        obtain ⟨l, hlw, t, ht, hθeq, hηeq⟩ := hcov w u h1'
        have hαeq : α₂ l (Fin.append w t) = a (Fin.append w u) := by
          have h0 := congrFun hηeq 0; simp only [Gab, Matrix.cons_val_zero] at h0
          dsimp only [α₂]; rw [h0]; ring
        have hβeq : β₂ l (Fin.append w t) = b (Fin.append w u) := by
          have h1 := congrFun hηeq 1; simp only [Gab, Matrix.cons_val_one,
            Matrix.cons_val_zero] at h1
          dsimp only [β₂]; rw [h1]; ring
        have hden : 0 < b (Fin.append w u) - a (Fin.append w u) := by linarith
        refine Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, hlw,
          Fin.snoc t ((v - a (Fin.append w u)) / (b (Fin.append w u) - a (Fin.append w u))),
          snoc_mem_posUnitCube ht ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩,
          ?_⟩
        dsimp only [Hl, ψ₂]; simp only [w, splitLeft_append, splitRight_append, Fin.init_snoc,
          Fin.snoc_last, hθeq, hαeq, hβeq]
        rw [mul_div_cancel₀ _ hden.ne', add_sub_cancel, show Fin.snoc u v = y from
          Fin.snoc_init_self y]; exact hΦy
      · intro hz; obtain ⟨l, _, hlw, y, hy, hHy⟩ := Set.mem_iUnion₂.mp hz
        exact ⟨ψ₂ l (Fin.append (splitLeft z) y), hψ₂_mem l (splitLeft z) hlw y hy,
          by simpa only [Hl, splitLeft_append] using hHy⟩]
    refine HasUniformReparameterization.biUnion_finset Finset.univ fun l _ ↦
      hasUniformReparam_of_hasTupleBound IH r 0 (by omega) 1 le_rfl (P₂ l) (hP₂_def l) (Hl l)
        ?_ ?_ ?_
    · have hDoml := (hP₂_def l).prod (isDefinable_posUnitCube D (d + 1))
      have hpm : MapsTo (fun z : Fin (p + (d + 1)) → ℝ ↦
            Fin.append (splitLeft z) (Fin.init (splitRight z)))
          {z | splitLeft z ∈ P₂ l ∧ splitRight z ∈ posUnitCube (d + 1)}
          {z | splitLeft z ∈ P₂ l ∧ splitRight z ∈ posUnitCube d} := fun z hz ↦
        ⟨by simpa [splitLeft_append] using hz.1,
          by simpa [splitRight_append] using init_mem_posUnitCube hz.2⟩
      have hηl := fun j : Fin 2 ↦ ((IsDefinableFun.const hDoml 3).mul
        (((hη₂_def l).2 j).comp_map (isDefinableMap_projPd (hP₂_def l)) hpm)).sub
        (IsDefinableFun.const hDoml 1)
      exact hΦE_def.comp (isDefinableMap_append (isDefinableMap_splitLeft hDoml)
        (isDefinableMap_snoc ((hθ₂_def l).comp (isDefinableMap_projPd (hP₂_def l)) hpm)
          ((hηl 0).add (((hηl 1).sub (hηl 0)).mul
            (IsDefinableFun.proj hDoml (Fin.natAdd p (Fin.last d))))))) fun z hz ↦ by
        simpa [append_splitLeft_splitRight] using hψ₂_mem l (splitLeft z) hz.1 (splitRight z) hz.2
    · intro w hw y hy; have hDom_m := hEDom (hψ₂_mem l w hw y hy)
      dsimp only [Hl]; rw [splitLeft_append]; rw [append_eq_snoc_init] at hDom_m ⊢
      exact hΦ_cube _ (by simpa using hDom_m.1) _ (by simpa using hDom_m.2)
    · intro w hw i
      have hinit_cd : ContDiffOn ℝ (r : WithTop ℕ∞) (Fin.init : (Fin (d + 1) → ℝ) → Fin d → ℝ)
          (posUnitCube (d + 1)) := contDiffOn_pi.mpr fun j ↦
        (Real.OMinimalStructure.contDiff_coord j.castSucc).contDiffOn.of_le le_top
      have hθ_init := (isSmoothBoundedParam_iff.mp (hθη l w hw).1).1.comp hinit_cd
        fun _ hy ↦ init_mem_posUnitCube hy
      have hη_init := (isSmoothBoundedParam_iff.mp (hθη l w hw).2.1).1.comp hinit_cd
        fun _ hy ↦ init_mem_posUnitCube hy
      have hlin : ∀ j : Fin 2, ContDiffOn ℝ (r : WithTop ℕ∞)
          (fun y : Fin (d + 1) → ℝ ↦ 3 * η₂ l (Fin.append w (Fin.init y)) j - 1)
          (posUnitCube (d + 1)) :=
        fun j ↦ (contDiffOn_const.mul (contDiffOn_pi.mp hη_init j)).sub contDiffOn_const
      have hHl_cd : ContDiffOn ℝ (r : WithTop ℕ∞)
          (fun y : Fin (d + 1) → ℝ ↦ Hl l (Fin.append w y) i) (posUnitCube (d + 1)) :=
        ((IsSmoothCell.isCellFunOn_fiber_left (hcellFun E hE𝒟 τE hEcell i hEDom) w).contDiffOn.comp
          (contDiffOn_pi.mpr fun k' ↦ Fin.lastCases
            (((hlin 0).add (((hlin 1).sub (hlin 0)).mul
              ((Real.OMinimalStructure.contDiff_coord (Fin.last d)).contDiffOn.of_le le_top))).congr
              fun _ _ ↦ by simp [ψ₂, α₂, β₂, splitLeft_append, splitRight_append])
            (fun j ↦ by
              simpa [ψ₂, splitLeft_append, splitRight_append] using contDiffOn_pi.mp hθ_init j) k')
          (fun y hy ↦ hψ₂_mem l w hw y hy)).congr fun _ _ ↦ by simp [Hl, splitLeft_append]
      refine hasTupleBound_iff.mpr ⟨hHl_cd, fun q σ hqr hσ0 z hz ↦ ?_⟩
      let u := Fin.init z; let v := z (Fin.last d)
      have hu := init_mem_posUnitCube hz; have hv := (mem_posUnitCube_iff.mp hz) (Fin.last d)
      rw [← Fin.snoc_init_self z, iterPartial_all_last_eq_iteratedDeriv σ hqr
        (eq_last_of_uCount_eq_zero (Nat.le_zero.mp hσ0)) hHl_cd u hu v hv]
      obtain ⟨hE'm, hα, hβ⟩ := hθ₂_mem l w hw u hu; obtain ⟨ha0, hab', hb1⟩ := hab _ hE'm
      let wu := Fin.append w (θ₂ l (Fin.append w u)); let a₀ := a wu; let c₀ := b wu - a wu
      have hslice : (fun s : ℝ ↦ Hl l (Fin.append w (Fin.snoc u s)) i) =
          fun s : ℝ ↦ Φ (Fin.snoc wu (a₀ + c₀ * s)) i := funext fun s ↦ by
        dsimp only [Hl, ψ₂]
        simp only [splitLeft_append, splitRight_append, Fin.init_snoc, Fin.snoc_last, hα, hβ]
        rw [← snoc_append_eq]
      have hPhi_cd1 : ContDiffOn ℝ (r : WithTop ℕ∞) (fun s : ℝ ↦ Φ (Fin.snoc wu s) i) (Ioo 0 1) :=
        (contDiffOn_pi.mp (isSmoothBoundedParam_iff.mp (hΦ_bd wu (hE'Q hE'm))).1 i).comp
          (contDiffOn_pi.mpr fun _ ↦ contDiffOn_id) fun _ hs ↦ mem_posUnitCube_iff.mpr fun _ ↦ hs
      have haff : a₀ + c₀ * v ∈ Ioo (0 : ℝ) 1 :=
        ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩
      rw [hslice, iteratedDeriv_comp_affine hPhi_cd1 q hqr v haff, abs_mul, abs_pow,
        abs_of_pos (by linarith : 0 < c₀)]
      exact (mul_le_mul (pow_le_one₀ (by linarith) (by linarith))
        (abs_iteratedDeriv_le_of_isSmoothBoundedParam_one (hΦ_bd wu (hE'Q hE'm)) hqr haff i)
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma exists_uniform_reparam_succ_step {D : OMinimalStructure} {d : ℕ}
    (IH : ∀ (r p n : ℕ) {X : Set (Fin (p + n) → ℝ)}, D.IsDefinable X → HasFiberDimLe D d X →
      (∀ (w : Fin p → ℝ) (y : Fin n → ℝ), Fin.append w y ∈ X → y ∈ posUnitCube n) →
      HasUniformReparameterization D r d X)
    (r p n : ℕ) {X : Set (Fin (p + n) → ℝ)} (hX : D.IsDefinable X)
    (hdim : HasFiberDimLe D (d + 1) X)
    (hcube : ∀ (w : Fin p → ℝ) (y : Fin n → ℝ), Fin.append w y ∈ X → y ∈ posUnitCube n) :
    HasUniformReparameterization D r (d + 1) X := by
  classical
  obtain ⟨𝒟, h𝒟, hcompat⟩ := exists_cellPartition_smooth_nat (D := D) 0 {X}
    (fun _ hA ↦ (Finset.mem_singleton.mp hA) ▸ hX)
  rw [biUnion_filter_cellPartition h𝒟 hcompat]
  refine HasUniformReparameterization.biUnion_finset (𝒟.filter (· ⊆ X)) fun C hC ↦ ?_
  obtain ⟨hC𝒟, hCX⟩ := Finset.mem_filter.mp hC
  obtain ⟨τ, hCcell⟩ := h𝒟.1 C hC𝒟; obtain ⟨z₀, hz₀⟩ := hCcell.nonempty
  let σ : CellType n := CellType.rightSuffix (p := p) (n := n) τ
  have hσ_le : σ.dim ≤ d + 1 := (hasFiberDimLe_iff.mp hdim) (splitLeft z₀) σ _
    (hCcell.fiber_left (splitLeft z₀)
      ⟨splitRight z₀, by simpa [append_splitLeft_splitRight] using hz₀⟩) fun _ hy ↦ hCX hy
  by_cases hle : σ.dim ≤ d
  · exact (IH r p n hCcell.isDefinable (hasFiberDimLe_of_isSmoothCell hCcell hle)
      fun w y hy ↦ hcube w y (hCX hy)).mono_dim (Nat.le_succ d)
  · have hdim_eq : σ.dim = d + 1 := by omega
    let kCoord : Fin (d + 1) → Fin n := fun i ↦ σ.coordIdx (Fin.cast hdim_eq.symm i)
    let S : Set (Fin ((p + (d + 1)) + n) → ℝ) :=
      {u | Fin.append (splitLeft (p := p) (n := d + 1) (splitLeft u)) (splitRight u) ∈ C ∧
        ∀ i : Fin (d + 1), splitRight u (kCoord i) =
          splitRight (p := p) (n := d + 1) (splitLeft u) i}
    have hS_def : D.IsDefinable S := by
      let idx : Fin (p + n) → Fin ((p + (d + 1)) + n) := Fin.addCases
        (fun a ↦ Fin.castAdd n (Fin.castAdd (d + 1) a)) (fun b ↦ Fin.natAdd (p + (d + 1)) b)
      exact ((hCcell.isDefinable.preimage_coord idx).of_eq (by
          ext u; change (u ∘ idx ∈ C) ↔ _
          refine iff_of_eq (congrArg (· ∈ C) (funext fun i ↦ Fin.addCases
            (fun _ ↦ by
              simp only [Function.comp_apply, idx, Fin.addCases_left, Fin.append_left]; rfl)
            (fun _ ↦ by
              simp only [Function.comp_apply, idx, Fin.addCases_right, Fin.append_right]; rfl)
            i))) :
          D.IsDefinable {u | Fin.append (splitLeft (p := p) (n := d + 1) (splitLeft u))
            (splitRight u) ∈ C}).inter
        ((IsDefinable.iInter_fin fun i : Fin (d + 1) ↦ IsDefinable.eq_coord D
            (Fin.natAdd (p + (d + 1)) (kCoord i)) (Fin.castAdd n (Fin.natAdd p i))).of_eq
          (by ext u; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; rfl) :
          D.IsDefinable {u | ∀ i : Fin (d + 1), splitRight u (kCoord i) =
            splitRight (p := p) (n := d + 1) (splitLeft u) i})
    let U : Set (Fin ((p + d) + 1) → ℝ) := {z | ∃ y : Fin n → ℝ, Fin.append z y ∈ S}
    obtain ⟨f, hf_univ, hf_mem⟩ := exists_definableMap_skolem hS_def
    have hf_prop : ∀ z ∈ U, Fin.append (splitLeft (p := p) (n := d + 1) z) (f z) ∈ C ∧
        ∀ i : Fin (d + 1), f z (kCoord i) = splitRight (p := p) (n := d + 1) z i :=
      fun z hz ↦ by simpa [S, splitLeft_append, splitRight_append] using hf_mem z hz
    obtain ⟨K, Q, Ψ, _, hΨ_def, hΨ_bd, hΨ_cov⟩ := hasUniformReparameterization_iff.mp
      (exists_uniform_reparam_oneDim_fun D r (p + d) n
        ⟨hS_def.exists_append, fun i ↦ (hf_univ.2 i).restrict hS_def.exists_append (subset_univ U)⟩
        (fun z hz ↦ by
          rw [last_eq_splitRight_last (p := p) (d := d) z, ← (hf_prop z hz).2 (Fin.last d)]
          exact (mem_posUnitCube_iff.mp (hcube _ _ (hCX (hf_prop z hz).1))) (kCoord (Fin.last d)))
        (fun z hz ↦ hcube _ _ (hCX (hf_prop z hz).1)))
    let Φ : Fin K → (Fin (p + (d + 1)) → ℝ) → (Fin n → ℝ) := fun j z ↦ Fin.tail (Ψ j z)
    rw [show C = ⋃ j ∈ (Finset.univ : Finset (Fin K)),
        {z : Fin (p + n) → ℝ | ∃ y : Fin (d + 1) → ℝ,
          Fin.append (splitLeft z) (Fin.init y) ∈ Q j ∧ y (Fin.last d) ∈ Ioo (0 : ℝ) 1 ∧
          Φ j (Fin.append (splitLeft z) y) = splitRight z} by
      ext z; constructor
      · intro hzC; let w := splitLeft z; let y := splitRight z
        have hwy : Fin.append w y ∈ C := by simpa [w, y, append_splitLeft_splitRight] using hzC
        let u : Fin d → ℝ := fun i ↦ y (kCoord i.castSucc); let s : ℝ := y (kCoord (Fin.last d))
        have hzU : Fin.snoc (Fin.append w u) s ∈ U := ⟨y,
          by simpa [splitLeft_append, snoc_append_eq] using hwy,
          fun i ↦ by simp only [splitLeft_append, splitRight_append, snoc_append_eq]
                     exact Fin.lastCases (by simp [s]) (fun _ ↦ by simp [u]) i⟩
        have hfy : f (Fin.snoc (Fin.append w u) s) = y := by
          obtain ⟨hfC, hfk⟩ := hf_prop _ hzU
          simp only [snoc_append_eq, splitLeft_append, splitRight_append] at hfC hfk
          rw [snoc_append_eq]
          exact (hCcell.fiber_left w ⟨y, hwy⟩).injOn_openProj hfC hwy (funext fun m ↦ by
            have hm := hfk (Fin.cast hdim_eq m)
            have hval : ∀ k : Fin (d + 1), Fin.snoc (α := fun _ ↦ ℝ) u s k = y (kCoord k) :=
              Fin.lastCases (by simp [s]) (fun _ ↦ by simp [u])
            exact hm.trans (hval (Fin.cast hdim_eq m)))
        obtain ⟨j, hjQ, t, ht, hΨeq⟩ := Set.mem_iUnion₂.mp (hΨ_cov (Fin.append w u)
          (a := Fin.cons s y) ⟨s, by simp only [splitLeft_append]; exact hzU,
            by simp [splitLeft_append, splitRight_append, hfy]⟩)
        refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, Fin.snoc u (t 0),
          by rw [Fin.init_snoc]; exact hjQ, by simpa using (mem_posUnitCube_iff.mp ht) 0, ?_⟩
        simpa [Φ, w, y, show Fin.append (Fin.append w u) t = Fin.append w (Fin.snoc u (t 0)) by
          rw [← snoc_eq_append_one, snoc_append_eq]] using congrArg Fin.tail hΨeq
      · intro hz; obtain ⟨j, _, y, hyQ, hyv, hΦy⟩ := Set.mem_iUnion₂.mp hz
        let wu : Fin (p + d) → ℝ := Fin.append (splitLeft z) (Fin.init y)
        obtain ⟨s, hsU, hΨs⟩ := (hΨ_bd j wu hyQ).2 (mem_posUnitCube_iff.mpr fun _ ↦ hyv)
        simp only [splitLeft_append, splitRight_append] at hsU hΨs
        have htail : Φ j (Fin.append (splitLeft z) y) = f (Fin.snoc wu s) := by
          dsimp only [Φ]; rw [← show Fin.append wu (fun _ : Fin 1 ↦ y (Fin.last d)) =
            Fin.append (splitLeft z) y by rw [← snoc_eq_append_one, ← append_eq_snoc_init], hΨs]
          simp
        have hfc := (hf_prop (Fin.snoc wu s) hsU).1
        rw [show splitLeft (p := p) (n := d + 1) (Fin.snoc wu s) = splitLeft z by
          dsimp only [wu]; rw [snoc_append_eq, splitLeft_append]] at hfc
        rw [← append_splitLeft_splitRight z, ← hΦy, htail]; exact hfc]
    refine HasUniformReparameterization.biUnion_finset Finset.univ fun j _ ↦
      hasUniformReparam_of_oneDimPiece IH (fun wu hwu ↦ ?_) ?_ ?_ ?_
    · obtain ⟨s, hsU, _⟩ := (hΨ_bd j wu hwu).2
        (x := fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (mem_posUnitCube_iff.mpr fun _ ↦ by norm_num)
      simp only [splitLeft_append] at hsU; refine mem_posUnitCube_iff.mpr fun a ↦ ?_
      rw [← show splitRight (p := p) (n := d + 1) (Fin.snoc wu s) a.castSucc = splitRight wu a by
        simpa [Fin.init_snoc, Fin.init] using
          (congrFun (splitRight_init (p := p) (d := d) (Fin.snoc wu s)) a).symm,
        ← (hf_prop (Fin.snoc wu s) hsU).2 a.castSucc]
      exact (mem_posUnitCube_iff.mp (hcube _ _ (hCX (hf_prop _ hsU).1))) (kCoord a.castSucc)
    · have hdom_eq : {z : Fin ((p + d) + 1) → ℝ | (fun a ↦ z (Fin.castAdd 1 a)) ∈ Q j ∧
            (fun b ↦ z (Fin.natAdd (p + d) b)) ∈ posUnitCube 1} =
          {z : Fin (p + (d + 1)) →
            ℝ | Fin.init z ∈ Q j ∧ z (Fin.last (p + d)) ∈ Ioo (0 : ℝ) 1} := by
        have h0 : Fin.natAdd (p + d) (0 : Fin 1) = Fin.last (p + d) := by ext; simp
        ext z; simp only [mem_ofPred_eq, mem_posUnitCube_iff]
        exact and_congr (iff_of_eq (congrArg (· ∈ Q j) (funext fun _ ↦ rfl)))
          ⟨fun h ↦ by simpa [h0] using h 0, fun h b ↦ by rw [Subsingleton.elim b 0]; simpa [h0]⟩
      exact ⟨hdom_eq ▸ (hΨ_def j).1, fun i ↦ (hdom_eq ▸ (hΨ_def j).2 i.succ).congr fun _ _ ↦ rfl⟩
    · intro wu hwu; obtain ⟨hcd, hder⟩ := isSmoothBoundedParam_iff.mp (hΨ_bd j wu hwu).1
      simp only [Φ, snoc_eq_append_one]
      exact isSmoothBoundedParam_iff.mpr ⟨contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mp hcd i.succ,
        fun q hqr x hx i ↦ hder q hqr x hx i.succ⟩
    · intro wu hwu v hv
      obtain ⟨s, hsU, hΨs⟩ := (hΨ_bd j wu hwu).2 (x := fun _ : Fin 1 ↦ v)
        (mem_posUnitCube_iff.mpr fun _ ↦ hv)
      simp only [splitLeft_append, splitRight_append] at hsU hΨs; dsimp only [Φ]
      rw [show Fin.snoc wu v = Fin.append wu (fun _ : Fin 1 ↦ v) from
        snoc_eq_append_one wu (fun _ : Fin 1 ↦ v), hΨs]
      simpa using hcube _ _ (hCX (hf_prop _ hsU).1)

/-- **Multivariate Uniform Definable $C^r$ Yomdin–Gromov Reparameterization Theorem**:
every `D`-definable family $X \subseteq \mathbb{R}^{p + n}$ of fiber dimension at most $m$ with
fibers contained in the open unit cube $(0, 1)^n$ admits a uniform definable $C^r$
$m$-reparameterization in `D`. -/
theorem exists_uniform_reparam (D : OMinimalStructure) (r m p n : ℕ)
    {X : Set (Fin (p + n) → ℝ)} (hX : D.IsDefinable X) (hdim : HasFiberDimLe D m X)
    (hcube : ∀ (w : Fin p → ℝ) (y : Fin n → ℝ), Fin.append w y ∈ X → y ∈ posUnitCube n) :
    HasUniformReparameterization D r m X := by
  induction m generalizing r p n with
  | zero => exact exists_uniform_reparam_zeroDim D r p n hX hdim hcube
  | succ d ih =>
      cases d with
      | zero => exact exists_uniform_reparam_oneDim D r p n hX hdim hcube
      | succ _ => exact exists_uniform_reparam_succ_step (fun r' p' n' _ h1 h2 h3 ↦
          ih r' p' n' h1 h2 h3) r p n hX hdim hcube

end OMinimalStructure

end PaperLib.Real
