module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplexTriangulation.Basic

import Mathlib.Analysis.Convex.Combination

/-!
# Standard Triangular $m$-Subdivisions of $\Delta^2$

Explicit construction of the standard triangular $m$-subdivision $\mathcal{T}_m$ ($1 \le m$) of
the $2$-simplex $\Delta^2 \subset \mathbb{R}^3$, its $\binom{m + 2}{2}$ grid vertices and
$\binom{m + 2}{2} - 3$ non-corner vertices, $\ell^\infty$-mesh bound
$\mathrm{mesh}(\mathcal{T}_m) \le 1 / m$, canonical $3$-coloring `stdTriangulationOwner`
assigning all three labels to every elementary triangle, and basic examples of Sperner and
non-Sperner labellings on $\mathcal{T}_1$.

## Main declarations

- `Geometry.stdGridPoint`, `Geometry.stdGridIndices`: barycentric grid points of resolution $m$ on
  $\Delta^2$ and the triangular index set $\{(i, j) \in \mathbb{N}^2 \mid i + j \le m\}$ of
  cardinality $\binom{m + 2}{2} = (m + 1)(m + 2) / 2$.
- `Geometry.stdUpTriangle`, `Geometry.stdDownTriangle`, `Geometry.stdTriangulation2D`: upward and
  downward elementary grid triangles and the finite geometric triangulation $\mathcal{T}_m$ ($1 \le
  m$) of $\Delta^2$.
- `Geometry.card_vertices_stdTriangulation2D`, `Geometry.card_vertices_stdTriangulation2D_eq_div`,
  `Geometry.card_nonCorner_vertices_stdTriangulation2D`, `Geometry.mesh_stdTriangulation2D_le`:
  vertex counts and $1 / m$ mesh bound for $\mathcal{T}_m$.
- `Geometry.stdGridOwner`, `Geometry.stdTriangulationOwner`,
  `Geometry.stdTriangulationOwner_image_elementaryTriangle`: canonical residue $3$-coloring
  assigning all three labels to every elementary triangle of $\mathcal{T}_m$.
- `Geometry.instNontrivialSimplexTriangulation2D`,
  `Geometry.odd_ncard_isPanchromatic_canonical_stdOne`,
  `Geometry.not_isSpernerLabelling_const_zero`, `Geometry.ncard_isPanchromatic_const_zero_stdOne`,
  `Geometry.exists_isSpernerLabelling`, `Geometry.exists_not_isSpernerLabelling`: basic examples
  of Sperner and non-Sperner labellings on $\mathcal{T}_1$.
-/

public section

namespace Geometry

section StandardTriangulation2D

/-- The $(i, j)$-th barycentric grid vertex of resolution $m$ on $\Delta^2$, with coordinates
$\bigl(\frac{m - i - j}{m}, \frac{i}{m}, \frac{j}{m}\bigr)$. -/
noncomputable def stdGridPoint (m i j : ℕ) : Fin 3 → ℝ :=
  ![((m - i - j : ℕ) : ℝ) / (m : ℝ), (i : ℝ) / (m : ℝ), (j : ℝ) / (m : ℝ)]

/-- Definitional equation for `Geometry.stdGridPoint`. -/
theorem stdGridPoint_def (m i j : ℕ) :
    stdGridPoint m i j =
      ![((m - i - j : ℕ) : ℝ) / (m : ℝ), (i : ℝ) / (m : ℝ), (j : ℝ) / (m : ℝ)] := by rfl

/-- Coordinate $0$ of `stdGridPoint m i j`. -/
@[simp, grind =]
theorem stdGridPoint_zero (m i j : ℕ) :
    stdGridPoint m i j 0 = ((m - i - j : ℕ) : ℝ) / (m : ℝ) := by rfl

/-- Coordinate $1$ of `stdGridPoint m i j`. -/
@[simp, grind =]
theorem stdGridPoint_one (m i j : ℕ) : stdGridPoint m i j 1 = (i : ℝ) / (m : ℝ) := by rfl

/-- Coordinate $2$ of `stdGridPoint m i j`. -/
@[simp, grind =]
theorem stdGridPoint_two (m i j : ℕ) : stdGridPoint m i j 2 = (j : ℝ) / (m : ℝ) := by rfl

/-- For $1 \le m$ and $i + j \le m$, `stdGridPoint m i j` lies in `stdSimplex2`. -/
theorem stdGridPoint_mem_stdSimplex2 {m i j : ℕ} (hm : 1 ≤ m) (hij : i + j ≤ m) :
    stdGridPoint m i j ∈ stdSimplex2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mem_stdSimplex2_iff]
  refine ⟨fun c ↦ by fin_cases c <;> exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rw [Fin.sum_univ_three, stdGridPoint_zero, stdGridPoint_one, stdGridPoint_two, ← add_div,
    ← add_div, show ((m - i - j : ℕ) : ℝ) + (i : ℝ) + (j : ℝ) = (m : ℝ) by
      exact_mod_cast (show (m - i - j : ℕ) + i + j = m by omega), div_self hm0]

/-- Corner `(0, 0)` of `stdGridPoint m` equals `simplexVertex 0` ($1 \le m$). -/
@[simp]
theorem stdGridPoint_zero_zero {m : ℕ} (hm : 1 ≤ m) : stdGridPoint m 0 0 = simplexVertex 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); ext c; fin_cases c <;> simp [hm0]

/-- Corner `(m, 0)` of `stdGridPoint m` equals `simplexVertex 1` ($1 \le m$). -/
@[simp]
theorem stdGridPoint_self_zero {m : ℕ} (hm : 1 ≤ m) : stdGridPoint m m 0 = simplexVertex 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); ext c; fin_cases c <;> simp [hm0]

/-- Corner `(0, m)` of `stdGridPoint m` equals `simplexVertex 2` ($1 \le m$). -/
@[simp]
theorem stdGridPoint_zero_self {m : ℕ} (hm : 1 ≤ m) : stdGridPoint m 0 m = simplexVertex 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); ext c; fin_cases c <;> simp [hm0]

/-- For $1 \le m$, `stdGridPoint m` is injective on `ℕ × ℕ`. -/
theorem stdGridPoint_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fun p : ℕ × ℕ ↦ stdGridPoint m p.1 p.2) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  exact Prod.ext (by exact_mod_cast (div_left_inj₀ hm0).mp (congrFun h 1))
    (by exact_mod_cast (div_left_inj₀ hm0).mp (congrFun h 2))

/-- The finite triangular index set $\{(i, j) \in \mathbb{N}^2 \mid i + j \le m\}$. -/
def stdGridIndices (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun p ↦ p.1 + p.2 ≤ m

/-- Definitional equation for `Geometry.stdGridIndices`. -/
theorem stdGridIndices_def (m : ℕ) :
    stdGridIndices m =
      (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun p ↦ p.1 + p.2 ≤ m := by rfl

/-- Membership in `stdGridIndices m` is equivalent to `p.1 + p.2 ≤ m`. -/
@[simp, grind =]
theorem mem_stdGridIndices_iff {m : ℕ} {p : ℕ × ℕ} :
    p ∈ stdGridIndices m ↔ p.1 + p.2 ≤ m := by
  simp only [stdGridIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

/-- For $1 \le m$, `stdGridPoint m` is injective on `stdGridIndices m`. -/
theorem stdGridPoint_injOn {m : ℕ} (hm : 1 ≤ m) :
    Set.InjOn (fun p : ℕ × ℕ ↦ stdGridPoint m p.1 p.2) (stdGridIndices m : Set (ℕ × ℕ)) :=
  (stdGridPoint_injective hm).injOn

/-- Cardinality of `stdGridIndices m`: `(m + 1) * (m + 2) / 2`. -/
theorem card_stdGridIndices (m : ℕ) :
    (stdGridIndices m).card = (m + 1) * (m + 2) / 2 := by
  suffices h2 : 2 * (stdGridIndices m).card = (m + 1) * (m + 2) by omega
  induction m with
  | zero =>
    rw [show stdGridIndices 0 = {(0, 0)} by
      ext ⟨i, j⟩; simp only [mem_stdGridIndices_iff, Finset.mem_singleton, Prod.mk.injEq]; omega]
    rfl
  | succ m ih =>
    let diag : Finset (ℕ × ℕ) := (Finset.range (m + 2)).image fun i ↦ (i, m + 1 - i)
    have hsplit : stdGridIndices (m + 1) = stdGridIndices m ∪ diag := by
      ext ⟨i, j⟩; simp only [Finset.mem_union, mem_stdGridIndices_iff, diag, Finset.mem_image,
        Finset.mem_range, Prod.mk.injEq]
      exact ⟨fun h ↦ if hle : i + j ≤ m then Or.inl hle else Or.inr ⟨i, by omega, rfl, by omega⟩,
        by rintro (h | ⟨k, hk, rfl, rfl⟩) <;> omega⟩
    have hdisj : Disjoint (stdGridIndices m) diag := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
      rw [mem_stdGridIndices_iff] at h1; obtain ⟨k, hk, hpair⟩ := Finset.mem_image.mp h2
      rw [Finset.mem_range] at hk; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_range]; linarith

/-- Binomial form of `card_stdGridIndices`: `(stdGridIndices m).card = Nat.choose (m + 2) 2`. -/
theorem card_stdGridIndices_eq_choose (m : ℕ) :
    (stdGridIndices m).card = Nat.choose (m + 2) 2 := by
  rw [card_stdGridIndices, Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega, mul_comm]

/-- The upward elementary triangle at grid index `(i, j)` (for `i + j < m`). -/
noncomputable def stdUpTriangle (m i j : ℕ) : Finset (Fin 3 → ℝ) :=
  {stdGridPoint m i j, stdGridPoint m (i + 1) j, stdGridPoint m i (j + 1)}

/-- Definitional equation for `Geometry.stdUpTriangle`. -/
theorem stdUpTriangle_def (m i j : ℕ) :
    stdUpTriangle m i j =
      {stdGridPoint m i j, stdGridPoint m (i + 1) j, stdGridPoint m i (j + 1)} := by rfl

/-- The downward elementary triangle at grid index `(i, j)` (for `i + j + 2 ≤ m`). -/
noncomputable def stdDownTriangle (m i j : ℕ) : Finset (Fin 3 → ℝ) :=
  {stdGridPoint m (i + 1) j, stdGridPoint m i (j + 1), stdGridPoint m (i + 1) (j + 1)}

/-- Definitional equation for `Geometry.stdDownTriangle`. -/
theorem stdDownTriangle_def (m i j : ℕ) :
    stdDownTriangle m i j =
      {stdGridPoint m (i + 1) j, stdGridPoint m i (j + 1), stdGridPoint m (i + 1) (j + 1)} := by rfl

private lemma stdGridPoint_ne {m a b c d : ℕ} (hm : 1 ≤ m) (h : a ≠ c ∨ b ≠ d) :
    stdGridPoint m a b ≠ stdGridPoint m c d := fun heq ↦ by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (stdGridPoint_injective hm heq)
  rcases h with h | h <;> exact h (by assumption)

private def IsStdTriangle (m : ℕ) (σ : Finset (Fin 3 → ℝ)) : Prop :=
  (∃ i j, i + j < m ∧ σ = stdUpTriangle m i j) ∨
    (∃ i j, i + j + 2 ≤ m ∧ σ = stdDownTriangle m i j)

private lemma isStdTriangle_card {m : ℕ} (hm : 1 ≤ m) {σ : Finset (Fin 3 → ℝ)}
    (hσ : IsStdTriangle m σ) : σ.card = 3 := by
  rcases hσ with ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩
  · simp [stdUpTriangle,
      stdGridPoint_ne hm (a := i) (b := j) (c := i + 1) (d := j) (Or.inl (by omega)),
      stdGridPoint_ne hm (a := i) (b := j) (c := i) (d := j + 1) (Or.inr (by omega)),
      stdGridPoint_ne hm (a := i + 1) (b := j) (c := i) (d := j + 1) (Or.inl (by omega))]
  · simp [stdDownTriangle,
      stdGridPoint_ne hm (a := i + 1) (b := j) (c := i) (d := j + 1) (Or.inl (by omega)),
      stdGridPoint_ne hm (a := i + 1) (b := j) (c := i + 1) (d := j + 1) (Or.inr (by omega)),
      stdGridPoint_ne hm (a := i) (b := j + 1) (c := i + 1) (d := j + 1) (Or.inl (by omega))]

private lemma affineIndependent_triple {a b c : Fin 3 → ℝ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c)
    (hlin : ∀ wa wb wc : ℝ, wa + wb + wc = 0 → wa • a + wb • b + wc • c = 0 →
      wa = 0 ∧ wb = 0 ∧ wc = 0) :
    AffineIndependent ℝ ((↑) : ({a, b, c} : Finset (Fin 3 → ℝ)) → (Fin 3 → ℝ)) := by
  classical
  rw [affineIndependent_iff]; intro s w hsum hcomb
  let W : (Fin 3 → ℝ) → ℝ := fun x ↦
    if hx : x ∈ ({a, b, c} : Finset (Fin 3 → ℝ)) then
      if ⟨x, hx⟩ ∈ s then w ⟨x, hx⟩ else 0 else 0
  have hWx : ∀ x : ({a, b, c} : Finset (Fin 3 → ℝ)),
      W x.1 = if x ∈ s then w x else 0 := fun x ↦ by simp only [W, x.2, ↓reduceDIte]
  have hW_sum : W a + W b + W c = 0 := by
    have h1 : ∑ x ∈ ({a, b, c} : Finset (Fin 3 → ℝ)), W x = ∑ i ∈ s, w i := by
      rw [← Finset.sum_attach ({a, b, c} : Finset (Fin 3 → ℝ)), Finset.attach_eq_univ]
      simp only [hWx, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ← add_assoc] at h1
    exact h1.trans hsum
  have hW_comb : W a • a + W b • b + W c • c = 0 := by
    have h1 : ∑ x ∈ ({a, b, c} : Finset (Fin 3 → ℝ)), W x • x =
        ∑ i ∈ s, w i • (i : Fin 3 → ℝ) := by
      rw [← Finset.sum_attach ({a, b, c} : Finset (Fin 3 → ℝ)), Finset.attach_eq_univ]
      have hWx' : ∀ x : ({a, b, c} : Finset (Fin 3 → ℝ)),
          W x.1 • x.1 = if x ∈ s then w x • (x : Fin 3 → ℝ) else 0 := fun x ↦ by
        rw [hWx x]; split_ifs <;> simp
      simp only [hWx', ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ← add_assoc] at h1
    exact h1.trans hcomb
  obtain ⟨hwa, hwb, hwc⟩ := hlin (W a) (W b) (W c) hW_sum hW_comb
  intro i hi; rw [← show W i.1 = w i by rw [hWx i]; simp [hi]]
  have himem := i.2; simp only [Finset.mem_insert, Finset.mem_singleton] at himem
  rcases himem with h | h | h <;> rw [h] <;> assumption

private lemma isStdTriangle_affineIndependent {m : ℕ} (hm : 1 ≤ m) {σ : Finset (Fin 3 → ℝ)}
    (hσ : IsStdTriangle m σ) : AffineIndependent ℝ ((↑) : ↥σ → (Fin 3 → ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases hσ with ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩
  · refine affineIndependent_triple (stdGridPoint_ne hm (Or.inl (by omega)))
      (stdGridPoint_ne hm (Or.inr (by omega))) (stdGridPoint_ne hm (Or.inl (by omega)))
      fun wa wb wc hsum hcomb ↦ ?_
    have h1 := congrArg (· * (m : ℝ)) (congrFun hcomb 1)
    have h2 := congrArg (· * (m : ℝ)) (congrFun hcomb 2)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, stdGridPoint_one,
      stdGridPoint_two, Nat.cast_add, Nat.cast_one, zero_mul] at h1 h2; field_simp [hm0] at h1 h2
    have hwb : wb = 0 := by linarith [show (wa + wb + wc) * (i : ℝ) = 0 by rw [hsum, zero_mul]]
    have hwc : wc = 0 := by linarith [show (wa + wb + wc) * (j : ℝ) = 0 by rw [hsum, zero_mul]]
    exact ⟨by linarith, hwb, hwc⟩
  · refine affineIndependent_triple (stdGridPoint_ne hm (Or.inl (by omega)))
      (stdGridPoint_ne hm (Or.inr (by omega))) (stdGridPoint_ne hm (Or.inl (by omega)))
      fun wa wb wc hsum hcomb ↦ ?_
    have h1 := congrArg (· * (m : ℝ)) (congrFun hcomb 1)
    have h2 := congrArg (· * (m : ℝ)) (congrFun hcomb 2)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, stdGridPoint_one,
      stdGridPoint_two, Nat.cast_add, Nat.cast_one, zero_mul] at h1 h2; field_simp [hm0] at h1 h2
    have hwb : wb = 0 := by
      linarith [show (wa + wb + wc) * ((i : ℝ) + 1) = 0 by rw [hsum, zero_mul]]
    have hwa : wa = 0 := by
      linarith [show (wa + wb + wc) * ((j : ℝ) + 1) = 0 by rw [hsum, zero_mul]]
    exact ⟨hwa, hwb, by linarith⟩

private lemma convex_combo_three_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hconv : Convex ℝ S) {a b c : E} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    {wa wb wc : ℝ} (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) (hwc : 0 ≤ wc) (hsum : wa + wb + wc = 1) :
    wa • a + wb • b + wc • c ∈ S := by
  by_cases hwc1 : wc = 1
  · simpa [show wa = 0 by linarith, show wb = 0 by linarith, hwc1] using hc
  · have h1wc : 0 < 1 - wc := sub_pos.mpr (lt_of_le_of_ne (by linarith) hwc1)
    have hmid : (wa / (1 - wc)) • a + (wb / (1 - wc)) • b ∈ S :=
      hconv ha hb (div_nonneg hwa h1wc.le) (div_nonneg hwb h1wc.le)
        (by rw [← add_div, show wa + wb = 1 - wc by linarith, div_self h1wc.ne'])
    have hfinal := hconv hmid hc h1wc.le hwc (by ring)
    rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1wc.ne',
      mul_div_cancel₀ _ h1wc.ne'] at hfinal

private lemma nat_sub_cast_of_le {m a b : ℕ} (hab : a + b ≤ m) :
    ((m - a - b : ℕ) : ℝ) = (m : ℝ) - (a : ℝ) - (b : ℝ) := by
  have hcast : ((m - a - b : ℕ) : ℝ) + (a : ℝ) + (b : ℝ) = (m : ℝ) := by
    exact_mod_cast (show (m - a - b) + a + b = m by omega)
  linarith

private lemma grid_barycentric_eq {m p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} (hm : 1 ≤ m)
    (h1 : p₁ + q₁ ≤ m) (h2 : p₂ + q₂ ≤ m) (h3 : p₃ + q₃ ≤ m) {x : Fin 3 → ℝ}
    (hx : x ∈ stdSimplex2) {wa wb wc : ℝ} (hsum : wa + wb + wc = 1)
    (hc1 : wa * (p₁ : ℝ) + wb * (p₂ : ℝ) + wc * (p₃ : ℝ) = (m : ℝ) * x 1)
    (hc2 : wa * (q₁ : ℝ) + wb * (q₂ : ℝ) + wc * (q₃ : ℝ) = (m : ℝ) * x 2) :
    wa • stdGridPoint m p₁ q₁ + wb • stdGridPoint m p₂ q₂ + wc • stdGridPoint m p₃ q₃ = x := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx0 : x 0 = 1 - x 1 - x 2 := by
    have := (mem_stdSimplex2_iff.mp hx).2; rw [Fin.sum_univ_three] at this; linarith
  ext c; fin_cases c
  · change wa * stdGridPoint m p₁ q₁ 0 + wb * stdGridPoint m p₂ q₂ 0 +
      wc * stdGridPoint m p₃ q₃ 0 = x 0
    rw [stdGridPoint_zero, stdGridPoint_zero, stdGridPoint_zero, nat_sub_cast_of_le h1,
      nat_sub_cast_of_le h2, nat_sub_cast_of_le h3, hx0]
    field_simp [hm0]; linarith [show (wa + wb + wc) * (m : ℝ) = (m : ℝ) by rw [hsum, one_mul]]
  · change wa * stdGridPoint m p₁ q₁ 1 + wb * stdGridPoint m p₂ q₂ 1 +
      wc * stdGridPoint m p₃ q₃ 1 = x 1
    rw [stdGridPoint_one, stdGridPoint_one, stdGridPoint_one]; field_simp [hm0]; linarith
  · change wa * stdGridPoint m p₁ q₁ 2 + wb * stdGridPoint m p₂ q₂ 2 +
      wc * stdGridPoint m p₃ q₃ 2 = x 2
    rw [stdGridPoint_two, stdGridPoint_two, stdGridPoint_two]; field_simp [hm0]; linarith

private lemma mem_convexHull_stdUpTriangle_of_ineq {m i j : ℕ} (hm : 1 ≤ m) (hij : i + j < m)
    {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex2)
    (h1 : (i : ℝ) ≤ (m : ℝ) * x 1) (h2 : (j : ℝ) ≤ (m : ℝ) * x 2)
    (h3 : (m : ℝ) * x 1 + (m : ℝ) * x 2 ≤ (i : ℝ) + (j : ℝ) + 1) :
    x ∈ convexHull ℝ (stdUpTriangle m i j : Set (Fin 3 → ℝ)) := by
  let wa : ℝ := (i : ℝ) + (j : ℝ) + 1 - (m : ℝ) * x 1 - (m : ℝ) * x 2
  let wb : ℝ := (m : ℝ) * x 1 - (i : ℝ); let wc : ℝ := (m : ℝ) * x 2 - (j : ℝ)
  rw [← grid_barycentric_eq hm (p₁ := i) (q₁ := j) (p₂ := i + 1) (q₂ := j) (p₃ := i) (q₃ := j + 1)
    (by omega) (by omega) (by omega) hx (wa := wa) (wb := wb) (wc := wc)
    (by dsimp [wa, wb, wc]; ring) (by push_cast; dsimp [wa, wb, wc]; ring)
    (by push_cast; dsimp [wa, wb, wc]; ring)]
  exact convex_combo_three_mem (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (by simp [stdUpTriangle]))
    (subset_convexHull ℝ _ (by simp [stdUpTriangle]))
    (subset_convexHull ℝ _ (by simp [stdUpTriangle]))
    (by dsimp [wa]; linarith) (by dsimp [wb]; linarith) (by dsimp [wc]; linarith)
    (by dsimp [wa, wb, wc]; ring)

private lemma mem_convexHull_stdDownTriangle_of_ineq {m i j : ℕ} (hm : 1 ≤ m) (hij : i + j + 2 ≤ m)
    {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex2)
    (h1 : (m : ℝ) * x 1 ≤ (i : ℝ) + 1) (h2 : (m : ℝ) * x 2 ≤ (j : ℝ) + 1)
    (h3 : (i : ℝ) + (j : ℝ) + 1 ≤ (m : ℝ) * x 1 + (m : ℝ) * x 2) :
    x ∈ convexHull ℝ (stdDownTriangle m i j : Set (Fin 3 → ℝ)) := by
  let wa : ℝ := (j : ℝ) + 1 - (m : ℝ) * x 2; let wb : ℝ := (i : ℝ) + 1 - (m : ℝ) * x 1
  let wc : ℝ := (m : ℝ) * x 1 + (m : ℝ) * x 2 - (i : ℝ) - (j : ℝ) - 1
  rw [← grid_barycentric_eq hm (p₁ := i + 1) (q₁ := j) (p₂ := i) (q₂ := j + 1)
    (p₃ := i + 1) (q₃ := j + 1) (by omega) (by omega) (by omega) hx (wa := wa) (wb := wb) (wc := wc)
    (by dsimp [wa, wb, wc]; ring) (by push_cast; dsimp [wa, wb, wc]; ring)
    (by push_cast; dsimp [wa, wb, wc]; ring)]
  exact convex_combo_three_mem (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (by simp [stdDownTriangle]))
    (subset_convexHull ℝ _ (by simp [stdDownTriangle]))
    (subset_convexHull ℝ _ (by simp [stdDownTriangle]))
    (by dsimp [wa]; linarith) (by dsimp [wb]; linarith) (by dsimp [wc]; linarith)
    (by dsimp [wa, wb, wc]; ring)

private lemma linear_ge_of_convex_combo {s : Finset (Fin 3 → ℝ)} {w : (Fin 3 → ℝ) → ℝ}
    (hw : ∀ u ∈ s, 0 ≤ w u) (hsum : ∑ u ∈ s, w u = 1) (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (k : ℤ)
    (hint : ∀ u ∈ s, ∃ n : ℤ, f u = (n : ℝ)) (hstep : ∀ u ∈ s, ∀ v ∈ s, f u ≤ f v + 1)
    (hge : (k : ℝ) ≤ f (∑ u ∈ s, w u • u)) {v : Fin 3 → ℝ} (hv : v ∈ s) (hwv : 0 < w v) :
    (k : ℝ) ≤ f v := by
  by_contra hlt; push Not at hlt; obtain ⟨nv, hnv⟩ := hint v hv
  have hfv_le : f v ≤ (k : ℝ) - 1 := by
    rw [hnv]; exact_mod_cast Int.le_sub_one_of_lt (by rw [hnv] at hlt; exact_mod_cast hlt)
  have hstrict : ∑ u ∈ s, w u * f u < ∑ u ∈ s, w u * (k : ℝ) := Finset.sum_lt_sum
    (fun u hu ↦ mul_le_mul_of_nonneg_left (by linarith [hstep u hu v hv]) (hw u hu))
    ⟨v, hv, mul_lt_mul_of_pos_left hlt hwv⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hstrict
  rw [map_sum] at hge; simp only [map_smul, smul_eq_mul] at hge; linarith

private lemma linear_le_of_convex_combo {s : Finset (Fin 3 → ℝ)} {w : (Fin 3 → ℝ) → ℝ}
    (hw : ∀ u ∈ s, 0 ≤ w u) (hsum : ∑ u ∈ s, w u = 1) (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (k : ℤ)
    (hint : ∀ u ∈ s, ∃ n : ℤ, f u = (n : ℝ)) (hstep : ∀ u ∈ s, ∀ v ∈ s, f v ≤ f u + 1)
    (hle : f (∑ u ∈ s, w u • u) ≤ (k : ℝ)) {v : Fin 3 → ℝ} (hv : v ∈ s) (hwv : 0 < w v) :
    f v ≤ (k : ℝ) := by
  have hneg := linear_ge_of_convex_combo hw hsum (-f) (-k)
    (fun u hu ↦ let ⟨n, hn⟩ := hint u hu; ⟨-n, by simp [hn]⟩)
    (fun u hu z hz ↦ by simp only [LinearMap.neg_apply]; linarith [hstep u hu z hz])
    (by simp only [LinearMap.neg_apply, Int.cast_neg]; linarith) hv hwv
  simp only [LinearMap.neg_apply, Int.cast_neg] at hneg; linarith

private lemma linear_bounds_on_stdTriangle {m : ℕ} (hm : 1 ≤ m) {σ : Finset (Fin 3 → ℝ)}
    (hσ : IsStdTriangle m σ) :
    (∀ u ∈ σ, ∃ p q : ℕ, p + q ≤ m ∧ u = stdGridPoint m p q) ∧
      (∀ u ∈ σ, ∀ v ∈ σ,
        (m : ℝ) * u 1 ≤ (m : ℝ) * v 1 + 1 ∧
        (m : ℝ) * u 2 ≤ (m : ℝ) * v 2 + 1 ∧
        (m : ℝ) * (u 1 + u 2) ≤ (m : ℝ) * (v 1 + v 2) + 1) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases hσ with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · refine ⟨fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
    · simp only [stdUpTriangle, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [⟨i, j, by omega, rfl⟩, ⟨i + 1, j, by omega, rfl⟩, ⟨i, j + 1, by omega, rfl⟩]
    · simp only [stdUpTriangle, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        (simp only [stdGridPoint_one, stdGridPoint_two, Nat.cast_add, Nat.cast_one];
         field_simp [hm0]; exact ⟨by linarith, by linarith, by linarith⟩)
  · refine ⟨fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
    · simp only [stdDownTriangle, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [⟨i + 1, j, by omega, rfl⟩, ⟨i, j + 1, by omega, rfl⟩, ⟨i + 1, j + 1, by omega, rfl⟩]
    · simp only [stdDownTriangle, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        (simp only [stdGridPoint_one, stdGridPoint_two, Nat.cast_add, Nat.cast_one];
         field_simp [hm0]; exact ⟨by linarith, by linarith, by linarith⟩)

private lemma stdTriangle_inter_subset_convexHull {m : ℕ} (hm : 1 ≤ m)
    {s t σ₁ σ₂ : Finset (Fin 3 → ℝ)} (hσ₁ : IsStdTriangle m σ₁) (hσ₂ : IsStdTriangle m σ₂)
    (hs : s ⊆ σ₁) (ht : t ⊆ σ₂) :
    convexHull ℝ (s : Set (Fin 3 → ℝ)) ∩ convexHull ℝ (t : Set (Fin 3 → ℝ)) ⊆
      convexHull ℝ ((s : Set (Fin 3 → ℝ)) ∩ (t : Set (Fin 3 → ℝ))) := by
  classical
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rintro x ⟨hxs, hxt⟩; rw [Finset.convexHull_eq] at hxs hxt
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hxs; obtain ⟨w', hw'_nn, hw'_sum, hw'_eq⟩ := hxt
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] at hw_eq
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw'_sum] at hw'_eq
  simp only [id_eq] at hw_eq hw'_eq
  let f₁ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (m : ℝ) • LinearMap.proj 1
  let f₂ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (m : ℝ) • LinearMap.proj 2
  let f₃ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := f₁ + f₂
  obtain ⟨hgrid₁, hstep₁⟩ := linear_bounds_on_stdTriangle hm hσ₁
  have hf_grid : ∀ p q : ℕ, f₁ (stdGridPoint m p q) = (p : ℝ) ∧
      f₂ (stdGridPoint m p q) = (q : ℝ) ∧ f₃ (stdGridPoint m p q) = (p : ℝ) + (q : ℝ) :=
    fun p q ↦ ⟨by simp [f₁, mul_div_cancel₀ _ hm0], by simp [f₂, mul_div_cancel₀ _ hm0],
      by simp [f₃, f₁, f₂, mul_div_cancel₀ _ hm0]⟩
  have hint₁ : ∀ u ∈ s, (∃ n : ℤ, f₁ u = n) ∧ (∃ n : ℤ, f₂ u = n) ∧ (∃ n : ℤ, f₃ u = n) := by
    intro u hu; obtain ⟨p, q, _, rfl⟩ := hgrid₁ u (hs hu); obtain ⟨e1, e2, e3⟩ := hf_grid p q
    exact ⟨⟨p, by simpa using e1⟩, ⟨q, by simpa using e2⟩, ⟨(p : ℤ) + q, by simpa using e3⟩⟩
  have hf_x : ∀ (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (lo hi : ℝ),
      (∀ u ∈ σ₂, lo ≤ f u ∧ f u ≤ hi) → lo ≤ f x ∧ f x ≤ hi := fun f lo hi hb ↦ by
    rw [← hw'_eq, map_sum]; simp only [map_smul, smul_eq_mul]
    exact ⟨by calc lo = ∑ u ∈ t, w' u * lo := by rw [← Finset.sum_mul, hw'_sum, one_mul]
              _ ≤ ∑ u ∈ t, w' u * f u := Finset.sum_le_sum fun u hu ↦
                  mul_le_mul_of_nonneg_left (hb u (ht hu)).1 (hw'_nn u hu),
           by calc ∑ u ∈ t, w' u * f u ≤ ∑ u ∈ t, w' u * hi := Finset.sum_le_sum fun u hu ↦
                  mul_le_mul_of_nonneg_left (hb u (ht hu)).2 (hw'_nn u hu)
              _ = hi := by rw [← Finset.sum_mul, hw'_sum, one_mul]⟩
  have hstep₃ : ∀ u ∈ s, ∀ z ∈ s, f₃ u ≤ f₃ z + 1 := fun u hu z hz ↦ by
    simp only [f₃, f₁, f₂, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, ← mul_add]; exact (hstep₁ u (hs hu) z (hs hz)).2.2
  have hsupp_sub_σ₂ : ∀ v ∈ s, 0 < w v → v ∈ σ₂ := by
    intro v hv hwv
    obtain ⟨p, q, _, hv_eq⟩ := hgrid₁ v (hs hv); obtain ⟨hf1v, hf2v, hf3v⟩ := hf_grid p q
    rw [← hv_eq] at hf1v hf2v hf3v
    rcases hσ₂ with ⟨i₂, j₂, _, hσ₂_eq⟩ | ⟨i₂, j₂, _, hσ₂_eq⟩
    · have hb₂ : ∀ u ∈ σ₂, ((i₂ : ℝ) ≤ f₁ u ∧ f₁ u ≤ i₂ + 1) ∧
          ((j₂ : ℝ) ≤ f₂ u ∧ f₂ u ≤ j₂ + 1) ∧
          ((i₂ : ℝ) + j₂ ≤ f₃ u ∧ f₃ u ≤ i₂ + j₂ + 1) := fun u hu ↦ by
        rw [hσ₂_eq] at hu; simp only [stdUpTriangle, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;>
          (obtain ⟨e1, e2, e3⟩ := hf_grid _ _; rw [e1, e2, e3]; push_cast;
           exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
             ⟨by linarith, by linarith⟩⟩)
      have hp : i₂ ≤ p := by
        have := linear_ge_of_convex_combo hw_nn hw_sum f₁ i₂ (fun u hu ↦ (hint₁ u hu).1)
          (fun u hu z hz ↦ (hstep₁ u (hs hu) z (hs hz)).1)
          (hw_eq ▸ by simpa using (hf_x f₁ i₂ (i₂ + 1) fun u hu ↦ (hb₂ u hu).1).1) hv hwv
        rw [hf1v] at this; exact_mod_cast this
      have hq : j₂ ≤ q := by
        have := linear_ge_of_convex_combo hw_nn hw_sum f₂ j₂ (fun u hu ↦ (hint₁ u hu).2.1)
          (fun u hu z hz ↦ (hstep₁ u (hs hu) z (hs hz)).2.1)
          (hw_eq ▸ by simpa using (hf_x f₂ j₂ (j₂ + 1) fun u hu ↦ (hb₂ u hu).2.1).1) hv hwv
        rw [hf2v] at this; exact_mod_cast this
      have hpq : p + q ≤ i₂ + j₂ + 1 := by
        have h3x : f₃ x ≤ (((i₂ : ℤ) + j₂ + 1 : ℤ) : ℝ) := by
          simpa using (hf_x f₃ (i₂ + j₂) (i₂ + j₂ + 1) fun u hu ↦ (hb₂ u hu).2.2).2
        have := linear_le_of_convex_combo hw_nn hw_sum f₃ ((i₂ : ℤ) + j₂ + 1)
          (fun u hu ↦ (hint₁ u hu).2.2) (fun u hu z hz ↦ hstep₃ z hz u hu) (hw_eq ▸ h3x) hv hwv
        rw [hf3v] at this; push_cast at this
        exact_mod_cast (show ((p + q : ℕ) : ℝ) ≤ ((i₂ + j₂ + 1 : ℕ) : ℝ) by push_cast; linarith)
      rw [hσ₂_eq, hv_eq, stdUpTriangle]
      rcases (by omega : (p = i₂ ∧ q = j₂) ∨ (p = i₂ + 1 ∧ q = j₂) ∨ (p = i₂ ∧ q = j₂ + 1)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have hb₂ : ∀ u ∈ σ₂, ((i₂ : ℝ) ≤ f₁ u ∧ f₁ u ≤ i₂ + 1) ∧
          ((j₂ : ℝ) ≤ f₂ u ∧ f₂ u ≤ j₂ + 1) ∧
          ((i₂ : ℝ) + j₂ + 1 ≤ f₃ u ∧ f₃ u ≤ i₂ + j₂ + 2) := fun u hu ↦ by
        rw [hσ₂_eq] at hu
        simp only [stdDownTriangle, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;>
          (obtain ⟨e1, e2, e3⟩ := hf_grid _ _; rw [e1, e2, e3]; push_cast;
           exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
             ⟨by linarith, by linarith⟩⟩)
      have hp : p ≤ i₂ + 1 := by
        have h1x : f₁ x ≤ (((i₂ : ℤ) + 1 : ℤ) : ℝ) := by
          simpa using (hf_x f₁ i₂ (i₂ + 1) fun u hu ↦ (hb₂ u hu).1).2
        have := linear_le_of_convex_combo hw_nn hw_sum f₁ ((i₂ : ℤ) + 1)
          (fun u hu ↦ (hint₁ u hu).1) (fun u hu z hz ↦ (hstep₁ z (hs hz) u (hs hu)).1)
          (hw_eq ▸ h1x) hv hwv
        rw [hf1v] at this; push_cast at this
        exact_mod_cast (show (p : ℝ) ≤ ((i₂ + 1 : ℕ) : ℝ) by push_cast; linarith)
      have hq : q ≤ j₂ + 1 := by
        have h2x : f₂ x ≤ (((j₂ : ℤ) + 1 : ℤ) : ℝ) := by
          simpa using (hf_x f₂ j₂ (j₂ + 1) fun u hu ↦ (hb₂ u hu).2.1).2
        have := linear_le_of_convex_combo hw_nn hw_sum f₂ ((j₂ : ℤ) + 1)
          (fun u hu ↦ (hint₁ u hu).2.1) (fun u hu z hz ↦ (hstep₁ z (hs hz) u (hs hu)).2.1)
          (hw_eq ▸ h2x) hv hwv
        rw [hf2v] at this; push_cast at this
        exact_mod_cast (show (q : ℝ) ≤ ((j₂ + 1 : ℕ) : ℝ) by push_cast; linarith)
      have hpq : i₂ + j₂ + 1 ≤ p + q := by
        have h3x : (((i₂ : ℤ) + j₂ + 1 : ℤ) : ℝ) ≤ f₃ x := by
          simpa using (hf_x f₃ (i₂ + j₂ + 1) (i₂ + j₂ + 2) fun u hu ↦ (hb₂ u hu).2.2).1
        have := linear_ge_of_convex_combo hw_nn hw_sum f₃ ((i₂ : ℤ) + j₂ + 1)
          (fun u hu ↦ (hint₁ u hu).2.2) hstep₃ (hw_eq ▸ h3x) hv hwv
        rw [hf3v] at this; push_cast at this
        exact_mod_cast (show ((i₂ + j₂ + 1 : ℕ) : ℝ) ≤ ((p + q : ℕ) : ℝ) by push_cast; linarith)
      rw [hσ₂_eq, hv_eq, stdDownTriangle]
      rcases (by omega :
          (p = i₂ + 1 ∧ q = j₂) ∨ (p = i₂ ∧ q = j₂ + 1) ∨ (p = i₂ + 1 ∧ q = j₂ + 1)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  let supp : Finset (Fin 3 → ℝ) := s.filter fun u ↦ 0 < w u
  have hsupp_sub_s : supp ⊆ s := Finset.filter_subset _ _
  have hsupp_sub_σ₂' : supp ⊆ σ₂ := fun u hu ↦
    hsupp_sub_σ₂ u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
  have hsupp_sum : ∑ u ∈ supp, w u = 1 := by
    rw [← hw_sum]; exact Finset.sum_subset hsupp_sub_s fun u hu hnot ↦
      le_antisymm (not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨hu, hpos⟩)) (hw_nn u hu)
  have hsupp_eq : ∑ u ∈ supp, w u • u = x := by
    rw [← hw_eq]; exact Finset.sum_subset hsupp_sub_s fun u hu hnot ↦ by
      simp [le_antisymm (not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨hu, hpos⟩))
        (hw_nn u hu)]
  let w₁ : ↥σ₂ → ℝ := fun u ↦ if u.1 ∈ supp then w u.1 else 0
  let w₂ : ↥σ₂ → ℝ := fun u ↦ if u.1 ∈ t then w' u.1 else 0
  have hbij_sum : ∀ {A : Finset (Fin 3 → ℝ)} (hA : A ⊆ σ₂) (g : (Fin 3 → ℝ) → ℝ),
      ∑ u : ↥σ₂, (if u.1 ∈ A then g u.1 else 0) = ∑ u ∈ A, g u := fun hA _ ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun u _ ↦ u.1) (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, hA hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hbij_vec : ∀ {A : Finset (Fin 3 → ℝ)} (hA : A ⊆ σ₂) (g : (Fin 3 → ℝ) → ℝ),
      ∑ u : ↥σ₂, (if u.1 ∈ A then g u.1 else 0) • (u : Fin 3 → ℝ) = ∑ u ∈ A, g u • u :=
    fun hA _ ↦ by
      simp only [ite_smul, zero_smul, ← Finset.sum_filter]
      exact Finset.sum_bij (fun u _ ↦ u.1) (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun u hu ↦ ⟨⟨u, hA hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
        (fun _ _ ↦ rfl)
  have heq_w := (isStdTriangle_affineIndependent hm hσ₂).eq_of_sum_eq_sum (s := Finset.univ)
    (w₁ := w₁) (w₂ := w₂)
    (by dsimp only [w₁, w₂]; rw [hbij_sum hsupp_sub_σ₂', hbij_sum ht, hsupp_sum, hw'_sum])
    (by dsimp only [w₁, w₂]; rw [hbij_vec hsupp_sub_σ₂', hbij_vec ht, hsupp_eq, hw'_eq])
  have hsupp_sub_t : supp ⊆ t := fun u hu ↦ by
    have h := heq_w ⟨u, hsupp_sub_σ₂' hu⟩ (Finset.mem_univ _)
    by_contra hut; simp only [w₁, w₂, hu, hut, ↓reduceIte] at h
    exact (Finset.mem_filter.mp hu).2.ne' h
  rw [← hsupp_eq]
  exact (convex_convexHull ℝ _).sum_mem (fun u hu ↦ (Finset.mem_filter.mp hu).2.le) hsupp_sum
    fun u hu ↦ subset_convexHull ℝ _ ⟨hsupp_sub_s hu, hsupp_sub_t hu⟩

private def pathPrecomplex {α : Type*} [DecidableEq α] {m : ℕ} (q : Fin (m + 1) → α) :
    PreAbstractSimplicialComplex α where
  faces := {τ : Finset α |
    τ.Nonempty ∧ ∃ k : Fin m, τ ⊆ ({q k.castSucc, q k.succ} : Finset α)}
  isRelLowerSet_faces := fun {_} ⟨hτ, k, hk⟩ ↦ ⟨hτ, fun _ hωτ hω ↦ ⟨hω, k, hωτ.trans hk⟩⟩

private lemma isWeakPseudomanifold_pathPrecomplex {α : Type*} [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    {q : Fin (m + 1) → α} (hq : Function.Injective q) :
    (pathPrecomplex q).IsWeakPseudomanifold 1 ∧
      ∀ τ, (pathPrecomplex q).IsBoundaryRidge 1 τ ↔ τ = {q 0} ∨ τ = {q (Fin.last m)} := by
  have hedge_card : ∀ k : Fin m, ({q k.castSucc, q k.succ} : Finset α).card = 2 := fun k ↦
    Finset.card_pair fun h ↦ by have := congrArg Fin.val (hq h); simp at this
  have hfacet_iff : ∀ {σ : Finset α},
      (σ ∈ pathPrecomplex q ∧ σ.card = 2) ↔ ∃ k : Fin m, σ = {q k.castSucc, q k.succ} := by
    intro σ; refine ⟨fun ⟨hσ, hcard⟩ ↦ ?_, fun ⟨k, h⟩ ↦ h ▸
      ⟨⟨Finset.insert_nonempty _ _, k, Finset.Subset.rfl⟩, hedge_card k⟩⟩
    obtain ⟨-, k, hsub⟩ := hσ
    exact ⟨k, Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hedge_card k])⟩
  have hinc_of_mem : ∀ r : Fin (m + 1),
      (pathPrecomplex q).incidentFacets 1 {q r} =
        {σ : Finset α | ∃ k : Fin m, (k.castSucc = r ∨ k.succ = r) ∧
          σ = {q k.castSucc, q k.succ}} := fun r ↦ by
    ext σ; rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hσ, hsub, hcard⟩ ↦ ?_, fun ⟨k, hk, h⟩ ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := hfacet_iff.mp ⟨hσ, hcard⟩
      rcases Finset.mem_insert.mp (Finset.singleton_subset_iff.mp hsub) with h | h
      exacts [⟨k, Or.inl (hq h).symm, rfl⟩, ⟨k, Or.inr (hq (Finset.mem_singleton.mp h)).symm, rfl⟩]
    · subst h; obtain ⟨hm1, hc1⟩ := hfacet_iff.mpr ⟨k, rfl⟩
      exact ⟨hm1, Finset.singleton_subset_iff.mpr (by rcases hk with rfl | rfl <;> simp), hc1⟩
  let k_first : Fin m := ⟨0, by omega⟩; let k_last : Fin m := ⟨m - 1, by omega⟩
  have hinc_zero : (pathPrecomplex q).incidentFacets 1 {q 0} =
      {{q k_first.castSucc, q k_first.succ}} := by
    rw [hinc_of_mem 0]; ext σ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨k_first, Or.inl (Fin.ext rfl), rfl⟩⟩
    rintro ⟨k, hk | hk, rfl⟩
    exacts [congrArg (fun x : Fin m ↦ {q x.castSucc, q x.succ})
      (Fin.ext (by simpa [k_first] using congrArg Fin.val hk)), absurd hk (Fin.succ_ne_zero k)]
  have hinc_last : (pathPrecomplex q).incidentFacets 1 {q (Fin.last m)} =
      {{q k_last.castSucc, q k_last.succ}} := by
    rw [hinc_of_mem (Fin.last m)]; ext σ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨k_last, Or.inr (Fin.ext (by simp [k_last]; omega)), rfl⟩⟩
    rintro ⟨k, hk | hk, rfl⟩
    · exact absurd hk (Fin.castSucc_ne_last k)
    · exact congrArg (fun x : Fin m ↦ {q x.castSucc, q x.succ}) (Fin.ext (by
        have := congrArg Fin.val hk; simp only [Fin.val_succ, Fin.val_last] at this
        simp only [k_last]; omega))
  have hinc_mid : ∀ r : Fin (m + 1), r ≠ 0 → r ≠ Fin.last m →
      ((pathPrecomplex q).incidentFacets 1 {q r}).encard = 2 := by
    intro r hr0 hrlast
    have hr_pos : 0 < (r : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hr0)
    have hr_lt : (r : ℕ) < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt)
      (fun h ↦ hrlast (Fin.ext h))
    let k₁ : Fin m := ⟨(r : ℕ) - 1, by omega⟩; let k₂ : Fin m := ⟨(r : ℕ), hr_lt⟩
    have hset : (pathPrecomplex q).incidentFacets 1 {q r} =
        {{q k₁.castSucc, q k₁.succ}, {q k₂.castSucc, q k₂.succ}} := by
      rw [hinc_of_mem r]; ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, by rintro (rfl | rfl); exacts [⟨k₁, Or.inr (Fin.ext (by simp [k₁]; omega)), rfl⟩,
        ⟨k₂, Or.inl (Fin.ext rfl), rfl⟩]⟩
      rintro ⟨k, hk | hk, rfl⟩
      · exact Or.inr (congrArg (fun x : Fin m ↦ {q x.castSucc, q x.succ})
          (Fin.ext (by simpa [k₂] using congrArg Fin.val hk)))
      · exact Or.inl (congrArg (fun x : Fin m ↦ {q x.castSucc, q x.succ}) (Fin.ext (by
          have := congrArg Fin.val hk; simp only [Fin.val_succ] at this; simp only [k₁]; omega)))
    have hne : ({q k₁.castSucc, q k₁.succ} : Finset α) ≠ {q k₂.castSucc, q k₂.succ} := fun heq ↦ by
      have hmem : q k₁.castSucc ∈ ({q k₂.castSucc, q k₂.succ} : Finset α) :=
        heq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with h | h
      · have := congrArg Fin.val (hq h); simp [k₁, k₂] at this; omega
      · have := congrArg Fin.val (hq (Finset.mem_singleton.mp h)); simp [k₁, k₂] at this
    rw [hset, Set.encard_pair hne]
  have hridge_iff : ∀ {τ : Finset α},
      (pathPrecomplex q).IsRidge 1 τ ↔ ∃ r : Fin (m + 1), τ = {q r} := by
    intro τ; rw [PreAbstractSimplicialComplex.isRidge_iff]; constructor
    · intro ⟨hτ, hcard⟩; obtain ⟨-, k, hsub⟩ := hτ; obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      rcases Finset.mem_insert.mp (Finset.singleton_subset_iff.mp hsub) with rfl | hx
      exacts [⟨k.castSucc, rfl⟩, ⟨k.succ, by rw [Finset.mem_singleton.mp hx]⟩]
    · rintro ⟨r, rfl⟩; refine ⟨⟨Finset.singleton_nonempty _, ?_⟩, Finset.card_singleton _⟩
      by_cases hrlast : r = Fin.last m
      · subst hrlast; have hs : k_last.succ = Fin.last m := Fin.ext (by simp [k_last]; omega)
        exact ⟨k_last, Finset.singleton_subset_iff.mpr (by rw [← hs]; simp)⟩
      · let kr : Fin m := ⟨(r : ℕ), Nat.lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt)
          (fun h ↦ hrlast (Fin.ext h))⟩
        have hc : kr.castSucc = r := Fin.ext rfl
        exact ⟨kr, Finset.singleton_subset_iff.mpr (by rw [← hc]; simp)⟩
  have hpure : (pathPrecomplex q).IsPure 1 := PreAbstractSimplicialComplex.isPure_iff.mpr
    fun _ hτ ↦ by
      obtain ⟨-, k, hsub⟩ := hτ; exact ⟨_, (hfacet_iff.mpr ⟨k, rfl⟩).1, hsub, hedge_card k⟩
  refine ⟨PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr ⟨hpure, fun τ hτ ↦ ?_⟩,
    fun τ ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := hridge_iff.mp hτ
    by_cases hr0 : r = 0; · subst hr0; rw [hinc_zero, Set.encard_singleton]; decide
    by_cases hrlast : r = Fin.last m; · subst hrlast; rw [hinc_last, Set.encard_singleton]; decide
    rw [hinc_mid r hr0 hrlast]
  · rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff]; refine ⟨fun ⟨hτ, hcard1⟩ ↦ ?_, ?_⟩
    · obtain ⟨r, rfl⟩ := hridge_iff.mp hτ
      by_cases hr0 : r = 0; · exact Or.inl (by rw [hr0])
      by_cases hrlast : r = Fin.last m; · exact Or.inr (by rw [hrlast])
      rw [hinc_mid r hr0 hrlast] at hcard1; exact absurd hcard1 (by decide)
    · rintro (rfl | rfl)
      exacts [⟨hridge_iff.mpr ⟨0, rfl⟩, by rw [hinc_zero, Set.encard_singleton]⟩,
        ⟨hridge_iff.mpr ⟨Fin.last m, rfl⟩, by rw [hinc_last, Set.encard_singleton]⟩]

private noncomputable def stdPrecomplex (m : ℕ) : PreAbstractSimplicialComplex (Fin 3 → ℝ) where
  faces := {τ : Finset (Fin 3 → ℝ) | τ.Nonempty ∧ ∃ σ, IsStdTriangle m σ ∧ τ ⊆ σ}
  isRelLowerSet_faces := fun {_} ⟨hτ, σ, hσ, hτσ⟩ ↦ ⟨hτ, fun _ hωτ hω ↦ ⟨hω, σ, hσ, hωτ.trans hτσ⟩⟩

private def EdgeParam (m : ℕ) (c : Fin 3) (ρ : Finset (Fin 3 → ℝ)) : Prop :=
  (c = 0 ∧ ∃ k : Fin m,
      ρ = {stdGridPoint m k.1 (m - k.1), stdGridPoint m (k.1 + 1) (m - 1 - k.1)}) ∨
  (c = 1 ∧ ∃ k : Fin m, ρ = {stdGridPoint m 0 k.1, stdGridPoint m 0 (k.1 + 1)}) ∨
  (c = 2 ∧ ∃ k : Fin m, ρ = {stdGridPoint m k.1 0, stdGridPoint m (k.1 + 1) 0})

private lemma pair_subset_iff {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} :
    ({a, b} : Finset α) ⊆ s ↔ a ∈ s ∧ b ∈ s := by
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]

private lemma stdPrecomplex_pseudomanifold_and_boundary {m : ℕ} (hm : 1 ≤ m) :
    (stdPrecomplex m).IsWeakPseudomanifold 2 ∧
      (∀ ρ, (stdPrecomplex m).IsBoundaryRidge 2 ρ → ∃ c : Fin 3, ∀ v ∈ ρ, v c = 0) ∧
      (∀ (c : Fin 3) (ρ : Finset (Fin 3 → ℝ)),
        ((stdPrecomplex m).IsBoundaryRidge 2 ρ ∧ ∀ v ∈ ρ, v c = 0) ↔ EdgeParam m c ρ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinj := stdGridPoint_injective hm
  have hc0 : ∀ {a b : ℕ}, stdGridPoint m a b 0 = 0 ↔ m - a - b = 0 := by
    simp [stdGridPoint_zero, div_eq_zero_iff, hm0]
  have hc1 : ∀ {a b : ℕ}, stdGridPoint m a b 1 = 0 ↔ a = 0 := by
    simp [stdGridPoint_one, div_eq_zero_iff, hm0]
  have hc2 : ∀ {a b : ℕ}, stdGridPoint m a b 2 = 0 ↔ b = 0 := by
    simp [stdGridPoint_two, div_eq_zero_iff, hm0]
  have hfacet_iff : ∀ {σ : Finset (Fin 3 → ℝ)},
      (σ ∈ stdPrecomplex m ∧ σ.card = 3) ↔ IsStdTriangle m σ := fun {σ} ↦ by
    refine ⟨?_, fun hσ ↦ ⟨⟨Finset.card_pos.mp (by rw [isStdTriangle_card hm hσ]; decide),
      σ, hσ, Finset.Subset.rfl⟩, isStdTriangle_card hm hσ⟩⟩
    intro ⟨hσ, hcard⟩; obtain ⟨-, τ, hτ, hsub⟩ := hσ
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, isStdTriangle_card hm hτ]) ▸ hτ
  have hridge_cases : ∀ {ρ : Finset (Fin 3 → ℝ)}, (stdPrecomplex m).IsRidge 2 ρ →
      (∃ i j, i + j < m ∧ ρ = {stdGridPoint m i j, stdGridPoint m (i + 1) j}) ∨
      (∃ i j, i + j < m ∧ ρ = {stdGridPoint m i j, stdGridPoint m i (j + 1)}) ∨
      (∃ i j, i + j < m ∧ ρ = {stdGridPoint m (i + 1) j, stdGridPoint m i (j + 1)}) := by
    intro ρ hρ
    obtain ⟨hρ_mem, hcard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
    obtain ⟨-, σ, hσ, hsub⟩ := hρ_mem; obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨hu, hv⟩ := pair_subset_iff.mp hsub
    rcases hσ with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · simp only [stdUpTriangle, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      exacts [absurd rfl huv, Or.inl ⟨i, j, hij, rfl⟩, Or.inr (Or.inl ⟨i, j, hij, rfl⟩),
        Or.inl ⟨i, j, hij, Finset.pair_comm _ _⟩, absurd rfl huv,
        Or.inr (Or.inr ⟨i, j, hij, rfl⟩), Or.inr (Or.inl ⟨i, j, hij, Finset.pair_comm _ _⟩),
        Or.inr (Or.inr ⟨i, j, hij, Finset.pair_comm _ _⟩), absurd rfl huv]
    · simp only [stdDownTriangle, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      exacts [absurd rfl huv, Or.inr (Or.inr ⟨i, j, by omega, rfl⟩),
        Or.inr (Or.inl ⟨i + 1, j, by omega, rfl⟩),
        Or.inr (Or.inr ⟨i, j, by omega, Finset.pair_comm _ _⟩), absurd rfl huv,
        Or.inl ⟨i, j + 1, by omega, rfl⟩,
        Or.inr (Or.inl ⟨i + 1, j, by omega, Finset.pair_comm _ _⟩),
        Or.inl ⟨i, j + 1, by omega, Finset.pair_comm _ _⟩, absurd rfl huv]
  have hmem_inc_iff : ∀ {ρ σ : Finset (Fin 3 → ℝ)},
      σ ∈ (stdPrecomplex m).incidentFacets 2 ρ ↔ IsStdTriangle m σ ∧ ρ ⊆ σ := fun {ρ σ} ↦ by
    rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff]
    exact ⟨fun ⟨hσ, hs, hc⟩ ↦ ⟨hfacet_iff.mp ⟨hσ, hc⟩, hs⟩,
      fun ⟨hσ, hs⟩ ↦ ⟨(hfacet_iff.mpr hσ).1, hs, (hfacet_iff.mpr hσ).2⟩⟩
  have hinc_horiz : ∀ i j, i + j < m →
      (stdPrecomplex m).incidentFacets 2 {stdGridPoint m i j, stdGridPoint m (i + 1) j} =
        if 0 < j then {stdUpTriangle m i j, stdDownTriangle m i (j - 1)}
        else {stdUpTriangle m i j} := fun i j hij ↦ by
    ext σ; rw [hmem_inc_iff, pair_subset_iff]; constructor
    · rintro ⟨⟨i', j', hij', rfl⟩ | ⟨i', j', hij', rfl⟩, h1, h2⟩
      · simp only [stdUpTriangle, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hp : i' = i ∧ j' = j := by
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
            (have := Prod.mk.inj (hinj h1); have := Prod.mk.inj (hinj h2); omega)
        rcases hp with ⟨rfl, rfl⟩; split_ifs <;> simp
      · simp only [stdDownTriangle, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hp : 0 < j ∧ i' = i ∧ j' = j - 1 := by
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
            (have := Prod.mk.inj (hinj h1); have := Prod.mk.inj (hinj h2); omega)
        rcases hp with ⟨hjpos, rfl, rfl⟩; simp [hjpos]
    · by_cases hj : 0 < j <;> simp only [hj, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
      · rintro (rfl | rfl); exacts [⟨Or.inl ⟨i, j, hij, rfl⟩, by simp [stdUpTriangle]⟩,
          ⟨Or.inr ⟨i, j - 1, by omega, rfl⟩,
            by simp [stdDownTriangle, show j - 1 + 1 = j by omega]⟩]
      · rintro rfl; exact ⟨Or.inl ⟨i, j, hij, rfl⟩, by simp [stdUpTriangle]⟩
  have hinc_vert : ∀ i j, i + j < m →
      (stdPrecomplex m).incidentFacets 2 {stdGridPoint m i j, stdGridPoint m i (j + 1)} =
        if 0 < i then {stdUpTriangle m i j, stdDownTriangle m (i - 1) j}
        else {stdUpTriangle m i j} := fun i j hij ↦ by
    ext σ; rw [hmem_inc_iff, pair_subset_iff]; constructor
    · rintro ⟨⟨i', j', hij', rfl⟩ | ⟨i', j', hij', rfl⟩, h1, h2⟩
      · simp only [stdUpTriangle, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hp : i' = i ∧ j' = j := by
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
            (have := Prod.mk.inj (hinj h1); have := Prod.mk.inj (hinj h2); omega)
        rcases hp with ⟨rfl, rfl⟩; split_ifs <;> simp
      · simp only [stdDownTriangle, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hp : 0 < i ∧ i' = i - 1 ∧ j' = j := by
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
            (have := Prod.mk.inj (hinj h1); have := Prod.mk.inj (hinj h2); omega)
        rcases hp with ⟨hipos, rfl, rfl⟩; simp [hipos]
    · by_cases hi : 0 < i <;> simp only [hi, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
      · rintro (rfl | rfl); exacts [⟨Or.inl ⟨i, j, hij, rfl⟩, by simp [stdUpTriangle]⟩,
          ⟨Or.inr ⟨i - 1, j, by omega, rfl⟩,
            by simp [stdDownTriangle, show i - 1 + 1 = i by omega]⟩]
      · rintro rfl; exact ⟨Or.inl ⟨i, j, hij, rfl⟩, by simp [stdUpTriangle]⟩
  have hinc_diag : ∀ i j, i + j < m →
      (stdPrecomplex m).incidentFacets 2 {stdGridPoint m (i + 1) j, stdGridPoint m i (j + 1)} =
        if i + j + 2 ≤ m then {stdUpTriangle m i j, stdDownTriangle m i j}
        else {stdUpTriangle m i j} := fun i j hij ↦ by
    ext σ; rw [hmem_inc_iff, pair_subset_iff]; constructor
    · rintro ⟨⟨i', j', hij', rfl⟩ | ⟨i', j', hij', rfl⟩, h1, h2⟩
      · simp only [stdUpTriangle, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hp : i' = i ∧ j' = j := by
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
            (have := Prod.mk.inj (hinj h1); have := Prod.mk.inj (hinj h2); omega)
        rcases hp with ⟨rfl, rfl⟩; split_ifs <;> simp
      · simp only [stdDownTriangle, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hp : i' = i ∧ j' = j := by
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
            (have := Prod.mk.inj (hinj h1); have := Prod.mk.inj (hinj h2); omega)
        rcases hp with ⟨rfl, rfl⟩; simp [hij']
    · by_cases hd : i + j + 2 ≤ m <;>
        simp only [hd, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
      · rintro (rfl | rfl); exacts [⟨Or.inl ⟨i, j, hij, rfl⟩, by simp [stdUpTriangle]⟩,
          ⟨Or.inr ⟨i, j, hd, rfl⟩, by simp [stdDownTriangle]⟩]
      · rintro rfl; exact ⟨Or.inl ⟨i, j, hij, rfl⟩, by simp [stdUpTriangle]⟩
  have hup_ne_down : ∀ a b c d : ℕ, stdUpTriangle m a b ≠ stdDownTriangle m c d :=
    fun a b c d h ↦ by
      have h1 : stdGridPoint m a b ∈ stdDownTriangle m c d := h ▸ by simp [stdUpTriangle]
      have h2 : stdGridPoint m (a + 1) b ∈ stdDownTriangle m c d := h ▸ by simp [stdUpTriangle]
      have h3 : stdGridPoint m a (b + 1) ∈ stdDownTriangle m c d := h ▸ by simp [stdUpTriangle]
      simp only [stdDownTriangle, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        rcases h3 with h3 | h3 | h3 <;>
        (have := Prod.mk.inj (hinj h1); have := Prod.mk.inj (hinj h2);
         have := Prod.mk.inj (hinj h3); omega)
  have hwp : (stdPrecomplex m).IsWeakPseudomanifold 2 :=
    PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr
      ⟨PreAbstractSimplicialComplex.isPure_iff.mpr fun _ hτ ↦ by
        obtain ⟨-, σ, hσ, hsub⟩ := hτ
        exact ⟨σ, (hfacet_iff.mpr hσ).1, hsub, isStdTriangle_card hm hσ⟩, fun ρ hρ ↦ by
        rcases hridge_cases hρ with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
        · rw [hinc_horiz i j hij]; split_ifs
          exacts [by rw [Set.encard_pair (hup_ne_down _ _ _ _)],
            by rw [Set.encard_singleton]; decide]
        · rw [hinc_vert i j hij]; split_ifs
          exacts [by rw [Set.encard_pair (hup_ne_down _ _ _ _)],
            by rw [Set.encard_singleton]; decide]
        · rw [hinc_diag i j hij]; split_ifs
          exacts [by rw [Set.encard_pair (hup_ne_down _ _ _ _)],
            by rw [Set.encard_singleton]; decide]⟩
  have hbr_iff : ∀ {ρ : Finset (Fin 3 → ℝ)},
      (stdPrecomplex m).IsBoundaryRidge 2 ρ ↔
        (∃ k : Fin m, ρ = {stdGridPoint m k.1 (m - k.1), stdGridPoint m (k.1 + 1) (m - 1 - k.1)}) ∨
        (∃ k : Fin m, ρ = {stdGridPoint m 0 k.1, stdGridPoint m 0 (k.1 + 1)}) ∨
        (∃ k : Fin m, ρ = {stdGridPoint m k.1 0, stdGridPoint m (k.1 + 1) 0}) := by
    intro ρ; rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff]; constructor
    · rintro ⟨hρ, henc⟩
      rcases hridge_cases hρ with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
      · rw [hinc_horiz i j hij] at henc; by_cases hj : 0 < j
        · simp [hj, Set.encard_pair (hup_ne_down _ _ _ _)] at henc
        · have hj0 : j = 0 := by omega
          subst hj0; exact Or.inr (Or.inr ⟨⟨i, by omega⟩, rfl⟩)
      · rw [hinc_vert i j hij] at henc; by_cases hi : 0 < i
        · simp [hi, Set.encard_pair (hup_ne_down _ _ _ _)] at henc
        · have hi0 : i = 0 := by omega
          subst hi0; exact Or.inr (Or.inl ⟨⟨j, by omega⟩, rfl⟩)
      · rw [hinc_diag i j hij] at henc; by_cases hd : i + j + 2 ≤ m
        · simp [hd, Set.encard_pair (hup_ne_down _ _ _ _)] at henc
        · have hj_eq : j = m - 1 - i := by omega
          subst hj_eq; exact Or.inl ⟨⟨i, by omega⟩,
            by rw [Finset.pair_comm, show m - 1 - i + 1 = m - i by omega]⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
      · have hj1 : m - 1 - k.1 + 1 = m - k.1 := by omega
        refine ⟨PreAbstractSimplicialComplex.isRidge_iff.mpr
          ⟨⟨Finset.insert_nonempty _ _, _, Or.inl ⟨k.1, m - 1 - k.1, by omega, rfl⟩,
            pair_subset_iff.mpr ⟨by rw [← hj1, stdUpTriangle]; simp,
              by rw [stdUpTriangle]; simp⟩⟩,
           Finset.card_pair (stdGridPoint_ne hm (Or.inl (by omega)))⟩, ?_⟩
        rw [Finset.pair_comm, ← hj1, hinc_diag k.1 (m - 1 - k.1) (by omega)]
        simp [show ¬ (k.1 + (m - 1 - k.1) + 2 ≤ m) by omega]
      · exact ⟨PreAbstractSimplicialComplex.isRidge_iff.mpr
          ⟨⟨Finset.insert_nonempty _ _, _, Or.inl ⟨0, k.1, by omega, rfl⟩,
            pair_subset_iff.mpr ⟨by simp [stdUpTriangle], by simp [stdUpTriangle]⟩⟩,
           Finset.card_pair (stdGridPoint_ne hm (Or.inr (by omega)))⟩,
          by rw [hinc_vert 0 k.1 (by omega)]; simp⟩
      · exact ⟨PreAbstractSimplicialComplex.isRidge_iff.mpr
          ⟨⟨Finset.insert_nonempty _ _, _, Or.inl ⟨k.1, 0, by omega, rfl⟩,
            pair_subset_iff.mpr ⟨by simp [stdUpTriangle], by simp [stdUpTriangle]⟩⟩,
           Finset.card_pair (stdGridPoint_ne hm (Or.inl (by omega)))⟩,
          by rw [hinc_horiz k.1 0 (by omega)]; simp⟩
  have hzero_on_param : ∀ {k : Fin m},
      (∀ v ∈ ({stdGridPoint m k.1 (m - k.1), stdGridPoint m (k.1 + 1) (m - 1 - k.1)} : Finset _),
        v 0 = 0) ∧
      (∀ v ∈ ({stdGridPoint m 0 k.1, stdGridPoint m 0 (k.1 + 1)} : Finset _), v 1 = 0) ∧
      (∀ v ∈ ({stdGridPoint m k.1 0, stdGridPoint m (k.1 + 1) 0} : Finset _), v 2 = 0) :=
    fun {k} ↦
      ⟨fun v hv ↦ by rcases Finset.mem_insert.mp hv with rfl | hv; exacts [hc0.mpr (by omega),
        (Finset.mem_singleton.mp hv) ▸ hc0.mpr (by omega)],
       fun v hv ↦ by rcases Finset.mem_insert.mp hv with rfl | hv; exacts [hc1.mpr rfl,
        (Finset.mem_singleton.mp hv) ▸ hc1.mpr rfl],
       fun v hv ↦ by rcases Finset.mem_insert.mp hv with rfl | hv; exacts [hc2.mpr rfl,
        (Finset.mem_singleton.mp hv) ▸ hc2.mpr rfl]⟩
  refine ⟨hwp, fun ρ hρ ↦ ?_, fun c ρ ↦ ⟨fun ⟨hbr, h0⟩ ↦ ?_, ?_⟩⟩
  · rcases hbr_iff.mp hρ with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    exacts [⟨0, hzero_on_param.1⟩, ⟨1, hzero_on_param.2.1⟩, ⟨2, hzero_on_param.2.2⟩]
  · rcases hbr_iff.mp hbr with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · fin_cases c
      exacts [Or.inl ⟨rfl, k, rfl⟩,
        absurd (hc1.mp (h0 (stdGridPoint m (k.1 + 1) (m - 1 - k.1)) (by simp))) (by omega),
        absurd (hc2.mp (h0 (stdGridPoint m k.1 (m - k.1)) (by simp))) (by omega)]
    · fin_cases c
      exacts [absurd (hc0.mp (h0 (stdGridPoint m 0 k.1) (by simp))) (by omega),
        Or.inr (Or.inl ⟨rfl, k, rfl⟩),
        absurd (hc2.mp (h0 (stdGridPoint m 0 (k.1 + 1)) (by simp))) (by omega)]
    · fin_cases c
      exacts [absurd (hc0.mp (h0 (stdGridPoint m k.1 0) (by simp))) (by omega),
        absurd (hc1.mp (h0 (stdGridPoint m (k.1 + 1) 0) (by simp))) (by omega),
        Or.inr (Or.inr ⟨rfl, k, rfl⟩)]
  · rintro (⟨rfl, k, rfl⟩ | ⟨rfl, k, rfl⟩ | ⟨rfl, k, rfl⟩)
    exacts [⟨hbr_iff.mpr (Or.inl ⟨k, rfl⟩), hzero_on_param.1⟩,
      ⟨hbr_iff.mpr (Or.inr (Or.inl ⟨k, rfl⟩)), hzero_on_param.2.1⟩,
      ⟨hbr_iff.mpr (Or.inr (Or.inr ⟨k, rfl⟩)), hzero_on_param.2.2⟩]

private lemma stdSimplex2_subset_space {m : ℕ} (hm : 1 ≤ m) :
    stdSimplex2 ⊆
      ⋃ τ ∈ (stdPrecomplex m).faces, convexHull ℝ (τ : Set (Fin 3 → ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  intro x hx; obtain ⟨hx0, hxsum⟩ := mem_stdSimplex2_iff.mp hx
  rw [Fin.sum_univ_three] at hxsum
  have hab_le : (m : ℝ) * x 1 + (m : ℝ) * x 2 ≤ (m : ℝ) := by have := hx0 0; nlinarith
  let i : ℕ := Nat.floor ((m : ℝ) * x 1); let j : ℕ := Nat.floor ((m : ℝ) * x 2)
  have hi_le : (i : ℝ) ≤ (m : ℝ) * x 1 := Nat.floor_le (mul_nonneg hmpos.le (hx0 1))
  have hj_le : (j : ℝ) ≤ (m : ℝ) * x 2 := Nat.floor_le (mul_nonneg hmpos.le (hx0 2))
  have hi_lt : (m : ℝ) * x 1 < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_lt : (m : ℝ) * x 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [Set.mem_iUnion₂]
  have hmem_face : ∀ {σ : Finset (Fin 3 → ℝ)}, IsStdTriangle m σ → σ ∈ (stdPrecomplex m).faces :=
    fun {σ} hσ ↦ ⟨Finset.card_pos.mp (by rw [isStdTriangle_card hm hσ]; decide), σ, hσ,
      Finset.Subset.rfl⟩
  by_cases hij : i + j < m
  · by_cases hsum_le : (m : ℝ) * x 1 + (m : ℝ) * x 2 ≤ (i : ℝ) + (j : ℝ) + 1
    · exact ⟨stdUpTriangle m i j, hmem_face (Or.inl ⟨i, j, hij, rfl⟩),
        mem_convexHull_stdUpTriangle_of_ineq hm hij hx hi_le hj_le hsum_le⟩
    · push Not at hsum_le
      have hij2 : i + j + 2 ≤ m := by
        have : i + j + 1 < m := by
          exact_mod_cast (show ((i + j + 1 : ℕ) : ℝ) < (m : ℝ) by push_cast; linarith)
        omega
      exact ⟨stdDownTriangle m i j, hmem_face (Or.inr ⟨i, j, hij2, rfl⟩),
        mem_convexHull_stdDownTriangle_of_ineq hm hij2 hx hi_lt.le hj_lt.le hsum_le.le⟩
  · have hij_eq : i + j = m := by
      have : i + j ≤ m := by
        exact_mod_cast (show ((i + j : ℕ) : ℝ) ≤ (m : ℝ) by push_cast; linarith)
      omega
    have hx1 : x 1 = (i : ℝ) / (m : ℝ) :=
      (eq_div_iff hm0).mpr (by linarith [show (i : ℝ) + j = m by exact_mod_cast hij_eq])
    have hx2 : x 2 = (j : ℝ) / (m : ℝ) :=
      (eq_div_iff hm0).mpr (by linarith [show (i : ℝ) + j = m by exact_mod_cast hij_eq])
    have hx0_eq : x 0 = 0 := by
      have h12 : x 1 + x 2 = 1 := by
        rw [hx1, hx2, ← add_div, show (i : ℝ) + j = m by exact_mod_cast hij_eq, div_self hm0]
      linarith
    have hxeq : x = stdGridPoint m i j := by
      ext c; fin_cases c
      exacts [by simp [hx0_eq, show m - i - j = 0 by omega], by simp [hx1], by simp [hx2]]
    by_cases hi0 : 0 < i
    · exact ⟨stdUpTriangle m (i - 1) j, hmem_face (Or.inl ⟨i - 1, j, by omega, rfl⟩),
        subset_convexHull ℝ _ (by
          rw [Finset.mem_coe, hxeq, stdUpTriangle]; simp [show i - 1 + 1 = i by omega])⟩
    · exact ⟨stdUpTriangle m 0 (j - 1), hmem_face (Or.inl ⟨0, j - 1, by omega, rfl⟩),
        subset_convexHull ℝ _ (by
          rw [Finset.mem_coe, hxeq, stdUpTriangle]
          simp [show i = 0 by omega, show j - 1 + 1 = j by omega])⟩

private lemma edge_pseudomanifold_stdPrecomplex {m : ℕ} (hm : 1 ≤ m) (c : Fin 3) :
    (edgeSubcomplex (stdPrecomplex m) c).IsWeakPseudomanifold 1 ∧
      ∀ τ, (edgeSubcomplex (stdPrecomplex m) c).IsBoundaryRidge 1 τ ↔
        ∃ c' ≠ c, τ = {simplexVertex c'} := by
  classical
  have hedge := (stdPrecomplex_pseudomanifold_and_boundary hm).2.2
  have haux : ∀ (c₀ c₁ c₂ : Fin 3) (q : Fin (m + 1) → (Fin 3 → ℝ)),
      Function.Injective q → edgeSubcomplex (stdPrecomplex m) c₀ = pathPrecomplex q →
      q 0 = simplexVertex c₁ → q (Fin.last m) = simplexVertex c₂ →
      c₁ ≠ c₀ → c₂ ≠ c₀ → (∀ c' ≠ c₀, c' = c₁ ∨ c' = c₂) →
      (edgeSubcomplex (stdPrecomplex m) c₀).IsWeakPseudomanifold 1 ∧
        ∀ τ, (edgeSubcomplex (stdPrecomplex m) c₀).IsBoundaryRidge 1 τ ↔
          ∃ c' ≠ c₀, τ = {simplexVertex c'} := by
    intro c₀ c₁ c₂ q hq_inj hedge_eq hq0 hql hc1 hc2 hall
    rw [hedge_eq]; obtain ⟨hwp, hbr⟩ := isWeakPseudomanifold_pathPrecomplex hm hq_inj
    refine ⟨hwp, fun τ ↦ (hbr τ).trans ?_⟩; rw [hq0, hql]
    exact ⟨by rintro (rfl | rfl); exacts [⟨c₁, hc1, rfl⟩, ⟨c₂, hc2, rfl⟩],
      by rintro ⟨c', hc', rfl⟩; rcases hall c' hc' with rfl | rfl <;> simp⟩
  fin_cases c
  · refine haux 0 2 1 (fun k ↦ stdGridPoint m k.1 (m - k.1))
      (fun a b h ↦ Fin.ext (Prod.mk.inj (stdGridPoint_injective hm h)).1)
      (SetLike.ext fun τ ↦ ?_) (by simp [hm]) (by simp [hm]) (by decide) (by decide)
      (fun c' hc' ↦ by fin_cases c' <;> simp_all)
    rw [mem_edgeSubcomplex_iff]; change (τ.Nonempty ∧ _) ↔ τ.Nonempty ∧ ∃ k : Fin m, τ ⊆ _
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨ρ, hbr, h0, hsub⟩
      rcases (hedge 0 ρ).mp ⟨hbr, h0⟩ with ⟨-, k, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      exacts [⟨k, hsub.trans fun x hx ↦ by
        simpa [show m - (k.1 + 1) = m - 1 - k.1 by omega] using hx⟩,
        absurd h (by decide), absurd h (by decide)]
    · rintro ⟨k, hsub⟩; obtain ⟨hbr, h0⟩ := (hedge 0 _).mpr (Or.inl ⟨rfl, k, rfl⟩)
      exact ⟨_, hbr, h0, hsub.trans fun x hx ↦ by
        simpa [show m - (k.1 + 1) = m - 1 - k.1 by omega] using hx⟩
  · refine haux 1 0 2 (fun k ↦ stdGridPoint m 0 k.1)
      (fun a b h ↦ Fin.ext (Prod.mk.inj (stdGridPoint_injective hm h)).2)
      (SetLike.ext fun τ ↦ ?_) (by simp [hm]) (by simp [hm]) (by decide) (by decide)
      (fun c' hc' ↦ by fin_cases c' <;> simp_all)
    rw [mem_edgeSubcomplex_iff]; change (τ.Nonempty ∧ _) ↔ τ.Nonempty ∧ ∃ k : Fin m, τ ⊆ _
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨ρ, hbr, h0, hsub⟩
      rcases (hedge 1 ρ).mp ⟨hbr, h0⟩ with ⟨h, -⟩ | ⟨-, k, rfl⟩ | ⟨h, -⟩
      exacts [absurd h (by decide), ⟨k, hsub⟩, absurd h (by decide)]
    · rintro ⟨k, hsub⟩
      obtain ⟨hbr, h0⟩ := (hedge 1 _).mpr (Or.inr (Or.inl ⟨rfl, k, rfl⟩)); exact ⟨_, hbr, h0, hsub⟩
  · refine haux 2 0 1 (fun k ↦ stdGridPoint m k.1 0)
      (fun a b h ↦ Fin.ext (Prod.mk.inj (stdGridPoint_injective hm h)).1)
      (SetLike.ext fun τ ↦ ?_) (by simp [hm]) (by simp [hm]) (by decide) (by decide)
      (fun c' hc' ↦ by fin_cases c' <;> simp_all)
    rw [mem_edgeSubcomplex_iff]; change (τ.Nonempty ∧ _) ↔ τ.Nonempty ∧ ∃ k : Fin m, τ ⊆ _
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨ρ, hbr, h0, hsub⟩
      rcases (hedge 2 ρ).mp ⟨hbr, h0⟩ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, k, rfl⟩
      exacts [absurd h (by decide), absurd h (by decide), ⟨k, hsub⟩]
    · rintro ⟨k, hsub⟩
      obtain ⟨hbr, h0⟩ := (hedge 2 _).mpr (Or.inr (Or.inr ⟨rfl, k, rfl⟩)); exact ⟨_, hbr, h0, hsub⟩

/-- The standard triangular $m$-subdivision $\mathcal{T}_m$ of $\Delta^2$ ($1 \le m$), whose
elementary triangles are the $\binom{m + 1}{2}$ upward triangles and $\binom{m}{2}$ downward
triangles on the barycentric grid of resolution $m$. -/
noncomputable def stdTriangulation2D (m : ℕ) (hm : 1 ≤ m) : SimplexTriangulation2D where
  toSimplicialComplex :=
    { toPreAbstractSimplicialComplex := stdPrecomplex m
      indep := fun {τ} hτ ↦ by
        obtain ⟨-, σ, hσ, hsub⟩ := hτ
        exact (isStdTriangle_affineIndependent hm hσ).comp_embedding
          ⟨fun u : ↥τ ↦ ⟨u.1, hsub u.2⟩,
            fun _ _ heq ↦ Subtype.ext (congrArg (Subtype.val : ↥σ → _) heq)⟩
      inter_subset_convexHull := fun hs ht ↦ by
        obtain ⟨-, σ₁, hσ₁, hs'⟩ := hs; obtain ⟨-, σ₂, hσ₂, ht'⟩ := ht
        exact stdTriangle_inter_subset_convexHull hm hσ₁ hσ₂ hs' ht' }
  finite_faces := by
    let V : Finset (Fin 3 → ℝ) := (stdGridIndices m).image fun p ↦ stdGridPoint m p.1 p.2
    refine V.powerset.finite_toSet.subset fun τ hτ ↦ ?_
    obtain ⟨-, σ, hσ, hsub⟩ := hτ; rw [Finset.mem_coe, Finset.mem_powerset]
    intro v hv; obtain ⟨p, q, hpq, rfl⟩ := (linear_bounds_on_stdTriangle hm hσ).1 v (hsub hv)
    exact Finset.mem_image.mpr ⟨(p, q), mem_stdGridIndices_iff.mpr hpq, rfl⟩
  isWeakPseudomanifold := (stdPrecomplex_pseudomanifold_and_boundary hm).1
  space_eq := Set.Subset.antisymm
    (Set.iUnion₂_subset fun τ hτ ↦ by
      obtain ⟨-, σ, hσ, hsub⟩ := hτ
      refine convexHull_min (fun v hv ↦ ?_) convex_stdSimplex2
      obtain ⟨p, q, hpq, rfl⟩ := (linear_bounds_on_stdTriangle hm hσ).1 v (hsub hv)
      exact stdGridPoint_mem_stdSimplex2 hm hpq)
    (stdSimplex2_subset_space hm)
  boundary_on_edge := (stdPrecomplex_pseudomanifold_and_boundary hm).2.1
  edge_pseudomanifold := edge_pseudomanifold_stdPrecomplex hm

/-- Membership in `(stdTriangulation2D m hm).faces`: nonempty subsets of upward or downward
elementary grid triangles. -/
theorem mem_faces_stdTriangulation2D_iff {m : ℕ} (hm : 1 ≤ m) {τ : Finset (Fin 3 → ℝ)} :
    τ ∈ (stdTriangulation2D m hm).faces ↔
      τ.Nonempty ∧
        ∃ σ, ((∃ i j, i + j < m ∧ σ = stdUpTriangle m i j) ∨
          (∃ i j, i + j + 2 ≤ m ∧ σ = stdDownTriangle m i j)) ∧ τ ⊆ σ := by
  change τ ∈ (stdPrecomplex m).faces ↔ _; rfl

/-- Elementary triangles of `stdTriangulation2D m hm` are precisely the upward triangles
(`i + j < m`) and downward triangles (`i + j + 2 ≤ m`). -/
theorem mem_elementaryTriangles_stdTriangulation2D_iff {m : ℕ} (hm : 1 ≤ m)
    {σ : Finset (Fin 3 → ℝ)} :
    σ ∈ (stdTriangulation2D m hm).elementaryTriangles ↔
      (∃ i j, i + j < m ∧ σ = stdUpTriangle m i j) ∨
        (∃ i j, i + j + 2 ≤ m ∧ σ = stdDownTriangle m i j) := by
  rw [SimplexTriangulation2D.mem_elementaryTriangles_iff, mem_faces_stdTriangulation2D_iff hm]
  change (σ.Nonempty ∧ ∃ τ, IsStdTriangle m τ ∧ σ ⊆ τ) ∧ σ.card = 3 ↔ IsStdTriangle m σ
  exact ⟨by rintro ⟨⟨-, τ, hτ, hsub⟩, hcard⟩; exact
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, isStdTriangle_card hm hτ]) ▸ hτ,
    fun hσ ↦ ⟨⟨Finset.card_pos.mp (by rw [isStdTriangle_card hm hσ]; decide), σ, hσ,
      Finset.Subset.rfl⟩, isStdTriangle_card hm hσ⟩⟩

/-- The vertex set of `stdTriangulation2D m hm` is the image of `stdGridIndices m` under
`stdGridPoint m`. -/
theorem vertices_stdTriangulation2D {m : ℕ} (hm : 1 ≤ m) :
    (stdTriangulation2D m hm).vertices =
      (fun p : ℕ × ℕ ↦ stdGridPoint m p.1 p.2) '' (stdGridIndices m : Set (ℕ × ℕ)) := by
  ext v; simp only [Geometry.SimplicialComplex.mem_vertices, mem_faces_stdTriangulation2D_iff hm,
    Set.mem_image, Finset.mem_coe, mem_stdGridIndices_iff]
  change (({v} : Finset (Fin 3 → ℝ)).Nonempty ∧ ∃ σ, IsStdTriangle m σ ∧ {v} ⊆ σ) ↔ _
  constructor
  · rintro ⟨-, σ, hσ, hsub⟩
    obtain ⟨p, q, hpq, rfl⟩ :=
      (linear_bounds_on_stdTriangle hm hσ).1 v (Finset.singleton_subset_iff.mp hsub)
    exact ⟨(p, q), hpq, rfl⟩
  · rintro ⟨⟨i, j⟩, hij, rfl⟩; refine ⟨Finset.singleton_nonempty _, ?_⟩
    by_cases hlt : i + j < m
    · exact ⟨stdUpTriangle m i j, Or.inl ⟨i, j, hlt, rfl⟩,
        Finset.singleton_subset_iff.mpr (by simp [stdUpTriangle])⟩
    · by_cases hi0 : 0 < i
      · exact ⟨stdUpTriangle m (i - 1) j, Or.inl ⟨i - 1, j, by omega, rfl⟩,
          Finset.singleton_subset_iff.mpr (by simp [stdUpTriangle, show i - 1 + 1 = i by omega])⟩
      · exact ⟨stdUpTriangle m 0 (j - 1), Or.inl ⟨0, j - 1, by omega, rfl⟩,
          Finset.singleton_subset_iff.mpr
            (by simp [stdUpTriangle, show i = 0 by omega, show j - 1 + 1 = j by omega])⟩

/-- The standard $m$-subdivision has $\binom{m + 2}{2}$ vertices. -/
theorem card_vertices_stdTriangulation2D {m : ℕ} (hm : 1 ≤ m) :
    Set.ncard (stdTriangulation2D m hm).vertices = Nat.choose (m + 2) 2 := by
  rw [vertices_stdTriangulation2D hm, (stdGridPoint_injOn hm).ncard_image,
    Set.ncard_coe_finset, card_stdGridIndices_eq_choose]

/-- Arithmetic form of the vertex count of `stdTriangulation2D m hm`: `(m + 1) * (m + 2) / 2`. -/
theorem card_vertices_stdTriangulation2D_eq_div {m : ℕ} (hm : 1 ≤ m) :
    Set.ncard (stdTriangulation2D m hm).vertices = (m + 1) * (m + 2) / 2 := by
  rw [card_vertices_stdTriangulation2D hm, ← card_stdGridIndices_eq_choose, card_stdGridIndices]

/-- The standard $m$-subdivision has $\binom{m + 2}{2} - 3$ non-corner vertices. -/
theorem card_nonCorner_vertices_stdTriangulation2D {m : ℕ} (hm : 1 ≤ m) :
    Set.ncard ((stdTriangulation2D m hm).vertices \ Set.range simplexVertex) =
      Nat.choose (m + 2) 2 - 3 := by
  have hsub : Set.range simplexVertex ⊆ (stdTriangulation2D m hm).vertices := by
    rintro _ ⟨c, rfl⟩; exact (stdTriangulation2D m hm).simplexVertex_mem_vertices c
  have hfin : (stdTriangulation2D m hm).vertices.Finite := by
    rw [vertices_stdTriangulation2D hm]; exact (stdGridIndices m).finite_toSet.image _
  have hrange : Set.ncard (Set.range simplexVertex) = 3 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ simplexVertex_injective,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Set.ncard_sdiff' hsub hfin, card_vertices_stdTriangulation2D hm, hrange]

/-- The $\ell^\infty$-mesh of `stdTriangulation2D m hm` is at most $1 / m$. -/
theorem mesh_stdTriangulation2D_le {m : ℕ} (hm : 1 ≤ m) :
    (stdTriangulation2D m hm).mesh ≤ 1 / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  refine SimplexTriangulation2D.mesh_le_of_forall_vertex_dist_le (by positivity) ?_
  intro σ hσ u hu v hv
  obtain ⟨hgrid, hstep⟩ := linear_bounds_on_stdTriangle hm
    ((mem_elementaryTriangles_stdTriangulation2D_iff hm).mp hσ)
  obtain ⟨pu, qu, hpu, rfl⟩ := hgrid u hu; obtain ⟨pv, qv, hpv, rfl⟩ := hgrid v hv
  have h1 := hstep _ hu _ hv; have h2 := hstep _ hv _ hu
  rw [dist_pi_le_iff (by positivity)]; intro c
  have habs : ∀ a b : ℝ, (m : ℝ) * a ≤ (m : ℝ) * b + 1 → (m : ℝ) * b ≤ (m : ℝ) * a + 1 →
      |a - b| ≤ 1 / (m : ℝ) := fun a b hle1 hle2 ↦
    abs_le.mpr ⟨by linarith [(div_le_iff₀ hmpos).mpr (by linarith : -(1 : ℝ) ≤ (a - b) * m),
      show -(1 / (m : ℝ)) = -(1 : ℝ) / (m : ℝ) by ring], (le_div_iff₀ hmpos).mpr (by linarith)⟩
  fin_cases c
  · change |stdGridPoint m pu qu 0 - stdGridPoint m pv qv 0| ≤ 1 / (m : ℝ)
    have hsum0 : ∀ {a b : ℕ}, a + b ≤ m →
        stdGridPoint m a b 0 = 1 - (stdGridPoint m a b 1 + stdGridPoint m a b 2) := fun hab ↦ by
      have := (mem_stdSimplex2_iff.mp (stdGridPoint_mem_stdSimplex2 hm hab)).2
      rw [Fin.sum_univ_three] at this; linarith
    rw [hsum0 hpu, hsum0 hpv, show (1 - (stdGridPoint m pu qu 1 + stdGridPoint m pu qu 2)) -
        (1 - (stdGridPoint m pv qv 1 + stdGridPoint m pv qv 2)) =
        (stdGridPoint m pv qv 1 + stdGridPoint m pv qv 2) -
          (stdGridPoint m pu qu 1 + stdGridPoint m pu qu 2) by ring]
    exact habs _ _ h2.2.2 h1.2.2
  · exact habs _ _ h1.1 h2.1
  · exact habs _ _ h1.2.1 h2.2.1

/-- Grid owner assignment `(i + 2 * j) mod 3` on `ℕ × ℕ`, assigning all three colors `{0, 1, 2}`
to the three vertices of every upward and downward elementary triangle. -/
def stdGridOwner (i j : ℕ) : Fin 3 :=
  ⟨(i + 2 * j) % 3, Nat.mod_lt _ (by decide)⟩

/-- Definitional equation for `Geometry.stdGridOwner`. -/
theorem stdGridOwner_def (i j : ℕ) :
    stdGridOwner i j = ⟨(i + 2 * j) % 3, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- Underlying residue of `stdGridOwner i j`. -/
@[simp, grind =]
theorem stdGridOwner_val (i j : ℕ) : (stdGridOwner i j : ℕ) = (i + 2 * j) % 3 := by rfl

/-- Coordinate-level owner assignment on $\mathbb{R}^3$ agreeing with `stdGridOwner` on every
grid vertex `stdGridPoint m i j` ($1 \le m$). -/
noncomputable def stdTriangulationOwner (m : ℕ) (v : Fin 3 → ℝ) : Fin 3 :=
  stdGridOwner (Nat.floor ((m : ℝ) * v 1)) (Nat.floor ((m : ℝ) * v 2))

/-- Definitional equation for `Geometry.stdTriangulationOwner`. -/
theorem stdTriangulationOwner_def (m : ℕ) (v : Fin 3 → ℝ) :
    stdTriangulationOwner m v =
      stdGridOwner (Nat.floor ((m : ℝ) * v 1)) (Nat.floor ((m : ℝ) * v 2)) := by rfl

/-- On every grid vertex `stdGridPoint m i j` ($1 \le m$), `stdTriangulationOwner m` evaluates to
`stdGridOwner i j`. -/
@[simp, grind =]
theorem stdTriangulationOwner_stdGridPoint {m : ℕ} (hm : 1 ≤ m) (i j : ℕ) :
    stdTriangulationOwner m (stdGridPoint m i j) = stdGridOwner i j := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [stdTriangulationOwner, stdGridPoint_one, stdGridPoint_two,
    mul_div_cancel₀ _ hm0, Nat.floor_natCast]

/-- Every elementary triangle of `stdTriangulation2D m hm` contains vertices of all three owners
`{0, 1, 2}` under `stdTriangulationOwner m`. -/
theorem stdTriangulationOwner_image_elementaryTriangle {m : ℕ} (hm : 1 ≤ m)
    {σ : Finset (Fin 3 → ℝ)} (hσ : σ ∈ (stdTriangulation2D m hm).elementaryTriangles) :
    stdTriangulationOwner m '' (σ : Set (Fin 3 → ℝ)) = Set.univ := by
  refine Set.Subset.antisymm (Set.subset_univ _) fun c _ ↦ ?_
  have hc := c.isLt
  rcases (mem_elementaryTriangles_stdTriangulation2D_iff hm).mp hσ with
    ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩
  · rcases (by omega : (c : ℕ) = (i + 2 * j) % 3 ∨ (c : ℕ) = (i + 1 + 2 * j) % 3 ∨
        (c : ℕ) = (i + 2 * (j + 1)) % 3) with h | h | h
    exacts [⟨stdGridPoint m i j, by simp [stdUpTriangle],
        by rw [stdTriangulationOwner_stdGridPoint hm]; exact Fin.ext h.symm⟩,
      ⟨stdGridPoint m (i + 1) j, by simp [stdUpTriangle],
        by rw [stdTriangulationOwner_stdGridPoint hm]; exact Fin.ext h.symm⟩,
      ⟨stdGridPoint m i (j + 1), by simp [stdUpTriangle],
        by rw [stdTriangulationOwner_stdGridPoint hm]; exact Fin.ext h.symm⟩]
  · rcases (by omega : (c : ℕ) = (i + 1 + 2 * j) % 3 ∨ (c : ℕ) = (i + 2 * (j + 1)) % 3 ∨
        (c : ℕ) = (i + 1 + 2 * (j + 1)) % 3) with h | h | h
    exacts [⟨stdGridPoint m (i + 1) j, by simp [stdDownTriangle],
        by rw [stdTriangulationOwner_stdGridPoint hm]; exact Fin.ext h.symm⟩,
      ⟨stdGridPoint m i (j + 1), by simp [stdDownTriangle],
        by rw [stdTriangulationOwner_stdGridPoint hm]; exact Fin.ext h.symm⟩,
      ⟨stdGridPoint m (i + 1) (j + 1), by simp [stdDownTriangle],
        by rw [stdTriangulationOwner_stdGridPoint hm]; exact Fin.ext h.symm⟩]

/-- `SimplexTriangulation2D` is nontrivial (witnessed by $\mathcal{T}_1 \ne \mathcal{T}_2$). -/
instance instNontrivialSimplexTriangulation2D : Nontrivial SimplexTriangulation2D :=
  ⟨stdTriangulation2D 1 (le_refl 1), stdTriangulation2D 2 (by decide), fun h ↦ by
    have hc := congrArg (fun T : SimplexTriangulation2D ↦ Set.ncard T.vertices) h
    rw [card_vertices_stdTriangulation2D (le_refl 1),
      card_vertices_stdTriangulation2D (by decide)] at hc
    exact absurd hc (by decide)⟩

end StandardTriangulation2D

section Witnesses

/-- Positive witness: on $\mathcal{T}_1$, `canonicalSpernerLabelling2D` has an odd number of
panchromatic elementary triangles. -/
theorem odd_ncard_isPanchromatic_canonical_stdOne :
    Odd (Set.ncard {σ : Finset (Fin 3 → ℝ) |
      σ ∈ (stdTriangulation2D 1 (le_refl 1)).elementaryTriangles ∧
        IsPanchromatic 2 canonicalSpernerLabelling2D σ}) :=
  (stdTriangulation2D 1 (le_refl 1)).odd_ncard_isPanchromatic_of_isSpernerLabelling
    (isSpernerLabelling_canonicalSpernerLabelling2D _)

/-- Negative witness: the constant labelling `fun _ ↦ 0` is not a Sperner labelling on
$\mathcal{T}_1$ with respect to the identity corner bijection. -/
theorem not_isSpernerLabelling_const_zero :
    ¬ (stdTriangulation2D 1 (le_refl 1)).IsSpernerLabelling 1 (fun _ ↦ 0) := fun h ↦
  absurd ((SimplexTriangulation2D.isSpernerLabelling_iff.mp h).1 1) (by decide)

/-- Under the non-Sperner constant labelling `fun _ ↦ 0`, $\mathcal{T}_1$ has zero panchromatic
elementary triangles. -/
theorem ncard_isPanchromatic_const_zero_stdOne :
    Set.ncard {σ : Finset (Fin 3 → ℝ) |
      σ ∈ (stdTriangulation2D 1 (le_refl 1)).elementaryTriangles ∧
        IsPanchromatic 2 (fun _ ↦ 0) σ} = 0 := by
  have hemp : {σ : Finset (Fin 3 → ℝ) |
      σ ∈ (stdTriangulation2D 1 (le_refl 1)).elementaryTriangles ∧
        IsPanchromatic 2 (fun _ ↦ 0) σ} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun σ ⟨_, hp⟩ ↦ ?_
    obtain ⟨_, _, h1⟩ := hp.exists_mem_color_eq 1; exact absurd h1 (by decide)
  rw [hemp, Set.ncard_empty]

/-- Positive non-vacuity witness for `SimplexTriangulation2D.IsSpernerLabelling`. -/
theorem exists_isSpernerLabelling :
    ∃ (T : SimplexTriangulation2D) (π : Equiv.Perm (Fin 3)) (L : (Fin 3 → ℝ) → Fin 3),
      T.IsSpernerLabelling π L :=
  ⟨stdTriangulation2D 1 (le_refl 1), 1, canonicalSpernerLabelling2D,
    isSpernerLabelling_canonicalSpernerLabelling2D _⟩

/-- Negative non-tautology witness for `SimplexTriangulation2D.IsSpernerLabelling`. -/
theorem exists_not_isSpernerLabelling :
    ∃ (T : SimplexTriangulation2D) (π : Equiv.Perm (Fin 3)) (L : (Fin 3 → ℝ) → Fin 3),
      ¬ T.IsSpernerLabelling π L :=
  ⟨stdTriangulation2D 1 (le_refl 1), 1, fun _ ↦ 0, not_isSpernerLabelling_const_zero⟩

end Witnesses

end Geometry
