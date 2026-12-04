module

public import PaperLib.Geometry.Discrete.CutAndProject.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Pi

/-!
# Acceptance-Window Partitions and Finite Local Complexity of Cut-and-Project Sets

Acceptance-window cell decompositions and finite local complexity for cut-and-project schemes,
together with a concrete 2-to-1 irrational silver-ratio witness.

## Main definitions

* `PaperLib.EuclideanGeometry.CutAndProjectScheme.cellOne`: the acceptance-window cell
  $P^1(v) = W \cap (W - \kappa(v))$.
* `PaperLib.EuclideanGeometry.CutAndProjectScheme.cellZero`: the complementary cell
  $P^0(v) = W \setminus P^1(v)$.
* `PaperLib.EuclideanGeometry.CutAndProjectScheme.cellSeq`: iterated window cells $P_b$ indexed by
  a list of candidate differences and a bitstring.
* `PaperLib.EuclideanGeometry.CutAndProjectScheme.patchOfBitstring`: the candidate local patch
  determined by a list of lattice vectors and a bitstring.
* `PaperLib.EuclideanGeometry.silverCutAndProjectScheme`: the canonical 2-to-1 silver-ratio
  cut-and-project scheme.

## Main results

* `PaperLib.EuclideanGeometry.CutAndProjectScheme.mem_localPatch_iff_mem_cellOne`: expresses local
  patches around $p(z)$ via candidate differences $v \in V_L$ with $\kappa(z) \in P^1(v)$.
* `PaperLib.EuclideanGeometry.CutAndProjectScheme.localPatch_eq_patchOfBitstring_of_mem_cellSeq`:
  identifies the local patch around $p(z)$ with the bitstring patch whenever $\kappa(z) \in P_b$.
* `PaperLib.EuclideanGeometry.CutAndProjectScheme.hasFiniteLocalComplexity`: every bounded-window
  cut-and-project set with injective combined projection has finite local complexity.
* `PaperLib.EuclideanGeometry.hasFiniteLocalComplexity_silverCutAndProjectScheme`,
  `PaperLib.EuclideanGeometry.uniformlyDiscrete_silverCutAndProjectScheme`: finite local complexity
  and uniform discreteness of the silver-ratio scheme.

## References

* M. Baake and U. Grimm, *Aperiodic Order*, Vol. 1, Encyclopedia of Mathematics and its
  Applications 149, Cambridge University Press, 2013, DOI: `10.1017/cbo9781139025256`.
* Y. Meyer, *Algebraic Numbers and Harmonic Analysis*, North-Holland Mathematical Library 2,
  North-Holland, 1972, DOI: `10.1016/s0924-6509(08)x7032-1`.
* R. V. Moody, *Meyer Sets and Their Duals*, in *The Mathematics of Long-Range Aperiodic Order*,
  Springer, 1997, pp. 403–441, DOI: `10.1007/978-94-015-8784-6_16`.
* J. C. Lagarias, *Geometric Models for Quasicrystals I. Delone Sets of Finite Type*,
  Discrete Comput. Geom. 21 (1999), 161–191, DOI: `10.1007/pl00009413`.
-/

public section

noncomputable section

namespace PaperLib.EuclideanGeometry

/-- The acceptance-window cell `P¹(v) = W ∩ (W - κ(v))` associated with `v ∈ ℤ^N`. -/
def CutAndProjectScheme.cellOne {N d k : ℕ} (S : CutAndProjectScheme N d k)
    (v : Fin N → ℤ) : Set (Fin k → ℝ) :=
  S.window ∩ (fun w ↦ w + S.intProj (CutAndProjectScheme.intLattice v)) ⁻¹' S.window

/-- Membership characterization for `CutAndProjectScheme.cellOne`. -/
@[grind =]
theorem CutAndProjectScheme.mem_cellOne_iff {N d k : ℕ}
    (S : CutAndProjectScheme N d k) (v : Fin N → ℤ) (w : Fin k → ℝ) :
    w ∈ S.cellOne v ↔
      w ∈ S.window ∧ w + S.intProj (CutAndProjectScheme.intLattice v) ∈ S.window :=
  Iff.rfl

/-- Identification of `W ∩ ((fun y ↦ y - κ(v)) '' W)` with `S.cellOne v`. -/
@[simp]
theorem CutAndProjectScheme.inter_sub_image_eq_cellOne {N d k : ℕ}
    (S : CutAndProjectScheme N d k) (v : Fin N → ℤ) :
    S.window ∩
        ((fun y ↦ y - S.intProj (CutAndProjectScheme.intLattice v)) '' S.window) =
      S.cellOne v := by
  ext w
  simp only [Set.mem_inter_iff, Set.mem_image, CutAndProjectScheme.mem_cellOne_iff,
    sub_eq_iff_eq_add]
  constructor
  · rintro ⟨hw, y, hy, rfl⟩
    exact ⟨hw, hy⟩
  · rintro ⟨hw, hadd⟩
    exact ⟨hw, w + S.intProj (CutAndProjectScheme.intLattice v), hadd, rfl⟩

/-- Image-subtraction form of `CutAndProjectScheme.cellOne`. -/
theorem CutAndProjectScheme.cellOne_eq_inter_image_sub {N d k : ℕ}
    (S : CutAndProjectScheme N d k) (v : Fin N → ℤ) :
    S.cellOne v =
      S.window ∩
        ((fun y ↦ y - S.intProj (CutAndProjectScheme.intLattice v)) '' S.window) :=
  (S.inter_sub_image_eq_cellOne v).symm

/-- `S.cellOne v` is contained in `S.window`. -/
theorem CutAndProjectScheme.cellOne_subset_window {N d k : ℕ}
    (S : CutAndProjectScheme N d k) (v : Fin N → ℤ) :
    S.cellOne v ⊆ S.window :=
  Set.inter_subset_left

/-- The complementary acceptance-window cell `P⁰(v) = W \ P¹(v)` associated with `v ∈ ℤ^N`. -/
def CutAndProjectScheme.cellZero {N d k : ℕ} (S : CutAndProjectScheme N d k)
    (v : Fin N → ℤ) : Set (Fin k → ℝ) :=
  S.window \ S.cellOne v

/-- Membership characterization for `CutAndProjectScheme.cellZero`. -/
@[grind =]
theorem CutAndProjectScheme.mem_cellZero_iff {N d k : ℕ}
    (S : CutAndProjectScheme N d k) (v : Fin N → ℤ) (w : Fin k → ℝ) :
    w ∈ S.cellZero v ↔
      w ∈ S.window ∧ w + S.intProj (CutAndProjectScheme.intLattice v) ∉ S.window := by
  rw [CutAndProjectScheme.cellZero, Set.mem_sdiff, CutAndProjectScheme.mem_cellOne_iff]
  tauto

/-- `S.cellZero v` is contained in `S.window`. -/
theorem CutAndProjectScheme.cellZero_subset_window {N d k : ℕ}
    (S : CutAndProjectScheme N d k) (v : Fin N → ℤ) :
    S.cellZero v ⊆ S.window :=
  Set.sdiff_subset

/-- A vector `y ∈ ℝ^d` lies in the scale-`L` local patch around `p(z)` if and only if `y = p(v)`
for some candidate difference `v ∈ S.candidateSet L` with `κ(z) ∈ S.cellOne v`. -/
theorem CutAndProjectScheme.mem_localPatch_iff_mem_cellOne {N d k : ℕ}
    (S : CutAndProjectScheme N d k) (L : ℝ) {z : Fin N → ℤ}
    (hz : S.intProj (CutAndProjectScheme.intLattice z) ∈ S.window)
    (y : Fin d → ℝ) :
    y ∈ localPatch S.pointSet L (S.physProj (CutAndProjectScheme.intLattice z)) ↔
      ∃ v ∈ S.candidateSet L,
        S.physProj (CutAndProjectScheme.intLattice v) = y ∧
          S.intProj (CutAndProjectScheme.intLattice z) ∈ S.cellOne v := by
  rw [mem_localPatch_iff, CutAndProjectScheme.mem_pointSet_iff]
  constructor
  · rintro ⟨⟨z', hz'W, hz'p⟩, hyL⟩
    refine ⟨z' - z, ?_, ?_, ?_⟩
    · rw [CutAndProjectScheme.mem_candidateSet_iff, CutAndProjectScheme.intLattice_sub,
        map_sub, hz'p, add_sub_cancel_left, mem_ball_zero_iff]
      exact ⟨hyL, map_sub S.intProj _ _ ▸ Set.sub_mem_sub hz'W hz⟩
    · rw [CutAndProjectScheme.intLattice_sub, map_sub, hz'p, add_sub_cancel_left]
    · rw [CutAndProjectScheme.mem_cellOne_iff, CutAndProjectScheme.intLattice_sub, map_sub,
        add_sub_cancel]
      exact ⟨hz, hz'W⟩
  · rintro ⟨v, hv_cand, rfl, hv1⟩
    rw [CutAndProjectScheme.mem_candidateSet_iff, mem_ball_zero_iff] at hv_cand
    rw [CutAndProjectScheme.mem_cellOne_iff] at hv1
    refine ⟨⟨z + v, ?_, ?_⟩, hv_cand.1⟩
    · rw [CutAndProjectScheme.intLattice_add, map_add]
      exact hv1.2
    · rw [CutAndProjectScheme.intLattice_add, map_add]

/-- Iterated acceptance-window cell `P_b = W ∩ ⋂_i P^{b_i}(v_i)` associated with a list of
candidate lattice vectors `vs` and a bitstring `bs`. -/
def CutAndProjectScheme.cellSeq {N d k : ℕ} (S : CutAndProjectScheme N d k)
    (vs : List (Fin N → ℤ)) (bs : List Bool) : Set (Fin k → ℝ) :=
  (vs.zip bs).foldl
    (fun acc p ↦ acc ∩ if p.2 then S.cellOne p.1 else S.cellZero p.1)
    S.window

/-- Base case of `CutAndProjectScheme.cellSeq` on an empty vector list. -/
@[simp]
theorem CutAndProjectScheme.cellSeq_nil_left {N d k : ℕ} (S : CutAndProjectScheme N d k)
    (bs : List Bool) : S.cellSeq [] bs = S.window := by rfl

/-- Base case of `CutAndProjectScheme.cellSeq` on an empty bitstring. -/
@[simp]
theorem CutAndProjectScheme.cellSeq_nil_right {N d k : ℕ} (S : CutAndProjectScheme N d k)
    (vs : List (Fin N → ℤ)) : S.cellSeq vs [] = S.window := by
  cases vs <;> rfl

/-- Prefix recursion for `CutAndProjectScheme.cellSeq`. -/
@[simp]
theorem CutAndProjectScheme.cellSeq_snoc {N d k : ℕ} (S : CutAndProjectScheme N d k)
    {vs : List (Fin N → ℤ)} {bs : List Bool} (hlen : vs.length = bs.length)
    (v : Fin N → ℤ) (b : Bool) :
    S.cellSeq (vs ++ [v]) (bs ++ [b]) =
      S.cellSeq vs bs ∩ if b then S.cellOne v else S.cellZero v := by
  simp only [CutAndProjectScheme.cellSeq, List.zip_append hlen, List.zip_cons_cons,
    List.zip_nil_right, List.foldl_concat]

private lemma mem_foldl_inter {α β : Type*} (f : β → Set α) (l : List β)
    (A : Set α) (x : α) :
    x ∈ l.foldl (fun acc b ↦ acc ∩ f b) A ↔ x ∈ A ∧ ∀ b ∈ l, x ∈ f b := by
  induction l generalizing A with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, ih, Set.mem_inter_iff, List.mem_cons, forall_eq_or_imp,
      and_assoc]

/-- Membership characterization for `CutAndProjectScheme.cellSeq`. -/
theorem CutAndProjectScheme.mem_cellSeq_iff {N d k : ℕ}
    (S : CutAndProjectScheme N d k) (vs : List (Fin N → ℤ)) (bs : List Bool)
    (w : Fin k → ℝ) :
    w ∈ S.cellSeq vs bs ↔
      w ∈ S.window ∧
        ∀ p ∈ vs.zip bs, w ∈ if p.2 then S.cellOne p.1 else S.cellZero p.1 := by
  rw [CutAndProjectScheme.cellSeq]
  exact mem_foldl_inter (fun p ↦ if p.2 then S.cellOne p.1 else S.cellZero p.1)
    (vs.zip bs) S.window w

/-- Every point of `S.window` lies in `S.cellSeq vs bs` for some bitstring `bs` of length
`vs.length`. -/
theorem CutAndProjectScheme.exists_bitstring_mem_cellSeq {N d k : ℕ}
    (S : CutAndProjectScheme N d k) (vs : List (Fin N → ℤ)) {w : Fin k → ℝ}
    (hw : w ∈ S.window) :
    ∃ bs : List Bool, bs.length = vs.length ∧ w ∈ S.cellSeq vs bs := by
  induction vs using List.reverseRecOn with
  | nil => exact ⟨[], rfl, by simp [hw]⟩
  | append_singleton vs v ih =>
    rcases ih with ⟨bs, hlen, hw_seq⟩
    by_cases h1 : w + S.intProj (CutAndProjectScheme.intLattice v) ∈ S.window
    · refine ⟨bs ++ [true], by simp [hlen], ?_⟩
      rw [S.cellSeq_snoc hlen.symm]
      exact ⟨hw_seq, by simp [CutAndProjectScheme.mem_cellOne_iff, hw, h1]⟩
    · refine ⟨bs ++ [false], by simp [hlen], ?_⟩
      rw [S.cellSeq_snoc hlen.symm]
      exact ⟨hw_seq, by simp [CutAndProjectScheme.mem_cellZero_iff, hw, h1]⟩

/-- The candidate patch `{ p(v_i) | b_i = true }` determined by a list of candidate lattice
vectors `vs` and a bitstring `bs`. -/
def CutAndProjectScheme.patchOfBitstring {N d k : ℕ} (S : CutAndProjectScheme N d k)
    (vs : List (Fin N → ℤ)) (bs : List Bool) : Set (Fin d → ℝ) :=
  { y | ∃ p ∈ vs.zip bs, p.2 = true ∧
    S.physProj (CutAndProjectScheme.intLattice p.1) = y }

/-- Membership characterization for `CutAndProjectScheme.patchOfBitstring`. -/
@[grind =]
theorem CutAndProjectScheme.mem_patchOfBitstring_iff {N d k : ℕ}
    (S : CutAndProjectScheme N d k) (vs : List (Fin N → ℤ)) (bs : List Bool)
    (y : Fin d → ℝ) :
    y ∈ S.patchOfBitstring vs bs ↔
      ∃ p ∈ vs.zip bs, p.2 = true ∧
        S.physProj (CutAndProjectScheme.intLattice p.1) = y := Iff.rfl

private lemma exists_mem_zip_of_mem_left {α β : Type*} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length →
      ∀ {a : α}, a ∈ l₁ → ∃ b : β, (a, b) ∈ l₁.zip l₂
  | [], [], _, _, ha => by simp at ha
  | a' :: l₁, b' :: l₂, hlen, a, ha => by
    simp only [List.zip_cons_cons, List.mem_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b', Or.inl rfl⟩
    · obtain ⟨b, hb⟩ := exists_mem_zip_of_mem_left (Nat.succ.inj hlen) ha
      exact ⟨b, Or.inr hb⟩

/-- Whenever `κ(z)` lies in `S.cellSeq vs bs` for a list `vs` enumerating `S.candidateSet L`
and a bitstring `bs` of matching length, the scale-`L` local patch around `p(z)` equals
`S.patchOfBitstring vs bs`. -/
theorem CutAndProjectScheme.localPatch_eq_patchOfBitstring_of_mem_cellSeq {N d k : ℕ}
    (S : CutAndProjectScheme N d k) {L : ℝ} {vs : List (Fin N → ℤ)}
    (hvs : ∀ v, v ∈ vs ↔ v ∈ S.candidateSet L)
    {bs : List Bool} (hlen : vs.length = bs.length)
    {z : Fin N → ℤ} (hz : S.intProj (CutAndProjectScheme.intLattice z) ∈ S.cellSeq vs bs) :
    localPatch S.pointSet L (S.physProj (CutAndProjectScheme.intLattice z)) =
      S.patchOfBitstring vs bs := by
  rw [S.mem_cellSeq_iff] at hz
  rcases hz with ⟨hzW, hz_all⟩
  ext y
  rw [S.mem_localPatch_iff_mem_cellOne L hzW, S.mem_patchOfBitstring_iff]
  constructor
  · rintro ⟨v, hv_cand, hvp, hv1⟩
    obtain ⟨b, hpair⟩ := exists_mem_zip_of_mem_left hlen ((hvs v).mpr hv_cand)
    have hcell := hz_all (v, b) hpair
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte,
        CutAndProjectScheme.mem_cellZero_iff] at hcell
      rw [CutAndProjectScheme.mem_cellOne_iff] at hv1
      exact absurd hv1.2 hcell.2
    | true =>
      exact ⟨(v, true), hpair, rfl, hvp⟩
  · rintro ⟨⟨v, b⟩, hpair, hb, hvp⟩
    dsimp only at hb hvp
    subst hb
    have hv_mem : v ∈ vs := (List.of_mem_zip hpair).1
    have hcell := hz_all (v, true) hpair
    simp only [↓reduceIte] at hcell
    exact ⟨v, (hvs v).mp hv_mem, hvp, hcell⟩

/-- If the combined linear map `z ↦ (S.physProj z, S.intProj z)` is injective and `S.window`
is bounded, then `S.pointSet` has finite local complexity. -/
theorem CutAndProjectScheme.hasFiniteLocalComplexity {N d k : ℕ}
    (S : CutAndProjectScheme N d k)
    (hker : LinearMap.ker (S.physProj.prod S.intProj) = ⊥)
    (hW : Bornology.IsBounded S.window) :
    HasFiniteLocalComplexity S.pointSet := by
  rw [hasFiniteLocalComplexity_iff]
  intro L _
  classical
  have hfin := S.finite_candidateSet hker hW L
  let vs : List (Fin N → ℤ) := hfin.toFinset.toList
  have hvs : ∀ v, v ∈ vs ↔ v ∈ S.candidateSet L := fun v ↦ by
    simp [vs]
  let Φ : (Fin vs.length → Bool) → Set (Fin d → ℝ) :=
    fun f ↦ S.patchOfBitstring vs (List.ofFn f)
  refine (Set.finite_range Φ).subset ?_
  rintro P ⟨x, hx, rfl⟩
  rw [CutAndProjectScheme.mem_pointSet_iff] at hx
  rcases hx with ⟨z, hzW, rfl⟩
  obtain ⟨bs, hlen, hz_seq⟩ := S.exists_bitstring_mem_cellSeq vs hzW
  let f : Fin vs.length → Bool := fun i ↦ bs[i.1]
  have hof : List.ofFn f = bs := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi₁ hi₂
      simp [f]
  rw [← hof] at hlen hz_seq
  exact ⟨f, (S.localPatch_eq_patchOfBitstring_of_mem_cellSeq hvs hlen.symm hz_seq).symm⟩

/-- Canonical 2-to-1 cut-and-project scheme with physical projection `(x₀, x₁) ↦ x₀ + √2 x₁`,
internal projection `(x₀, x₁) ↦ x₀ - √2 x₁`, and acceptance window `[-1, 1]`. -/
def silverCutAndProjectScheme : CutAndProjectScheme 2 1 1 where
  physProj :=
    { toFun := fun x _ ↦ x 0 + Real.sqrt 2 * x 1
      map_add' := fun x y ↦ by ext _; simp; ring
      map_smul' := fun c x ↦ by ext _; simp; ring }
  intProj :=
    { toFun := fun x _ ↦ x 0 - Real.sqrt 2 * x 1
      map_add' := fun x y ↦ by ext _; simp; ring
      map_smul' := fun c x ↦ by ext _; simp; ring }
  window := { w | w 0 ∈ Set.Icc (-1) 1 }

private lemma ker_silverCutAndProjectScheme :
    LinearMap.ker
      (silverCutAndProjectScheme.physProj.prod silverCutAndProjectScheme.intProj) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have h1 : x 0 + Real.sqrt 2 * x 1 = 0 := by
    simpa [silverCutAndProjectScheme] using congr_fun (Prod.ext_iff.mp hx).1 0
  have h2 : x 0 - Real.sqrt 2 * x 1 = 0 := by
    simpa [silverCutAndProjectScheme] using congr_fun (Prod.ext_iff.mp hx).2 0
  have hx0 : x 0 = 0 := by linarith
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hx1 : x 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hsqrt_ne
  ext i
  fin_cases i
  · exact hx0
  · exact hx1

private lemma isBounded_window_silverCutAndProjectScheme :
    Bornology.IsBounded silverCutAndProjectScheme.window := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := 1)).subset ?_
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i
  exact abs_le.mpr hw

/-- `silverCutAndProjectScheme.pointSet` has finite local complexity. -/
theorem hasFiniteLocalComplexity_silverCutAndProjectScheme :
    HasFiniteLocalComplexity silverCutAndProjectScheme.pointSet :=
  silverCutAndProjectScheme.hasFiniteLocalComplexity
    ker_silverCutAndProjectScheme isBounded_window_silverCutAndProjectScheme

/-- `silverCutAndProjectScheme.pointSet` is uniformly discrete. -/
theorem uniformlyDiscrete_silverCutAndProjectScheme :
    ∃ ρ > 0, ∀ x ∈ silverCutAndProjectScheme.pointSet,
      ∀ y ∈ silverCutAndProjectScheme.pointSet, x ≠ y → ρ ≤ ‖x - y‖ :=
  silverCutAndProjectScheme.uniformlyDiscrete
    ker_silverCutAndProjectScheme isBounded_window_silverCutAndProjectScheme

end PaperLib.EuclideanGeometry

end
