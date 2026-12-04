module

public import PaperLib.GroupTheory.AsymptoticRigidity.BurgerMozesComplex
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Reduced-Word Tree Geometry on `freeCayleyTree X` (`FreeCayleyGeometry`)

Under standard Lean axioms, combinatorial tree geometry on `freeCayleyTree X`: reduced-word metric
`wordDist`,
rootward `parent`, `parentColor`, `firstStep`, finite `ball`/`sphere`, half-tree branches
`inBranch`, edge-cut separation (`eq_of_inBranch_adj`), and left translations `leftTrans`.
-/

@[expose] public section

open SimpleGraph

namespace Group.BurgerMozes

section TreeGeometry

variable {X : Type*} [DecidableEq X]

lemma signedGen_toWord (l : X × Bool) : (signedGen l).toWord = [l] := by
  rw [signedGen_eq_mk, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]

lemma norm_signedGen (l : X × Bool) : FreeGroup.norm (signedGen l) = 1 := by
  rw [FreeGroup.norm, signedGen_toWord]
  rfl

/-- Tree distance between vertices `u` and `v` of `freeCayleyTree X`, defined as the reduced-word
length `FreeGroup.norm (u⁻¹ * v)`. -/
def wordDist (u v : FreeGroup X) : ℕ :=
  FreeGroup.norm (u⁻¹ * v)

@[simp] lemma wordDist_self (u : FreeGroup X) : wordDist u u = 0 := by
  rw [wordDist, inv_mul_cancel, FreeGroup.norm_one]

lemma wordDist_eq_zero {u v : FreeGroup X} : wordDist u v = 0 ↔ u = v := by
  rw [wordDist, FreeGroup.norm_eq_zero, inv_mul_eq_one, eq_comm]

lemma wordDist_comm (u v : FreeGroup X) : wordDist u v = wordDist v u := by
  rw [wordDist, wordDist, ← FreeGroup.norm_inv_eq, mul_inv_rev, inv_inv]

lemma wordDist_triangle (u v w : FreeGroup X) : wordDist u w ≤ wordDist u v + wordDist v w := by
  rw [wordDist, wordDist, wordDist]
  have h : u⁻¹ * w = (u⁻¹ * v) * (v⁻¹ * w) := by group
  rw [h]
  exact FreeGroup.norm_mul_le _ _

@[simp] lemma wordDist_mul_left (z u v : FreeGroup X) :
    wordDist (z * u) (z * v) = wordDist u v := by
  rw [wordDist, wordDist]
  congr 1
  group

@[simp] lemma wordDist_one_left (u : FreeGroup X) : wordDist 1 u = FreeGroup.norm u := by
  rw [wordDist, inv_one, one_mul]

@[simp] lemma wordDist_one_right (u : FreeGroup X) : wordDist u 1 = FreeGroup.norm u := by
  rw [wordDist_comm, wordDist_one_left]

lemma wordDist_eq_one_iff_adj {u v : FreeGroup X} :
    wordDist u v = 1 ↔ (freeCayleyTree X).Adj u v := by
  rw [freeCayleyTree_adj_iff]
  constructor
  · intro h
    rw [wordDist, FreeGroup.norm] at h
    rcases hlen : (u⁻¹ * v).toWord with _ | ⟨l, tl⟩
    · rw [hlen] at h; simp at h
    · rw [hlen] at h
      have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst htl
      refine ⟨l, ?_⟩
      have hmk : u⁻¹ * v = signedGen l := by
        rw [← FreeGroup.mk_toWord (x := u⁻¹ * v), hlen, signedGen_eq_mk]
      exact eq_mul_of_inv_mul_eq hmk
  · rintro ⟨l, rfl⟩
    rw [wordDist, inv_mul_cancel_left, norm_signedGen]

/-- Every automorphism of `freeCayleyTree X` preserves `wordDist`. -/
lemma wordDist_map (g : freeCayleyTree X ≃g freeCayleyTree X) (u v : FreeGroup X) :
    wordDist (g u) (g v) = wordDist u v := by
  have hle : ∀ (n : ℕ) (h : freeCayleyTree X ≃g freeCayleyTree X) (x y : FreeGroup X),
      wordDist x y ≤ n → wordDist (h x) (h y) ≤ n := by
    intro n
    induction n with
    | zero =>
      intro h x y hxy
      have heq : x = y := wordDist_eq_zero.mp (Nat.eq_zero_of_le_zero hxy)
      rw [heq, wordDist_self]
    | succ n ih =>
      intro h x y hxy
      by_cases h0 : wordDist x y = 0
      · rw [wordDist_eq_zero.mp h0, wordDist_self]; exact Nat.zero_le _
      · rcases hw : (x⁻¹ * y).toWord with _ | ⟨l, tl⟩
        · exfalso
          exact h0 (by rw [wordDist, FreeGroup.norm, hw]; rfl)
        · let z : FreeGroup X := x * signedGen l
          have hxz : (freeCayleyTree X).Adj x z := (freeCayleyTree_adj_iff x z).mpr ⟨l, rfl⟩
          have hzy : wordDist z y ≤ n := by
            have hinv : z⁻¹ * y = FreeGroup.mk tl := by
              have hxy_eq : x⁻¹ * y = FreeGroup.mk (l :: tl) := by
                rw [← FreeGroup.mk_toWord (x := x⁻¹ * y), hw]
              have hstep : z⁻¹ * y = (signedGen l)⁻¹ * (x⁻¹ * y) := by
                simp only [z, mul_inv_rev, mul_assoc]
              have hmk : FreeGroup.mk (l :: tl) = signedGen l * FreeGroup.mk tl := by
                rw [signedGen_eq_mk, FreeGroup.mul_mk, List.singleton_append]
              rw [hstep, hxy_eq, hmk, inv_mul_cancel_left]
            have hle_tl : wordDist z y ≤ tl.length := by
              rw [wordDist, hinv]
              exact FreeGroup.norm_mk_le
            have hlen_xy : wordDist x y = tl.length + 1 := by
              rw [wordDist, FreeGroup.norm, hw, List.length_cons]
            omega
          have h1 : wordDist (h x) (h z) = 1 :=
            wordDist_eq_one_iff_adj.mpr (h.map_rel_iff.mpr hxz)
          have h2 : wordDist (h z) (h y) ≤ n := ih h z y hzy
          exact (wordDist_triangle (h x) (h z) (h y)).trans (by omega)
  exact le_antisymm (hle _ g u v le_rfl)
    (by simpa using hle _ g.symm (g u) (g v) le_rfl)

lemma freeGroupParity_eq_pow_norm (u : FreeGroup X) :
    freeGroupParity X u = (Multiplicative.ofAdd (1 : ZMod 2)) ^ (FreeGroup.norm u) := by
  have hmk : ∀ L : List (X × Bool),
      freeGroupParity X (FreeGroup.mk L) = (Multiplicative.ofAdd (1 : ZMod 2)) ^ L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons l tl ih =>
      have : FreeGroup.mk (l :: tl) = signedGen l * FreeGroup.mk tl := by
        rw [signedGen_eq_mk, FreeGroup.mul_mk]; rfl
      rw [this, map_mul, freeGroupParity_signedGen, ih, List.length_cons, pow_succ']
  conv_lhs => rw [← FreeGroup.mk_toWord (x := u)]
  rw [hmk]
  rfl

lemma freeGroupParity_eq_one_iff_even_norm (u : FreeGroup X) :
    freeGroupParity X u = 1 ↔ Even (FreeGroup.norm u) := by
  rw [freeGroupParity_eq_pow_norm]
  constructor
  · intro h
    have h0 : ((FreeGroup.norm u : ℕ) : ZMod 2) = 0 := by
      have ht := congrArg Multiplicative.toAdd h
      simpa [toAdd_pow, toAdd_ofAdd] using ht
    have hdvd : 2 ∣ FreeGroup.norm u := (ZMod.natCast_eq_zero_iff (FreeGroup.norm u) 2).mp h0
    exact even_iff_two_dvd.mpr hdvd
  · rintro ⟨k, hk⟩
    rw [hk, ← two_mul, pow_mul]
    have hsq : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
    rw [hsq, one_pow]

lemma freeGroupParity_ne_one_iff_odd_norm (u : FreeGroup X) :
    freeGroupParity X u ≠ 1 ↔ Odd (FreeGroup.norm u) := by
  rw [ne_eq, freeGroupParity_eq_one_iff_even_norm, Nat.not_even_iff_odd]

lemma wordDist_adj_diff_one {u w : FreeGroup X} (h : (freeCayleyTree X).Adj u w)
    (x : FreeGroup X) :
    wordDist w x = wordDist u x + 1 ∨ wordDist u x = wordDist w x + 1 := by
  have h1 : wordDist u w = 1 := wordDist_eq_one_iff_adj.mpr h
  have hle1 : wordDist w x ≤ wordDist u x + 1 := by
    rw [wordDist_comm u w] at h1
    exact (wordDist_triangle w u x).trans (by omega)
  have hle2 : wordDist u x ≤ wordDist w x + 1 :=
    (wordDist_triangle u w x).trans (by omega)
  have hne : wordDist w x ≠ wordDist u x := by
    intro heq
    have hpar_eq : freeGroupParity X (w⁻¹ * x) = freeGroupParity X (u⁻¹ * x) := by
      rw [freeGroupParity_eq_pow_norm, freeGroupParity_eq_pow_norm]
      exact congrArg _ heq
    rcases (freeCayleyTree_adj_iff u w).mp h with ⟨l, rfl⟩
    rw [mul_inv_rev, mul_assoc, ← signedGen_invLetter, map_mul,
      freeGroupParity_signedGen] at hpar_eq
    simp at hpar_eq
  omega

/-- Multiplying on the left by a signed letter either cancels the head of `u.toWord` or
prepends it. -/
lemma toWord_signedGen_mul (l : X × Bool) (u : FreeGroup X) :
    (signedGen l * u).toWord =
      match u.toWord with
      | [] => [l]
      | hd :: tl => if l = invLetter hd then tl else l :: hd :: tl := by
  rw [FreeGroup.toWord_mul, signedGen_toWord, List.singleton_append, FreeGroup.reduce.cons,
    FreeGroup.reduce_toWord]
  cases hu : u.toWord with
  | nil => rfl
  | cons hd tl =>
    rcases l with ⟨a, sa⟩
    rcases hd with ⟨b, sb⟩
    by_cases h : a = b ∧ sa = !sb
    · simp [h]
    · simp [h]

/-- Multiplying on the right by `signedGen l` acts on `u⁻¹.toWord` by prepending or cancelling
`invLetter l`. -/
lemma toWord_inv_mul_signedGen (u : FreeGroup X) (l : X × Bool) :
    (u * signedGen l)⁻¹.toWord =
      match u⁻¹.toWord with
      | [] => [invLetter l]
      | hd :: tl => if hd = l then tl else invLetter l :: hd :: tl := by
  have hinv : (u * signedGen l)⁻¹ = signedGen (invLetter l) * u⁻¹ := by
    rw [mul_inv_rev, signedGen_invLetter]
  rw [hinv, toWord_signedGen_mul]
  cases hu : u⁻¹.toWord with
  | nil => rfl
  | cons hd tl =>
    have hiff : invLetter l = invLetter hd ↔ hd = l := by
      constructor
      · intro h
        have := congrArg invLetter h
        simpa using this.symm
      · rintro rfl; rfl
    by_cases h : hd = l
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]

/-- For `u ≠ 1`, the head of `u⁻¹.toWord`: multiplying `u` on the right by
`signedGen (parentStep u hu)` moves one step closer to `1`. -/
def parentStep (u : FreeGroup X) (hu : u ≠ 1) : X × Bool :=
  u⁻¹.toWord.head (by
    intro hnil
    exact hu (inv_eq_one.mp (FreeGroup.toWord_eq_nil_iff.mp hnil)))

/-- The parent of `u` toward the root `1` in `freeCayleyTree X` (with `parent 1 = 1`). -/
def parent (u : FreeGroup X) : FreeGroup X :=
  if hu : u = 1 then 1 else u * signedGen (parentStep u hu)

@[simp] lemma parent_one : parent (1 : FreeGroup X) = 1 := by
  rw [parent]; simp

lemma parent_of_ne_one {u : FreeGroup X} (hu : u ≠ 1) :
    parent u = u * signedGen (parentStep u hu) := by
  rw [parent]; simp [hu]

lemma parent_mul_inv_parentStep {u : FreeGroup X} (hu : u ≠ 1) :
    parent u * signedGen (invLetter (parentStep u hu)) = u := by
  rw [parent_of_ne_one hu, mul_assoc, signedGen_invLetter, mul_inv_cancel, mul_one]

lemma toWord_inv_parent_cons {u : FreeGroup X} (hu : u ≠ 1) :
    u⁻¹.toWord = parentStep u hu :: (parent u)⁻¹.toWord := by
  have hne : u⁻¹.toWord ≠ [] := by
    intro hnil
    exact hu (inv_eq_one.mp (FreeGroup.toWord_eq_nil_iff.mp hnil))
  rcases h : u⁻¹.toWord with _ | ⟨hd, tl⟩
  · exact absurd h hne
  · have hps : parentStep u hu = hd := by
      simp [parentStep, h]
    have hpar : (parent u)⁻¹.toWord = tl := by
      rw [parent_of_ne_one hu, toWord_inv_mul_signedGen, h, hps]
      simp
    rw [hps, hpar]

lemma norm_parent_add_one {u : FreeGroup X} (hu : u ≠ 1) :
    FreeGroup.norm (parent u) + 1 = FreeGroup.norm u := by
  rw [← FreeGroup.norm_inv_eq (x := u), ← FreeGroup.norm_inv_eq (x := parent u),
    FreeGroup.norm, FreeGroup.norm, toWord_inv_parent_cons hu, List.length_cons]

lemma adj_parent {u : FreeGroup X} (hu : u ≠ 1) : (freeCayleyTree X).Adj u (parent u) :=
  (freeCayleyTree_adj_iff u (parent u)).mpr ⟨parentStep u hu, parent_of_ne_one hu⟩

lemma norm_mul_signedGen_of_ne_parentStep {u : FreeGroup X} (hu : u ≠ 1) {l : X × Bool}
    (hl : l ≠ parentStep u hu) :
    FreeGroup.norm (u * signedGen l) = FreeGroup.norm u + 1 := by
  rw [← FreeGroup.norm_inv_eq (x := u * signedGen l), ← FreeGroup.norm_inv_eq (x := u),
    FreeGroup.norm, FreeGroup.norm, toWord_inv_mul_signedGen, toWord_inv_parent_cons hu]
  simp [hl.symm]

lemma parent_unique {u w : FreeGroup X} (hadj : (freeCayleyTree X).Adj u w)
    (hlt : FreeGroup.norm w < FreeGroup.norm u) : w = parent u := by
  have hu : u ≠ 1 := by
    rintro rfl
    rw [FreeGroup.norm_one] at hlt
    omega
  rcases (freeCayleyTree_adj_iff u w).mp hadj with ⟨l, rfl⟩
  by_cases hl : l = parentStep u hu
  · rw [hl, parent_of_ne_one hu]
  · have hgrow := norm_mul_signedGen_of_ne_parentStep hu hl
    omega

lemma exists_neighbor_dist_sub_one {a b : FreeGroup X} (hab : a ≠ b) :
    ∃ w : FreeGroup X, (freeCayleyTree X).Adj b w ∧ wordDist a w + 1 = wordDist a b := by
  have hne : a⁻¹ * b ≠ 1 := fun h ↦ hab (eq_of_inv_mul_eq_one h)
  let w : FreeGroup X := a * parent (a⁻¹ * b)
  refine ⟨w, ?_, ?_⟩
  · have hadj : (freeCayleyTree X).Adj (a⁻¹ * b) (parent (a⁻¹ * b)) := adj_parent hne
    simpa [w, SimpleGraph.mulCayleyLeftIso_apply] using
      (SimpleGraph.mulCayleyLeftIso _ a).map_rel_iff.mpr hadj
  · rw [wordDist, wordDist]
    simp only [w, inv_mul_cancel_left]
    exact norm_parent_add_one hne

/-- Color (in `X × Bool` under `freeCayleyColor X`) of the edge from `u ≠ 1` to `parent u`. -/
noncomputable def parentColor (u : FreeGroup X) (hu : u ≠ 1) : X × Bool :=
  freeCayleyColor X u ⟨parent u, adj_parent hu⟩

lemma parentColor_def {u : FreeGroup X} (hu : u ≠ 1) :
    parentColor u hu = freeCayleyColor X u ⟨parent u, adj_parent hu⟩ := rfl

lemma parentColor_eq_edgeColor_parent {u : FreeGroup X} (hu : u ≠ 1) :
    parentColor u hu = freeCayleyColor X (parent u) ⟨u, (adj_parent hu).symm⟩ :=
  freeCayleyColor_symm_edge (adj_parent hu)

/-- For `u ≠ 1`, the first letter of the reduced word `u.toWord`. -/
def firstLetter (u : FreeGroup X) (hu : u ≠ 1) : X × Bool :=
  u.toWord.head (mt FreeGroup.toWord_eq_nil_iff.mp hu)

/-- For `u ≠ 1`, the unique neighbor of `1` on the geodesic from `1` to `u`. -/
def firstStep (u : FreeGroup X) (hu : u ≠ 1) : FreeGroup X :=
  signedGen (firstLetter u hu)

lemma adj_one_firstStep {u : FreeGroup X} (hu : u ≠ 1) :
    (freeCayleyTree X).Adj 1 (firstStep u hu) :=
  (freeCayleyTree_adj_iff 1 _).mpr ⟨firstLetter u hu, by simp [firstStep]⟩

lemma toWord_firstStep_inv_mul {u : FreeGroup X} (hu : u ≠ 1) :
    u.toWord = firstLetter u hu :: ((firstStep u hu)⁻¹ * u).toWord := by
  have hne : u.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hu
  rcases h : u.toWord with _ | ⟨hd, tl⟩
  · exact absurd h hne
  · have hfl : firstLetter u hu = hd := by simp [firstLetter, h]
    have hmul : ((firstStep u hu)⁻¹ * u).toWord = tl := by
      rw [firstStep, ← signedGen_invLetter, toWord_signedGen_mul, h, hfl]
      simp
    rw [hfl, hmul]

lemma wordDist_firstStep_add_one {u : FreeGroup X} (hu : u ≠ 1) :
    wordDist (firstStep u hu) u + 1 = FreeGroup.norm u := by
  rw [wordDist, FreeGroup.norm, FreeGroup.norm, toWord_firstStep_inv_mul hu, List.length_cons]

lemma firstStep_unique {u w : FreeGroup X} (hu : u ≠ 1) (hw : (freeCayleyTree X).Adj 1 w)
    (hlt : wordDist w u < FreeGroup.norm u) : w = firstStep u hu := by
  rcases (freeCayleyTree_adj_iff 1 w).mp hw with ⟨l, rfl⟩
  rw [one_mul] at hlt ⊢
  have hinv : (signedGen l)⁻¹ * u = signedGen (invLetter l) * u := by
    rw [signedGen_invLetter]
  have hword := toWord_signedGen_mul (invLetter l) u
  rw [← hinv, toWord_firstStep_inv_mul hu] at hword
  by_cases hl : l = firstLetter u hu
  · rw [hl]; rfl
  · have hne : invLetter l ≠ invLetter (firstLetter u hu) := fun hc ↦
      hl (by simpa using congrArg invLetter hc)
    simp only [hne, ↓reduceIte] at hword
    have hlen : wordDist (signedGen l) u = FreeGroup.norm u + 1 := by
      rw [wordDist, FreeGroup.norm, hword, List.length_cons, List.length_cons]
      have := congrArg List.length (toWord_firstStep_inv_mul hu)
      rw [List.length_cons] at this
      rw [FreeGroup.norm, this]
    omega

lemma firstStep_parent {u : FreeGroup X} (hu : u ≠ 1) (hp : parent u ≠ 1) :
    firstStep (parent u) hp = firstStep u hu := by
  apply firstStep_unique hu (adj_one_firstStep hp)
  have htri := wordDist_triangle (firstStep (parent u) hp) (parent u) u
  have hpu : wordDist (parent u) u = 1 := wordDist_eq_one_iff_adj.mpr (adj_parent hu).symm
  have hfp := wordDist_firstStep_add_one hp
  have hnp := norm_parent_add_one hu
  omega

end TreeGeometry

/-- Finite `r`-ball `{u : FreeGroup X | FreeGroup.norm u ≤ r}` around `1`. -/
def ball (X : Type*) [Fintype X] [DecidableEq X] : ℕ → Finset (FreeGroup X)
  | 0 => {1}
  | r + 1 =>
    ball X r ∪
      (ball X r).biUnion fun u ↦ Finset.univ.image fun l : X × Bool ↦ u * signedGen l

@[simp] lemma ball_zero (X : Type*) [Fintype X] [DecidableEq X] : ball X 0 = {1} := rfl

/-- Finite `r`-sphere `{u : FreeGroup X | FreeGroup.norm u = r}` around `1`. -/
def sphere (X : Type*) [Fintype X] [DecidableEq X] (r : ℕ) : Finset (FreeGroup X) :=
  (ball X r).filter fun u ↦ FreeGroup.norm u = r

section TreeGeometryBalls

variable {X : Type*} [DecidableEq X]

lemma mem_ball_iff [Fintype X] {r : ℕ} {u : FreeGroup X} :
    u ∈ ball X r ↔ FreeGroup.norm u ≤ r := by
  induction r generalizing u with
  | zero =>
    simp [ball]
  | succ r ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, ih]
    constructor
    · rintro (hr | ⟨v, hv, l, rfl⟩)
      · omega
      · exact (FreeGroup.norm_mul_le v (signedGen l)).trans (by rw [norm_signedGen]; omega)
    · intro hle
      by_cases hr : FreeGroup.norm u ≤ r
      · exact Or.inl hr
      · right
        have hu : u ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at hr; omega
        have hnp := norm_parent_add_one hu
        exact ⟨parent u, by omega, invLetter (parentStep u hu), parent_mul_inv_parentStep hu⟩

lemma mem_sphere_iff [Fintype X] {r : ℕ} {u : FreeGroup X} :
    u ∈ sphere X r ↔ FreeGroup.norm u = r := by
  simp only [sphere, Finset.mem_filter, mem_ball_iff, and_iff_right_iff_imp]
  intro h; omega

/-- The half-tree branch `T(u, w)` rooted at the directed edge `u → w`: all vertices strictly
closer to `w` than to `u`. -/
def inBranch (u w x : FreeGroup X) : Prop :=
  wordDist w x < wordDist u x

lemma inBranch_iff {u w x : FreeGroup X} : inBranch u w x ↔ wordDist w x < wordDist u x := Iff.rfl

lemma inBranch_self {u w : FreeGroup X} (h : (freeCayleyTree X).Adj u w) : inBranch u w w := by
  rw [inBranch, wordDist_self, wordDist_eq_one_iff_adj.mpr h]
  omega

lemma not_inBranch_base {u w : FreeGroup X} : ¬ inBranch u w u := by
  rw [inBranch, wordDist_self]
  omega

lemma inBranch_or_symm {u w : FreeGroup X} (h : (freeCayleyTree X).Adj u w) (x : FreeGroup X) :
    inBranch u w x ∨ inBranch w u x := by
  rcases wordDist_adj_diff_one h x with h1 | h2
  · right; rw [inBranch]; omega
  · left; rw [inBranch]; omega

lemma not_inBranch_and_symm {u w x : FreeGroup X} : ¬ (inBranch u w x ∧ inBranch w u x) := by
  rintro ⟨h1, h2⟩
  rw [inBranch] at h1 h2
  omega

lemma inBranch_map (g : freeCayleyTree X ≃g freeCayleyTree X) (u w x : FreeGroup X) :
    inBranch (g u) (g w) (g x) ↔ inBranch u w x := by
  simp only [inBranch, wordDist_map]

lemma inBranch_mul_left (z u w x : FreeGroup X) :
    inBranch (z * u) (z * w) (z * x) ↔ inBranch u w x := by
  simp only [inBranch, wordDist_mul_left]

lemma inBranch_disjoint {u w₁ w₂ x : FreeGroup X}
    (h1 : (freeCayleyTree X).Adj u w₁) (h2 : (freeCayleyTree X).Adj u w₂)
    (hne : w₁ ≠ w₂) :
    ¬ (inBranch u w₁ x ∧ inBranch u w₂ x) := by
  rintro ⟨hb1, hb2⟩
  have h1' : (freeCayleyTree X).Adj 1 (u⁻¹ * w₁) := by
    simpa [SimpleGraph.mulCayleyLeftIso_apply] using
      (SimpleGraph.mulCayleyLeftIso _ u⁻¹).map_rel_iff.mpr h1
  have h2' : (freeCayleyTree X).Adj 1 (u⁻¹ * w₂) := by
    simpa [SimpleGraph.mulCayleyLeftIso_apply] using
      (SimpleGraph.mulCayleyLeftIso _ u⁻¹).map_rel_iff.mpr h2
  have hx : u⁻¹ * x ≠ 1 := by
    intro hc
    have hux : u = x := eq_of_inv_mul_eq_one hc
    subst hux
    exact not_inBranch_base hb1
  have hlt1 : wordDist (u⁻¹ * w₁) (u⁻¹ * x) < FreeGroup.norm (u⁻¹ * x) := by
    rw [wordDist_mul_left]
    exact inBranch_iff.mp hb1
  have hlt2 : wordDist (u⁻¹ * w₂) (u⁻¹ * x) < FreeGroup.norm (u⁻¹ * x) := by
    rw [wordDist_mul_left]
    exact inBranch_iff.mp hb2
  have heq1 := firstStep_unique hx h1' hlt1
  have heq2 := firstStep_unique hx h2' hlt2
  exact hne (mul_left_cancel (heq1.trans heq2.symm))

/-- An edge `{c, d}` crosses the cut `{a, b}` iff `(c, d) = (b, a)`. -/
lemma eq_of_inBranch_adj {a b c d : FreeGroup X}
    (hab : (freeCayleyTree X).Adj a b) (hcd : (freeCayleyTree X).Adj c d)
    (hc : inBranch a b c) (hd : inBranch b a d) : c = b ∧ d = a := by
  have hbc_ac : wordDist b c + 1 = wordDist a c := by
    rcases wordDist_adj_diff_one hab c with h | h <;> rw [inBranch] at hc <;> omega
  have had_bd : wordDist a d + 1 = wordDist b d := by
    rcases wordDist_adj_diff_one hab d with h | h <;> rw [inBranch] at hd <;> omega
  have hcd1 : wordDist c d = 1 := wordDist_eq_one_iff_adj.mpr hcd
  have h1 : wordDist a c ≤ wordDist a d + 1 := by
    have := wordDist_triangle a d c
    rw [wordDist_comm d c] at this; omega
  have h2 : wordDist b d ≤ wordDist b c + 1 := by
    have := wordDist_triangle b c d; omega
  have hbc_eq : wordDist b c = wordDist a d := by omega
  have hcb_eq : wordDist c b = 0 := by
    by_contra hne
    have hcb_ne : b ≠ c := fun h ↦ hne (by rw [h, wordDist_self])
    obtain ⟨w, hcw, hwb⟩ := exists_neighbor_dist_sub_one hcb_ne
    have hwd : w ≠ d := by
      rintro rfl
      rw [wordDist_comm b c] at h2
      omega
    have hab1 : wordDist a b = 1 := wordDist_eq_one_iff_adj.mpr hab
    have hwa : wordDist w a < wordDist c a := by
      have htri := wordDist_triangle w b a
      rw [wordDist_comm w b, wordDist_comm b a] at htri
      rw [wordDist_comm a c] at hbc_ac
      omega
    have hda : wordDist d a < wordDist c a := by
      rw [wordDist_comm d a, wordDist_comm c a]; omega
    exact inBranch_disjoint hcw hcd hwd ⟨hwa, hda⟩
  have hcb : c = b := wordDist_eq_zero.mp hcb_eq
  have had : a = d := wordDist_eq_zero.mp (by rw [← hbc_eq, hcb, wordDist_self])
  exact ⟨hcb, had.symm⟩

lemma inBranch_adj_iff {a b c d : FreeGroup X}
    (hab : (freeCayleyTree X).Adj a b) (hcd : (freeCayleyTree X).Adj c d)
    (hne1 : ¬ (c = b ∧ d = a)) (hne2 : ¬ (c = a ∧ d = b)) :
    inBranch a b c ↔ inBranch a b d := by
  constructor
  · intro hc
    rcases inBranch_or_symm hab d with hd | hd
    · exact hd
    · exact absurd (eq_of_inBranch_adj hab hcd hc hd) hne1
  · intro hd
    rcases inBranch_or_symm hab c with hc | hc
    · exact hc
    · exact absurd (eq_of_inBranch_adj hab hcd.symm hd hc) (fun ⟨h1, h2⟩ ↦ hne2 ⟨h2, h1⟩)

lemma inBranch_parent_step {u x : FreeGroup X} (hu : u ≠ 1) (hx : x ≠ 1) (hxu : x ≠ u) :
    inBranch (parent u) u x ↔ inBranch (parent u) u (parent x) := by
  apply inBranch_adj_iff (adj_parent hu).symm (adj_parent hx)
  · rintro ⟨rfl, _⟩; exact hxu rfl
  · rintro ⟨h1, h2⟩
    have hnu := norm_parent_add_one hu
    have hnx := norm_parent_add_one hx
    rw [h2, h1] at hnx
    omega

lemma inBranch_parent_imp_norm_ge {u x : FreeGroup X} (hu : u ≠ 1)
    (hb : inBranch (parent u) u x) :
    FreeGroup.norm u ≤ FreeGroup.norm x := by
  induction hn : FreeGroup.norm x generalizing x with
  | zero =>
    have hx1 : x = 1 := FreeGroup.norm_eq_zero.mp hn
    subst hx1
    have hnp := norm_parent_add_one hu
    rw [inBranch, wordDist_one_right, wordDist_one_right] at hb
    omega
  | succ k ih =>
    by_cases hxu : x = u
    · subst hxu; omega
    · have hxne : x ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at hn; omega
      have hnp := norm_parent_add_one hxne
      have hpx := (inBranch_parent_step hu hxne hxu).mp hb
      have := ih hpx (by omega)
      omega

lemma inBranch_parent_eq_iff {u x : FreeGroup X} (hu : u ≠ 1)
    (hnorm : FreeGroup.norm x = FreeGroup.norm u) :
    inBranch (parent u) u x ↔ x = u := by
  constructor
  · intro hb
    by_contra hne
    have hx : x ≠ 1 := by
      rintro rfl
      rw [FreeGroup.norm_one] at hnorm
      have := norm_parent_add_one hu
      omega
    have hpx := (inBranch_parent_step hu hx hne).mp hb
    have hge := inBranch_parent_imp_norm_ge hu hpx
    have hnp := norm_parent_add_one hx
    omega
  · rintro rfl
    exact inBranch_self (adj_parent hu).symm

end TreeGeometryBalls

section LeftTrans

variable {X : Type*}

/-- Left translation `u ↦ v * u` as an automorphism of `freeCayleyTree X`. -/
def leftTrans (v : FreeGroup X) : freeCayleyTree X ≃g freeCayleyTree X :=
  SimpleGraph.mulCayleyLeftIso (Set.range (FreeGroup.of : X → FreeGroup X)) v

@[simp] lemma leftTrans_apply (v u : FreeGroup X) : leftTrans v u = v * u := rfl

lemma leftTrans_one : leftTrans (1 : FreeGroup X) = 1 := by
  ext u; simp

lemma leftTrans_mul (v₁ v₂ : FreeGroup X) :
    leftTrans (v₁ * v₂) = leftTrans v₁ * leftTrans v₂ := by
  ext u; exact mul_assoc v₁ v₂ u

lemma leftTrans_inv (v : FreeGroup X) : leftTrans v⁻¹ = (leftTrans v)⁻¹ := by
  ext u; rfl

lemma localPerm_freeCayleyColor_leftTrans (v u : FreeGroup X) :
    localPerm (freeCayleyColor X) (leftTrans v) u =
      @ite _ (freeGroupParity X v = 1) (Classical.propDecidable _) 1 (invLetterPerm X) := by
  have hpar_eq : freeGroupParity X (v * u) = freeGroupParity X v * freeGroupParity X u :=
    map_mul _ v u
  have hcases : ∀ z : Multiplicative (ZMod 2),
      z = 1 ∨ z = Multiplicative.ofAdd (1 : ZMod 2) := by
    intro z
    have h : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
      generalize Multiplicative.toAdd z = t
      fin_cases t
      · left; rfl
      · right; rfl
    rcases h with h0 | h1
    · left
      change Multiplicative.ofAdd (Multiplicative.toAdd z) = Multiplicative.ofAdd 0
      rw [h0]
    · right
      change Multiplicative.ofAdd (Multiplicative.toAdd z) = Multiplicative.ofAdd 1
      rw [h1]
  have hne1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by decide
  have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
  apply Equiv.ext; intro l
  have hstep : ∀ (x : FreeGroup X) (m : X × Bool),
      freeCayleyNeighborEquiv X (v * x)
        ⟨v * (x * signedGen m), (leftTrans v).map_rel_iff.mpr
          ((freeCayleyTree_adj_iff x _).mpr ⟨m, rfl⟩)⟩ = m := fun x m ↦ by
    convert (freeCayleyNeighborEquiv X (v * x)).apply_symm_apply m using 2
    exact Subtype.ext (by rw [freeCayleyNeighborEquiv_symm_apply, mul_assoc])
  rcases hcases (freeGroupParity X v) with hv | hv <;>
    rcases hcases (freeGroupParity X u) with hu | hu
  · have hvu : freeGroupParity X (v * u) = 1 := by rw [hpar_eq, hv, hu, one_mul]
    rw [localPerm_apply]
    change freeCayleyColor X (v * u) ⟨v * ((freeCayleyColor X u).symm l).1, _⟩ = _
    rw [freeCayleyColor_eq_even hu, freeCayleyColor_eq_even hvu]
    simp only [hv, ↓reduceIte, Equiv.Perm.one_apply]
    exact hstep u l
  · have hvu : freeGroupParity X (v * u) ≠ 1 := by rw [hpar_eq, hv, hu, one_mul]; exact hne1
    have hu' : freeGroupParity X u ≠ 1 := by rw [hu]; exact hne1
    rw [localPerm_apply]
    change freeCayleyColor X (v * u) ⟨v * ((freeCayleyColor X u).symm l).1, _⟩ = _
    rw [freeCayleyColor_eq_odd hu', freeCayleyColor_eq_odd hvu]
    simp only [hv, ↓reduceIte, Equiv.Perm.one_apply, Equiv.symm_trans_apply, Equiv.trans_apply]
    change invLetter
      (freeCayleyNeighborEquiv X (v * u) ⟨v * (u * signedGen (invLetter l)), _⟩) = l
    rw [hstep u (invLetter l), invLetter_invLetter]
  · have hvu : freeGroupParity X (v * u) ≠ 1 := by rw [hpar_eq, hv, hu, mul_one]; exact hne1
    have hv' : freeGroupParity X v ≠ 1 := by rw [hv]; exact hne1
    rw [localPerm_apply]
    change freeCayleyColor X (v * u) ⟨v * ((freeCayleyColor X u).symm l).1, _⟩ = _
    rw [freeCayleyColor_eq_even hu, freeCayleyColor_eq_odd hvu]
    simp only [hv', ↓reduceIte, Equiv.trans_apply]
    change invLetter
      (freeCayleyNeighborEquiv X (v * u) ⟨v * (u * signedGen l), _⟩) = invLetter l
    rw [hstep u l]
  · have hvu : freeGroupParity X (v * u) = 1 := by rw [hpar_eq, hv, hu, hsq]
    have hv' : freeGroupParity X v ≠ 1 := by rw [hv]; exact hne1
    have hu' : freeGroupParity X u ≠ 1 := by rw [hu]; exact hne1
    rw [localPerm_apply]
    change freeCayleyColor X (v * u) ⟨v * ((freeCayleyColor X u).symm l).1, _⟩ = _
    rw [freeCayleyColor_eq_odd hu', freeCayleyColor_eq_even hvu]
    simp only [hv', ↓reduceIte, Equiv.symm_trans_apply]
    change freeCayleyNeighborEquiv X (v * u)
      ⟨v * (u * signedGen (invLetter l)), _⟩ = invLetter l
    rw [hstep u (invLetter l)]

end LeftTrans

end Group.BurgerMozes
