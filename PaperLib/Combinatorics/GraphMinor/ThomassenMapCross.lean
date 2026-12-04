module

public import PaperLib.Combinatorics.GraphMinor.ThomassenMapGlue
public import PaperLib.Combinatorics.GraphMinor.ThomassenPlanarMinor
public import PaperLib.Combinatorics.GraphMinor.ThomassenMenger

/-!
# Cycle Crosses, Non-Planarity of Crossed Faces, and Vertex-Star Monotonicity

This module develops the topological crossing machinery on `SimpleGraph.Q4CMap` used by the
flatness / 2-paths theorem in the Thomassen quasi-4-connected dichotomy proof:

* `SimpleGraph.q4cDist` and `SimpleGraph.CyclicOrder4`: cyclic distance and strict 4-point cyclic
  order on `Fin m`, with rotation, reversal, and sub-interval arithmetic.
* `SimpleGraph.HasCross` and `SimpleGraph.HasCross.toStrict`: a cross on a cycle `C` always
  refines to vertex-disjoint paths that are internally disjoint from `Set.range C`.
* `SimpleGraph.Q4CMap.not_hasCross_of_hasFaceCycle`: no `Q4CMap` with an injective face
  cycle `C` can contain a cross on `C` (adding a star apex in the outer face via
  `exists_addStarInFace` produces a $K_5$ minor, contradicting `Q4CMap.isWagnerPlanar`).
* `SimpleGraph.Q4CMap.monotone_endpoints_of_vertex_star`: two vertex-disjoint paths leaving a
  boundary vertex `C i₀` along darts `(M.ρ ^ r₁) (fc.dart i₀)` and `(M.ρ ^ r₂) (fc.dart i₀)`
  (`0 < r₁ < r₂ < deg`) and reaching boundary vertices `C j₁, C j₂` satisfy
  `q4cDist i₀ j₁ < q4cDist i₀ j₂` (proved via `exists_splitVertex` and
  `not_hasCross_of_hasFaceCycle`).
-/

@[expose] public section

open Equiv Equiv.Perm TauCeti

namespace SimpleGraph

variable {W : Type*}

/-! ### 1. Cyclic Distance and 4-Point Cyclic Order on `Fin m` -/

/-- Forward cyclic distance from `a` to `b` on `Fin m`: `0` when `a = b`, and `1..m-1` otherwise. -/
def q4cDist {m : ℕ} (a b : Fin m) : ℕ :=
  (b.1 + m - a.1) % m

lemma q4cDist_def {m : ℕ} (a b : Fin m) : q4cDist a b = (b.1 + m - a.1) % m := rfl

lemma q4cDist_lt {m : ℕ} (a b : Fin m) : q4cDist a b < m :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.2)

@[simp]
lemma q4cDist_self {m : ℕ} (a : Fin m) : q4cDist a a = 0 := by
  dsimp only [q4cDist]
  rw [show a.1 + m - a.1 = m by omega, Nat.mod_self]

lemma q4cDist_of_le {m : ℕ} {a b : Fin m} (h : a.1 ≤ b.1) : q4cDist a b = b.1 - a.1 := by
  dsimp only [q4cDist]
  rw [show b.1 + m - a.1 = (b.1 - a.1) + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

lemma q4cDist_of_lt {m : ℕ} {a b : Fin m} (h : b.1 < a.1) : q4cDist a b = b.1 + m - a.1 := by
  dsimp only [q4cDist]
  exact Nat.mod_eq_of_lt (by omega)

lemma q4cDist_eq_zero_iff {m : ℕ} {a b : Fin m} : q4cDist a b = 0 ↔ a = b := by
  constructor
  · intro h
    by_cases hle : a.1 ≤ b.1
    · rw [q4cDist_of_le hle] at h; exact Fin.ext (by omega)
    · rw [q4cDist_of_lt (by omega)] at h; omega
  · rintro rfl; exact q4cDist_self a

lemma q4cDist_pos_iff {m : ℕ} {a b : Fin m} : 0 < q4cDist a b ↔ a ≠ b := by
  rw [Nat.pos_iff_ne_zero, ne_eq, q4cDist_eq_zero_iff]

lemma q4cDist_add_symm {m : ℕ} {a b : Fin m} (h : a ≠ b) : q4cDist a b + q4cDist b a = m := by
  have hne : a.1 ≠ b.1 := fun heq ↦ h (Fin.ext heq)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [q4cDist_of_le (le_of_lt hlt), q4cDist_of_lt hlt]; omega
  · rw [q4cDist_of_lt hgt, q4cDist_of_le (le_of_lt hgt)]; omega

lemma finRotate_pow_val {m : ℕ} (t : ℕ) (a : Fin m) :
    ((finRotate m ^ t) a).1 = (a.1 + t) % m := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt a.2]
  | succ t ih =>
    rw [pow_succ', Perm.mul_apply, Q4CMap.finRotate_val_eq, ih, Nat.mod_add_mod, add_assoc]

lemma q4cDist_pow_finRotate {m : ℕ} (a : Fin m) (t : ℕ) (ht : t < m) :
    q4cDist a ((finRotate m ^ t) a) = t := by
  have hv := finRotate_pow_val t a
  by_cases hsum : a.1 + t < m
  · have hv' : ((finRotate m ^ t) a).1 = a.1 + t := by rw [hv, Nat.mod_eq_of_lt hsum]
    rw [q4cDist_of_le (by omega), hv']; omega
  · have hv' : ((finRotate m ^ t) a).1 = a.1 + t - m := by
      calc ((finRotate m ^ t) a).1 = (a.1 + t) % m := hv
        _ = (a.1 + t - m + m) % m := by congr 1; omega
        _ = (a.1 + t - m) % m := Nat.add_mod_right _ _
        _ = a.1 + t - m := Nat.mod_eq_of_lt (by omega)
    rw [q4cDist_of_lt (by omega), hv']; omega

lemma pow_finRotate_q4cDist {m : ℕ} (a b : Fin m) :
    (finRotate m ^ q4cDist a b) a = b := by
  apply Fin.ext
  rw [finRotate_pow_val]
  by_cases hle : a.1 ≤ b.1
  · rw [q4cDist_of_le hle, show a.1 + (b.1 - a.1) = b.1 by omega, Nat.mod_eq_of_lt b.2]
  · rw [q4cDist_of_lt (by omega), show a.1 + (b.1 + m - a.1) = b.1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt b.2]

lemma q4cDist_finRotate {m : ℕ} (a b : Fin m) :
    q4cDist (finRotate m a) (finRotate m b) = q4cDist a b := by
  have h1 := pow_finRotate_q4cDist a b
  have h2 : (finRotate m ^ q4cDist a b) (finRotate m a) = finRotate m b := by
    rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, h1]
  conv_lhs => rw [← h2]
  exact q4cDist_pow_finRotate _ _ (q4cDist_lt a b)

lemma q4cDist_sub_of_le {m : ℕ} {x y z : Fin m} (h : q4cDist x y ≤ q4cDist x z) :
    q4cDist y z = q4cDist x z - q4cDist x y := by
  have hy := pow_finRotate_q4cDist x y
  have hz := pow_finRotate_q4cDist x z
  have hstep : (finRotate m ^ (q4cDist x z - q4cDist x y)) y = z := by
    calc (finRotate m ^ (q4cDist x z - q4cDist x y)) y
        = (finRotate m ^ (q4cDist x z - q4cDist x y)) ((finRotate m ^ q4cDist x y) x) := by
            rw [hy]
      _ = (finRotate m ^ (q4cDist x z - q4cDist x y + q4cDist x y)) x := by
            rw [← Perm.mul_apply, ← pow_add]
      _ = (finRotate m ^ q4cDist x z) x := by congr 2; omega
      _ = z := hz
  conv_lhs => rw [← hstep]
  exact q4cDist_pow_finRotate y (q4cDist x z - q4cDist x y) (by have := q4cDist_lt x z; omega)

lemma q4cDist_rev {m : ℕ} (a b : Fin m) : q4cDist a.rev b.rev = q4cDist b a := by
  dsimp only [q4cDist]
  rw [Fin.val_rev, Fin.val_rev]
  congr 1; omega

/-- Four indices `a, b, c, d : Fin m` appear in strict forward cyclic order around `Fin m`. -/
def CyclicOrder4 {m : ℕ} (a b c d : Fin m) : Prop :=
  0 < q4cDist a b ∧ q4cDist a b < q4cDist a c ∧ q4cDist a c < q4cDist a d

lemma cyclicOrder4_iff {m : ℕ} (a b c d : Fin m) :
    CyclicOrder4 a b c d ↔
      0 < q4cDist a b ∧ q4cDist a b < q4cDist a c ∧ q4cDist a c < q4cDist a d := Iff.rfl

lemma CyclicOrder4.four_le {m : ℕ} {a b c d : Fin m} (h : CyclicOrder4 a b c d) : 4 ≤ m := by
  rcases h with ⟨h1, h2, h3⟩; have := q4cDist_lt a d; omega

lemma CyclicOrder4.ne_ab {m : ℕ} {a b c d : Fin m} (h : CyclicOrder4 a b c d) : a ≠ b :=
  q4cDist_pos_iff.mp h.1

lemma CyclicOrder4.ne_ac {m : ℕ} {a b c d : Fin m} (h : CyclicOrder4 a b c d) : a ≠ c :=
  q4cDist_pos_iff.mp (lt_trans h.1 h.2.1)

lemma CyclicOrder4.ne_ad {m : ℕ} {a b c d : Fin m} (h : CyclicOrder4 a b c d) : a ≠ d :=
  q4cDist_pos_iff.mp (lt_trans h.1 (lt_trans h.2.1 h.2.2))

lemma CyclicOrder4.ne_bc {m : ℕ} {a b c d : Fin m} (h : CyclicOrder4 a b c d) : b ≠ c := by
  rcases h with ⟨_, h2, _⟩; intro heq; subst heq; omega

lemma CyclicOrder4.ne_bd {m : ℕ} {a b c d : Fin m} (h : CyclicOrder4 a b c d) : b ≠ d := by
  rcases h with ⟨_, h2, h3⟩; intro heq; subst heq; omega

lemma CyclicOrder4.ne_cd {m : ℕ} {a b c d : Fin m} (h : CyclicOrder4 a b c d) : c ≠ d := by
  rcases h with ⟨_, _, h3⟩; intro heq; subst heq; omega

lemma CyclicOrder4.rotate {m : ℕ} {a b c d : Fin m} (h : CyclicOrder4 a b c d) :
    CyclicOrder4 b c d a := by
  have hne := h.ne_ab
  rcases h with ⟨h1, h2, h3⟩
  have hbc : q4cDist b c = q4cDist a c - q4cDist a b := q4cDist_sub_of_le (le_of_lt h2)
  have hbd : q4cDist b d = q4cDist a d - q4cDist a b :=
    q4cDist_sub_of_le (le_of_lt (lt_trans h2 h3))
  have hba : q4cDist b a = m - q4cDist a b := by
    have := q4cDist_add_symm hne; omega
  have hlt := q4cDist_lt a d
  exact ⟨by omega, by omega, by omega⟩

lemma CyclicOrder4.finRotate {m : ℕ} {a b c d : Fin m} (h : CyclicOrder4 a b c d) :
    CyclicOrder4 (finRotate m a) (finRotate m b) (finRotate m c) (finRotate m d) := by
  dsimp only [CyclicOrder4] at h ⊢
  rw [q4cDist_finRotate, q4cDist_finRotate, q4cDist_finRotate]
  exact h

lemma CyclicOrder4.rev {m : ℕ} {a b c d : Fin m} (h : CyclicOrder4 a b c d) :
    CyclicOrder4 a.rev d.rev c.rev b.rev := by
  have h1 : q4cDist a.rev d.rev = m - q4cDist a d := by
    rw [q4cDist_rev]; have := q4cDist_add_symm h.ne_ad; omega
  have h2 : q4cDist a.rev c.rev = m - q4cDist a c := by
    rw [q4cDist_rev]; have := q4cDist_add_symm h.ne_ac; omega
  have h3 : q4cDist a.rev b.rev = m - q4cDist a b := by
    rw [q4cDist_rev]; have := q4cDist_add_symm h.ne_ab; omega
  rcases h with ⟨hab, hbc, hcd⟩
  have hlt := q4cDist_lt a d
  exact ⟨by omega, by omega, by omega⟩

/-! ### 2. Crosses on a Cycle and Strict Refinement -/

/-- A graph `F` has a **cross** on `C : Fin m → W` if there exist four indices `a, b, c, d` in
strict cyclic order and two vertex-disjoint walks in `F`, from `C a` to `C c` and from `C b` to
`C d`. -/
def HasCross (F : SimpleGraph W) {m : ℕ} (C : Fin m → W) : Prop :=
  ∃ (a b c d : Fin m), CyclicOrder4 a b c d ∧
    ∃ (p₁ : F.Walk (C a) (C c)) (p₂ : F.Walk (C b) (C d)),
      List.Disjoint p₁.support p₂.support

lemma HasCross.of_le {F₁ F₂ : SimpleGraph W} (hle : F₁ ≤ F₂) {m : ℕ} {C : Fin m → W}
    (h : HasCross F₁ C) : HasCross F₂ C := by
  obtain ⟨a, b, c, d, hord, p₁, p₂, hdisj⟩ := h
  refine ⟨a, b, c, d, hord, p₁.mapLe hle, p₂.mapLe hle, ?_⟩
  rw [Walk.support_mapLe_eq_support, Walk.support_mapLe_eq_support]
  exact hdisj

lemma HasCross.rev {F : SimpleGraph W} {m : ℕ} {C : Fin m → W}
    (h : HasCross F C) : HasCross F (fun i ↦ C i.rev) := by
  obtain ⟨a, b, c, d, hord, p₁, p₂, hdisj⟩ := h
  refine ⟨a.rev, d.rev, c.rev, b.rev, hord.rev,
    p₁.copy (by simp) (by simp), p₂.reverse.copy (by simp) (by simp), ?_⟩
  intro w hw1 hw2
  rw [Walk.support_copy] at hw1 hw2
  rw [Walk.support_reverse, List.mem_reverse] at hw2
  exact hdisj hw1 hw2

/-- Given sets `S₁, S₂` and a walk `p` from `u ∈ S₁` to `v ∈ S₂`, extract a subpath `q`
from some `u' ∈ S₁` to some `v' ∈ S₂` with `q.support ⊆ p.support` and internally disjoint from
`S₁ ∪ S₂`. -/
private lemma exists_subpath_internally_disjoint {F : SimpleGraph W} {S₁ S₂ : Set W}
    (_hS : Disjoint S₁ S₂) {u v : W} (hu : u ∈ S₁) (hv : v ∈ S₂) (p : F.Walk u v) :
    ∃ (u' v' : W) (_ : u' ∈ S₁) (_ : v' ∈ S₂) (q : F.Walk u' v'),
      q.IsPath ∧ (∀ w ∈ q.support, w ∈ p.support) ∧
      (∀ w ∈ q.support, w ∈ S₁ → w = u') ∧
      (∀ w ∈ q.support, w ∈ S₂ → w = v') := by
  classical
  have hstepA : ∀ (n : ℕ) {u : W} (hu : u ∈ S₁) (p : F.Walk u v), p.length ≤ n →
      ∃ (u' : W), u' ∈ S₁ ∧ ∃ (p₁ : F.Walk u' v),
        (∀ w ∈ p₁.support, w ∈ p.support) ∧
        (∀ w ∈ p₁.support, w ∈ S₁ → w = u') := by
    intro n
    induction n with
    | zero =>
      intro u hu p hlen
      cases p with
      | nil =>
        refine ⟨v, hu, .nil, fun _ hw ↦ hw, fun w hw _ ↦ ?_⟩
        simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro u hu p hlen
      cases p with
      | nil =>
        refine ⟨v, hu, .nil, fun _ hw ↦ hw, fun w hw _ ↦ ?_⟩
        simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw
      | cons hadj p' =>
        by_cases hex : ∃ w ∈ p'.support, w ∈ S₁
        · obtain ⟨w, hwp', hwS₁⟩ := hex
          let p'' := p'.dropUntil w hwp'
          have hlen'' : p''.length ≤ n := by
            have h1 := Walk.length_dropUntil_le_length p' hwp'
            simp only [Walk.length_cons] at hlen
            change (p'.dropUntil w hwp').length ≤ n; omega
          obtain ⟨u', hu', p₁, hsub, hav⟩ := ih hwS₁ p'' hlen''
          refine ⟨u', hu', p₁, fun z hz ↦ ?_, hav⟩
          have hz1 := Walk.support_dropUntil_subset_support p' hwp' (hsub z hz)
          exact List.mem_cons_of_mem u hz1
        · push Not at hex
          refine ⟨u, hu, .cons hadj p', fun _ hw ↦ hw, fun w hw hwS₁ ↦ ?_⟩
          rw [Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hwp'
          · rfl
          · exact (hex w hwp' hwS₁).elim
  have hstepB : ∀ {u' v' : W} (p₁ : F.Walk u' v'), v' ∈ S₂ →
      ∃ (v'' : W), v'' ∈ S₂ ∧ ∃ (p₂ : F.Walk u' v''),
        (∀ w ∈ p₂.support, w ∈ p₁.support) ∧
        (∀ w ∈ p₂.support, w ∈ S₂ → w = v'') := by
    intro u' v' p₁
    induction p₁ with
    | nil =>
      intro hv'
      refine ⟨_, hv', .nil, fun _ hw ↦ hw, fun w hw _ ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw
    | cons hadj p' ih =>
      rename_i a b _
      intro hv'
      by_cases ha : a ∈ S₂
      · refine ⟨a, ha, .nil, fun w hw ↦ ?_, fun w hw _ ↦ ?_⟩
        · simp only [Walk.support_nil, List.mem_singleton] at hw
          rw [hw]; exact Walk.start_mem_support _
        · simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw
      · obtain ⟨v'', hv'', p₂, hsub, hav⟩ := ih hv'
        refine ⟨v'', hv'', .cons hadj p₂, fun w hw ↦ ?_, fun w hw hwS₂ ↦ ?_⟩
        · rw [Walk.support_cons, List.mem_cons] at hw ⊢
          rcases hw with rfl | hw'
          · exact Or.inl rfl
          · exact Or.inr (hsub w hw')
        · rw [Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact (ha hwS₂).elim
          · exact hav w hw' hwS₂
  obtain ⟨u', hu', p₁, hsub1, hav1⟩ := hstepA p.length hu p le_rfl
  obtain ⟨v', hv', p₂, hsub2, hav2⟩ := hstepB p₁ hv
  refine ⟨u', v', hu', hv', p₂.toPath, p₂.toPath.2,
    fun w hw ↦ hsub1 w (hsub2 w (Walk.support_toPath_subset_support p₂ hw)),
    fun w hw hwS₁ ↦ hav1 w (hsub2 w (Walk.support_toPath_subset_support p₂ hw)) hwS₁,
    fun w hw hwS₂ ↦ hav2 w (Walk.support_toPath_subset_support p₂ hw) hwS₂⟩

/-- Any cross on an injective cycle `C` refines to two vertex-disjoint paths whose internal
vertices are completely disjoint from `Set.range C`. -/
theorem HasCross.toStrict {F : SimpleGraph W} {m : ℕ} {C : Fin m → W}
    (hC : Function.Injective C) (hcross : HasCross F C) :
    ∃ (a b c d : Fin m), CyclicOrder4 a b c d ∧
      ∃ (p₁ : F.Walk (C a) (C c)) (p₂ : F.Walk (C b) (C d)),
        p₁.IsPath ∧ p₂.IsPath ∧
        List.Disjoint p₁.support p₂.support ∧
        (∀ w ∈ p₁.support, w ∈ Set.range C → w = C a ∨ w = C c) ∧
        (∀ w ∈ p₂.support, w ∈ Set.range C → w = C b ∨ w = C d) := by
  obtain ⟨a₀, b₀, c₀, d₀, hord₀, p₁₀, p₂₀, hdisj₀⟩ := hcross
  have hcut : ∀ (a b c d : Fin m) (_hord : CyclicOrder4 a b c d)
      (p₁ : F.Walk (C a) (C c)) (p₂ : F.Walk (C b) (C d))
      (_hdisj : List.Disjoint p₁.support p₂.support),
      ∃ (a' c' : Fin m), CyclicOrder4 a' b c' d ∧
        ∃ (q₁ : F.Walk (C a') (C c')),
          q₁.IsPath ∧ (∀ w ∈ q₁.support, w ∈ p₁.support) ∧
          (∀ w ∈ q₁.support, w ∈ Set.range C → w = C a' ∨ w = C c') := by
    intro a b c d hord p₁ p₂ hdisj
    let S₁ : Set W := {w | ∃ i : Fin m, w = C i ∧ 0 < q4cDist d i ∧ q4cDist d i < q4cDist d b}
    let S₂ : Set W := {w | ∃ i : Fin m, w = C i ∧ 0 < q4cDist b i ∧ q4cDist b i < q4cDist b d}
    have hdisjS : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      rintro w ⟨i, rfl, h1, h2⟩ ⟨j, hij, h3, h4⟩
      have hji : i = j := hC hij
      subst hji
      have hdb : q4cDist d b + q4cDist b d = m := q4cDist_add_symm hord.ne_bd.symm
      have hdi : q4cDist d i + q4cDist i d = m := q4cDist_add_symm (q4cDist_pos_iff.mp h1)
      have hbi : q4cDist b i + q4cDist i b = m := q4cDist_add_symm (q4cDist_pos_iff.mp h3)
      by_cases hle : q4cDist b d ≤ q4cDist b i
      · omega
      · have hsub2 := q4cDist_sub_of_le (x := d) (y := i) (z := b) (le_of_lt h2)
        omega
    have haS₁ : C a ∈ S₁ := by
      have hr := hord.rotate.rotate.rotate
      exact ⟨a, rfl, hr.1, hr.2.1⟩
    have hcS₂ : C c ∈ S₂ := by
      have hr := hord.rotate
      exact ⟨c, rfl, hr.1, hr.2.1⟩
    obtain ⟨u', v', ⟨a', rfl, ha'1, ha'2⟩, ⟨c', rfl, hc'1, hc'2⟩, q₁, hq₁p, hsub, hav1, hav2⟩ :=
      exists_subpath_internally_disjoint hdisjS haS₁ hcS₂ p₁
    have hord' : CyclicOrder4 a' b c' d := by
      have hbd_ne : b ≠ d := hord.ne_bd
      have hdb : q4cDist d b + q4cDist b d = m := q4cDist_add_symm hbd_ne.symm
      have hdc' : q4cDist d c' = q4cDist d b + q4cDist b c' := by
        have hbc' : q4cDist b c' < q4cDist b d := hc'2
        have hd_b := pow_finRotate_q4cDist d b
        have hb_c' := pow_finRotate_q4cDist b c'
        have htot : (finRotate m ^ (q4cDist d b + q4cDist b c')) d = c' := by
          rw [add_comm, pow_add, Perm.mul_apply, hd_b, hb_c']
        conv_lhs => rw [← htot]
        exact q4cDist_pow_finRotate d (q4cDist d b + q4cDist b c') (by omega)
      have hord_d : CyclicOrder4 d a' b c' := ⟨ha'1, ha'2, by omega⟩
      exact hord_d.rotate
    refine ⟨a', c', hord', q₁, hq₁p, hsub, ?_⟩
    rintro w hw ⟨i, rfl⟩
    have hne_b : i ≠ b := fun h ↦ hdisj (hsub _ hw) (h ▸ Walk.start_mem_support p₂)
    have hne_d : i ≠ d := fun h ↦ hdisj (hsub _ hw) (h ▸ Walk.end_mem_support p₂)
    have hdi_pos : 0 < q4cDist d i := q4cDist_pos_iff.mpr hne_d.symm
    have hdb_ne : q4cDist d i ≠ q4cDist d b := fun heq ↦ by
      have h1 := pow_finRotate_q4cDist d i
      have h2 := pow_finRotate_q4cDist d b
      rw [heq, h2] at h1; exact hne_b h1.symm
    rcases lt_or_gt_of_ne hdb_ne with hlt | hgt
    · left; exact hav1 (C i) hw ⟨i, rfl, hdi_pos, hlt⟩
    · right
      have hbi : q4cDist b i = q4cDist d i - q4cDist d b := q4cDist_sub_of_le (le_of_lt hgt)
      have hbd : q4cDist b d = m - q4cDist d b := by
        have := q4cDist_add_symm hord.ne_bd.symm; omega
      have hlt_m := q4cDist_lt d i
      exact hav2 (C i) hw ⟨i, rfl, by omega, by omega⟩
  obtain ⟨a₁, c₁, hord₁, q₁, hq₁p, hsub₁, hav₁⟩ := hcut a₀ b₀ c₀ d₀ hord₀ p₁₀ p₂₀ hdisj₀
  have hdisj₁ : List.Disjoint p₂₀.support q₁.reverse.support := by
    intro w hw2 hw1
    rw [Walk.support_reverse, List.mem_reverse] at hw1
    exact hdisj₀ (hsub₁ w hw1) hw2
  obtain ⟨b₂, d₂, hord₂, q₂, hq₂p, hsub₂, hav₂⟩ :=
    hcut b₀ c₁ d₀ a₁ hord₁.rotate p₂₀ q₁.reverse hdisj₁
  refine ⟨a₁, b₂, c₁, d₂, hord₂.rotate.rotate.rotate, q₁, q₂, hq₁p, hq₂p, ?_, hav₁, hav₂⟩
  intro w hw1 hw2
  have hw1' : w ∈ q₁.reverse.support := by rw [Walk.support_reverse, List.mem_reverse]; exact hw1
  exact hdisj₁ (hsub₂ w hw2) hw1'

/-! ### 3. Impossibility of a Cross on a Face Cycle of a Planar Map -/

namespace Q4CMap

/-- Consecutive vertices along an injective face cycle of length `≥ 2` are adjacent in
`M.toSimpleGraph`. -/
lemma FaceCycle.adj_finRotate {M : Q4CMap W} {m : ℕ} (hm : 2 ≤ m) {C : Fin m → W}
    (hC : Function.Injective C) (fc : M.FaceCycle C) (i : Fin m) :
    M.toSimpleGraph.Adj (C i) (C (finRotate m i)) := by
  have hne : C i ≠ C (finRotate m i) := fun h ↦ by
    have hrot := finRotate_ne_self hm i
    exact hrot (hC h).symm
  refine ⟨hne, M.α (fc.dart (finRotate m i)), ?_, ?_⟩
  · rw [fc.vtx_alpha_dart, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  · rw [M.hα, fc.hvtx]

/-- No `Q4CMap` with an injective face cycle `C` can have a cross on `C`. -/
theorem not_hasCross_of_hasFaceCycle (M : Q4CMap W) {m : ℕ} {C : Fin m → W}
    (hC : Function.Injective C) (fc : M.FaceCycle C) :
    ¬ HasCross M.toSimpleGraph C := by
  classical
  intro hcross
  obtain ⟨a, b, c, d, hord, p₁, p₂, hp₁, hp₂, hdisj, hav₁, hav₂⟩ := hcross.toStrict hC
  have hm4 : 4 ≤ m := hord.four_le
  have hbm : 2 ≤ m := by omega
  obtain ⟨M', _, _, hadj', hstar, _, _⟩ := M.exists_addStarInFace (fc.dart a)
  have hstarC : ∀ i : Fin m, M'.toSimpleGraph.Adj none (some (C i)) := fun i ↦
    hstar (C i) ⟨fc.dart i, fc.sameCycle_dart a i, fc.hvtx i⟩
  let db := q4cDist a b
  let dc := q4cDist a c
  let dd := q4cDist a d
  have h0b : 0 < db := hord.1
  have hbc : db < dc := hord.2.1
  have hcd : dc < dd := hord.2.2
  have hdm : dd < m := q4cDist_lt a d
  let B : Fin 5 → Set (Option W) := fun k ↦
    match k.1 with
    | 0 => {none}
    | 1 => {w | ∃ i : Fin m, w = some (C i) ∧ q4cDist a i < db}
    | 2 => {w | ∃ i : Fin m, w = some (C i) ∧ db ≤ q4cDist a i ∧ q4cDist a i < dc}
    | 3 => {w | ∃ i : Fin m, w = some (C i) ∧ dc ≤ q4cDist a i ∧ q4cDist a i < dd} ∪
           {w | ∃ u ∈ p₁.support, u ≠ C a ∧ w = some u}
    | _ => {w | ∃ i : Fin m, w = some (C i) ∧ dd ≤ q4cDist a i} ∪
           {w | ∃ u ∈ p₂.support, u ≠ C b ∧ w = some u}
  have harc_conn : ∀ (l r : ℕ) (_hlr : l < r) (_hrm : r ≤ m) (S : Set (Option W))
      (hsub : ∀ i : Fin m, l ≤ q4cDist a i → q4cDist a i < r → some (C i) ∈ S),
      ∀ (i : Fin m) (hli : l ≤ q4cDist a i) (hir : q4cDist a i < r),
        (M'.toSimpleGraph.induce S).Reachable
          ⟨some (C ((finRotate m ^ l) a)),
            hsub _ (by rw [q4cDist_pow_finRotate a l (by omega)])
                   (by rw [q4cDist_pow_finRotate a l (by omega)]; omega)⟩
          ⟨some (C i), hsub i hli hir⟩ := by
    intro l r hlr hrm S hsub i hli hir
    have hstep : ∀ (t : ℕ) (htl : l ≤ t) (htr : t < r),
        (M'.toSimpleGraph.induce S).Reachable
          ⟨some (C ((finRotate m ^ l) a)),
            hsub _ (by rw [q4cDist_pow_finRotate a l (by omega)])
                   (by rw [q4cDist_pow_finRotate a l (by omega)]; omega)⟩
          ⟨some (C ((finRotate m ^ t) a)),
            hsub _ (by rw [q4cDist_pow_finRotate a t (by omega)]; exact htl)
                   (by rw [q4cDist_pow_finRotate a t (by omega)]; exact htr)⟩ := by
      intro t
      induction t with
      | zero =>
        intro htl _
        have hl0 : l = 0 := by omega
        subst hl0; exact Reachable.refl _
      | succ t ih =>
        intro htl htr
        by_cases hlt : l ≤ t
        · have hprev := ih hlt (by omega)
          refine hprev.trans (SimpleGraph.Adj.reachable ?_)
          change M'.toSimpleGraph.Adj (some (C ((finRotate m ^ t) a)))
            (some (C ((finRotate m ^ (t + 1)) a)))
          rw [pow_succ', Perm.mul_apply]
          exact hadj' _ _ (fc.adj_finRotate hbm hC _)
        · have hlt_eq : l = t + 1 := by omega
          subst hlt_eq; exact Reachable.refl _
    have h1 := hstep (q4cDist a i) hli hir
    have h2 : (finRotate m ^ q4cDist a i) a = i := pow_finRotate_q4cDist a i
    have heq : (⟨some (C ((finRotate m ^ q4cDist a i) a)),
        hsub _ (by rw [q4cDist_pow_finRotate a _ (by omega)]; exact hli)
               (by rw [q4cDist_pow_finRotate a _ (by omega)]; exact hir)⟩ : S) =
        ⟨some (C i), hsub i hli hir⟩ := Subtype.ext (congrArg (some ∘ C) h2)
    exact heq ▸ h1
  have hpath_conn : ∀ {x y : W} (p : M.toSimpleGraph.Walk x y) (_hp : p.IsPath)
      (S : Set (Option W)) (hsub : ∀ u ∈ p.support, u ≠ x → some u ∈ S) (hxy : y ≠ x),
      ∀ u (hu : u ∈ p.support) (hux : u ≠ x),
        (M'.toSimpleGraph.induce S).Reachable ⟨some u, hsub u hu hux⟩
          ⟨some y, hsub y p.end_mem_support hxy⟩ := by
    intro x y p hp S hsub hxy u hu hux
    let q := p.dropUntil u hu
    have hq_av : ∀ z ∈ q.support, z ≠ x := fun z hz hzx ↦ by
      subst hzx
      have hnodup : p.support.Nodup := hp.support_nodup
      have htake_drop := Walk.take_spec p hu
      have hsupp : p.support = (p.takeUntil u hu).support ++ q.support.tail := by
        conv_lhs => rw [← htake_drop]
        exact Walk.support_append _ _
      rw [hsupp] at hnodup
      have hz_tail : z ∈ q.support.tail := by
        cases hq : q with
        | nil =>
          rw [hq, Walk.support_nil, List.mem_singleton] at hz
          exact (hux hz.symm).elim
        | cons _ q' =>
          rw [hq, Walk.support_cons, List.mem_cons] at hz
          rw [Walk.support_cons, List.tail_cons]
          exact hz.resolve_left hux.symm
      exact (List.disjoint_of_nodup_append hnodup) (Walk.start_mem_support _) hz_tail
    have hq_mem : ∀ z ∈ q.support, some z ∈ S := fun z hz ↦
      hsub z (Walk.support_dropUntil_subset_support p hu hz) (hq_av z hz)
    let q' : M'.toSimpleGraph.Walk (some u) (some y) :=
      q.map (⟨some, fun {u₁ u₂} h ↦ hadj' u₁ u₂ h⟩ : M.toSimpleGraph →g M'.toSimpleGraph)
    refine ⟨liftWalkInduce q' (fun w hw ↦ ?_)⟩
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact hq_mem z hz
  have hmod : IsMinorModel (completeGraph (Fin 5)) M'.toSimpleGraph B := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · exact ⟨none, rfl⟩
      · exact ⟨some (C a), ⟨a, rfl, by rw [q4cDist_self]; exact h0b⟩⟩
      · exact ⟨some (C b), ⟨b, rfl, le_rfl, hbc⟩⟩
      · exact ⟨some (C c), Or.inl ⟨c, rfl, le_rfl, hcd⟩⟩
      · exact ⟨some (C d), Or.inl ⟨d, rfl, le_rfl⟩⟩
    · intro k
      fin_cases k
      · refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨none, rfl⟩⟩⟩
        have hx : x.1 = none := x.2
        have hy : y.1 = none := y.2
        rw [show x = y from Subtype.ext (hx.trans hy.symm)]
      · refine (connected_iff _).mpr ⟨fun x y ↦ ?_,
          ⟨⟨some (C a), ⟨a, rfl, by rw [q4cDist_self]; exact h0b⟩⟩⟩⟩
        have hto : ∀ z : {w // w ∈ B 1},
            (M'.toSimpleGraph.induce (B 1)).Reachable
              ⟨some (C ((finRotate m ^ 0) a)), ⟨a, rfl, by rw [q4cDist_self]; exact h0b⟩⟩ z := by
          rintro ⟨_, ⟨i, rfl, hi⟩⟩
          exact harc_conn 0 db h0b (by omega) (B 1) (fun j _ hj ↦ ⟨j, rfl, hj⟩) i (Nat.zero_le _) hi
        exact (hto x).symm.trans (hto y)
      · refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨some (C b), ⟨b, rfl, le_rfl, hbc⟩⟩⟩⟩
        have hto : ∀ z : {w // w ∈ B 2},
            (M'.toSimpleGraph.induce (B 2)).Reachable
              ⟨some (C ((finRotate m ^ db) a)),
                ⟨(finRotate m ^ db) a, rfl,
                  by rw [q4cDist_pow_finRotate a db (by omega)],
                  by rw [q4cDist_pow_finRotate a db (by omega)]; exact hbc⟩⟩ z := by
          rintro ⟨_, ⟨i, rfl, h1, h2⟩⟩
          exact harc_conn db dc hbc (by omega) (B 2) (fun j hj1 hj2 ↦ ⟨j, rfl, hj1, hj2⟩) i h1 h2
        exact (hto x).symm.trans (hto y)
      · refine (connected_iff _).mpr ⟨fun x y ↦ ?_,
          ⟨⟨some (C c), Or.inl ⟨c, rfl, le_rfl, hcd⟩⟩⟩⟩
        let root : {w // w ∈ B 3} := ⟨some (C c), Or.inl ⟨c, rfl, le_rfl, hcd⟩⟩
        have hroot_eq : (⟨some (C ((finRotate m ^ dc) a)),
            Or.inl ⟨(finRotate m ^ dc) a, rfl,
              by rw [q4cDist_pow_finRotate a dc (by omega)],
              by rw [q4cDist_pow_finRotate a dc (by omega)]; exact hcd⟩⟩ : {w // w ∈ B 3}) = root :=
          Subtype.ext (by dsimp only [root]; rw [pow_finRotate_q4cDist])
        have hto : ∀ z : {w // w ∈ B 3}, (M'.toSimpleGraph.induce (B 3)).Reachable z root := by
          rintro ⟨w, ⟨i, rfl, h1, h2⟩ | ⟨u, hu, hne, rfl⟩⟩
          · rw [← hroot_eq]
            exact (harc_conn dc dd hcd (by omega) (B 3)
              (fun j hj1 hj2 ↦ Or.inl ⟨j, rfl, hj1, hj2⟩) i h1 h2).symm
          · exact hpath_conn p₁ hp₁ (B 3) (fun z hz hzne ↦ Or.inr ⟨z, hz, hzne, rfl⟩)
              (fun h ↦ hord.ne_ac (hC h).symm) u hu hne
        exact (hto x).trans (hto y).symm
      · refine (connected_iff _).mpr ⟨fun x y ↦ ?_,
          ⟨⟨some (C d), Or.inl ⟨d, rfl, le_rfl⟩⟩⟩⟩
        let root : {w // w ∈ B 4} := ⟨some (C d), Or.inl ⟨d, rfl, le_rfl⟩⟩
        have hroot_eq : (⟨some (C ((finRotate m ^ dd) a)),
            Or.inl ⟨(finRotate m ^ dd) a, rfl,
              by rw [q4cDist_pow_finRotate a dd (by omega)]⟩⟩ : {w // w ∈ B 4}) = root :=
          Subtype.ext (by dsimp only [root]; rw [pow_finRotate_q4cDist])
        have hto : ∀ z : {w // w ∈ B 4}, (M'.toSimpleGraph.induce (B 4)).Reachable z root := by
          rintro ⟨w, ⟨i, rfl, h1⟩ | ⟨u, hu, hne, rfl⟩⟩
          · rw [← hroot_eq]
            exact (harc_conn dd m hdm le_rfl (B 4)
              (fun j hj1 _ ↦ Or.inl ⟨j, rfl, hj1⟩) i h1 (q4cDist_lt a i)).symm
          · exact hpath_conn p₂ hp₂ (B 4) (fun z hz hzne ↦ Or.inr ⟨z, hz, hzne, rfl⟩)
              (fun h ↦ hord.ne_bd (hC h).symm) u hu hne
        exact (hto x).trans (hto y).symm
    · intro k₁ k₂ hne
      rw [Set.disjoint_left]
      intro w hw1 hw2
      have hC_inj_opt : ∀ {i j : Fin m}, (some (C i) : Option W) = some (C j) → i = j :=
        fun h ↦ hC (Option.some.inj h)
      have hp1_range : ∀ {u : W} {i : Fin m}, u ∈ p₁.support → u ≠ C a → u = C i → i = c := by
        intro u i hu hne' heq
        rcases hav₁ u hu ⟨i, heq.symm⟩ with rfl | rfl
        · exact (hne' rfl).elim
        · exact hC heq.symm
      have hp2_range : ∀ {u : W} {i : Fin m}, u ∈ p₂.support → u ≠ C b → u = C i → i = d := by
        intro u i hu hne' heq
        rcases hav₂ u hu ⟨i, heq.symm⟩ with rfl | rfl
        · exact (hne' rfl).elim
        · exact hC heq.symm
      fin_cases k₁ <;> fin_cases k₂
      all_goals try exact hne rfl
      · rcases hw1 with rfl; rcases hw2 with ⟨_, h, _⟩; nomatch h
      · rcases hw1 with rfl; rcases hw2 with ⟨_, h, _⟩; nomatch h
      · rcases hw1 with rfl; rcases hw2 with ⟨_, h, _⟩ | ⟨_, _, _, h⟩ <;> nomatch h
      · rcases hw1 with rfl; rcases hw2 with ⟨_, h, _⟩ | ⟨_, _, _, h⟩ <;> nomatch h
      · rcases hw2 with rfl; rcases hw1 with ⟨_, h, _⟩; nomatch h
      · rcases hw1 with ⟨i, rfl, h1⟩; rcases hw2 with ⟨j, h, h2, _⟩
        have := hC_inj_opt h; subst this; omega
      · rcases hw1 with ⟨i, rfl, h1⟩
        rcases hw2 with ⟨j, h, h2, _⟩ | ⟨u, hu, hne', h⟩
        · have := hC_inj_opt h; subst this; omega
        · have := hp1_range hu hne' (Option.some.inj h.symm); subst this; omega
      · rcases hw1 with ⟨i, rfl, h1⟩
        rcases hw2 with ⟨j, h, h2⟩ | ⟨u, hu, hne', h⟩
        · have := hC_inj_opt h; subst this; omega
        · have := hp2_range hu hne' (Option.some.inj h.symm); subst this; omega
      · rcases hw2 with rfl; rcases hw1 with ⟨_, h, _⟩; nomatch h
      · rcases hw1 with ⟨i, rfl, h1, _⟩; rcases hw2 with ⟨j, h, h2⟩
        have := hC_inj_opt h; subst this; omega
      · rcases hw1 with ⟨i, rfl, _, h1⟩
        rcases hw2 with ⟨j, h, h2, _⟩ | ⟨u, hu, hne', h⟩
        · have := hC_inj_opt h; subst this; omega
        · have := hp1_range hu hne' (Option.some.inj h.symm); subst this; omega
      · rcases hw1 with ⟨i, rfl, _, h1⟩
        rcases hw2 with ⟨j, h, h2⟩ | ⟨u, hu, hne', h⟩
        · have := hC_inj_opt h; subst this; omega
        · have := hp2_range hu hne' (Option.some.inj h.symm); subst this; omega
      · rcases hw2 with rfl; rcases hw1 with ⟨_, h, _⟩ | ⟨_, _, _, h⟩ <;> nomatch h
      · rcases hw2 with ⟨i, rfl, h1⟩
        rcases hw1 with ⟨j, h, h2, _⟩ | ⟨u, hu, hne', h⟩
        · have := hC_inj_opt h; subst this; omega
        · have := hp1_range hu hne' (Option.some.inj h.symm); subst this; omega
      · rcases hw2 with ⟨i, rfl, _, h1⟩
        rcases hw1 with ⟨j, h, h2, _⟩ | ⟨u, hu, hne', h⟩
        · have := hC_inj_opt h; subst this; omega
        · have := hp1_range hu hne' (Option.some.inj h.symm); subst this; omega
      · rcases hw1 with ⟨i, rfl, _, h1⟩ | ⟨u₁, hu₁, hne₁, rfl⟩
        · rcases hw2 with ⟨j, h, h2⟩ | ⟨u₂, hu₂, hne₂, h⟩
          · have := hC_inj_opt h; subst this; omega
          · have := hp2_range hu₂ hne₂ (Option.some.inj h.symm); subst this; omega
        · rcases hw2 with ⟨j, h, h2⟩ | ⟨u₂, hu₂, _, h⟩
          · have := hp1_range hu₁ hne₁ (Option.some.inj h); subst this; omega
          · exact hdisj hu₁ (Option.some.inj h ▸ hu₂)
      · rcases hw2 with rfl; rcases hw1 with ⟨_, h, _⟩ | ⟨_, _, _, h⟩ <;> nomatch h
      · rcases hw2 with ⟨i, rfl, h1⟩
        rcases hw1 with ⟨j, h, h2⟩ | ⟨u, hu, hne', h⟩
        · have := hC_inj_opt h; subst this; omega
        · have := hp2_range hu hne' (Option.some.inj h.symm); subst this; omega
      · rcases hw2 with ⟨i, rfl, _, h1⟩
        rcases hw1 with ⟨j, h, h2⟩ | ⟨u, hu, hne', h⟩
        · have := hC_inj_opt h; subst this; omega
        · have := hp2_range hu hne' (Option.some.inj h.symm); subst this; omega
      · rcases hw2 with ⟨i, rfl, _, h1⟩ | ⟨u₁, hu₁, hne₁, rfl⟩
        · rcases hw1 with ⟨j, h, h2⟩ | ⟨u₂, hu₂, hne₂, h⟩
          · have := hC_inj_opt h; subst this; omega
          · have := hp2_range hu₂ hne₂ (Option.some.inj h.symm); subst this; omega
        · rcases hw1 with ⟨j, h, h2⟩ | ⟨u₂, hu₂, _, h⟩
          · have := hp1_range hu₁ hne₁ (Option.some.inj h); subst this; omega
          · exact hdisj hu₁ (Option.some.inj h.symm ▸ hu₂)
    · intro k₁ k₂ hne
      have hadj_symm : ∀ (i j : Fin 5),
          (∃ x ∈ B i, ∃ y ∈ B j, M'.toSimpleGraph.Adj x y) →
          (∃ x ∈ B j, ∃ y ∈ B i, M'.toSimpleGraph.Adj x y) :=
        fun _ _ ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h.symm⟩
      have h01 : ∃ x ∈ B 0, ∃ y ∈ B 1, M'.toSimpleGraph.Adj x y :=
        ⟨none, rfl, some (C a), ⟨a, rfl, by rw [q4cDist_self]; exact h0b⟩, hstarC a⟩
      have h02 : ∃ x ∈ B 0, ∃ y ∈ B 2, M'.toSimpleGraph.Adj x y :=
        ⟨none, rfl, some (C b), ⟨b, rfl, le_rfl, hbc⟩, hstarC b⟩
      have h03 : ∃ x ∈ B 0, ∃ y ∈ B 3, M'.toSimpleGraph.Adj x y :=
        ⟨none, rfl, some (C c), Or.inl ⟨c, rfl, le_rfl, hcd⟩, hstarC c⟩
      have h04 : ∃ x ∈ B 0, ∃ y ∈ B 4, M'.toSimpleGraph.Adj x y :=
        ⟨none, rfl, some (C d), Or.inl ⟨d, rfl, le_rfl⟩, hstarC d⟩
      have h12 : ∃ x ∈ B 1, ∃ y ∈ B 2, M'.toSimpleGraph.Adj x y := by
        let i₁ := (finRotate m ^ (db - 1)) a
        have hrot : finRotate m i₁ = b := by
          dsimp only [i₁]
          rw [← Perm.mul_apply, ← pow_succ', show db - 1 + 1 = db by omega, pow_finRotate_q4cDist]
        refine ⟨some (C i₁), ⟨i₁, rfl, by rw [q4cDist_pow_finRotate a _ (by omega)]; omega⟩,
          some (C b), ⟨b, rfl, le_rfl, hbc⟩, ?_⟩
        rw [← hrot]; exact hadj' _ _ (fc.adj_finRotate hbm hC i₁)
      have h23 : ∃ x ∈ B 2, ∃ y ∈ B 3, M'.toSimpleGraph.Adj x y := by
        let i₂ := (finRotate m ^ (dc - 1)) a
        have hrot : finRotate m i₂ = c := by
          dsimp only [i₂]
          rw [← Perm.mul_apply, ← pow_succ', show dc - 1 + 1 = dc by omega, pow_finRotate_q4cDist]
        refine ⟨some (C i₂), ⟨i₂, rfl, by rw [q4cDist_pow_finRotate a _ (by omega)]; omega,
            by rw [q4cDist_pow_finRotate a _ (by omega)]; omega⟩,
          some (C c), Or.inl ⟨c, rfl, le_rfl, hcd⟩, ?_⟩
        rw [← hrot]; exact hadj' _ _ (fc.adj_finRotate hbm hC i₂)
      have h34 : ∃ x ∈ B 3, ∃ y ∈ B 4, M'.toSimpleGraph.Adj x y := by
        let i₃ := (finRotate m ^ (dd - 1)) a
        have hrot : finRotate m i₃ = d := by
          dsimp only [i₃]
          rw [← Perm.mul_apply, ← pow_succ', show dd - 1 + 1 = dd by omega, pow_finRotate_q4cDist]
        refine ⟨some (C i₃), Or.inl ⟨i₃, rfl, by rw [q4cDist_pow_finRotate a _ (by omega)]; omega,
            by rw [q4cDist_pow_finRotate a _ (by omega)]; omega⟩,
          some (C d), Or.inl ⟨d, rfl, le_rfl⟩, ?_⟩
        rw [← hrot]; exact hadj' _ _ (fc.adj_finRotate hbm hC i₃)
      have h41 : ∃ x ∈ B 4, ∃ y ∈ B 1, M'.toSimpleGraph.Adj x y := by
        let i₄ := (finRotate m ^ (m - 1)) a
        have hrot : finRotate m i₄ = a := by
          apply Fin.ext
          dsimp only [i₄]
          rw [← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega, finRotate_pow_val,
            Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
        refine ⟨some (C i₄), Or.inl ⟨i₄, rfl, by rw [q4cDist_pow_finRotate a _ (by omega)]; omega⟩,
          some (C a), ⟨a, rfl, by rw [q4cDist_self]; exact h0b⟩, ?_⟩
        rw [← hrot]; exact hadj' _ _ (fc.adj_finRotate hbm hC i₄)
      have hwalk_first : ∀ {u v : W} (q : M.toSimpleGraph.Walk u v), u ≠ v →
          ∃ x ∈ q.support, x ≠ u ∧ M.toSimpleGraph.Adj u x := fun q hne' ↦ by
        cases q with
        | nil => exact (hne' rfl).elim
        | cons hadj q' =>
          exact ⟨_, List.mem_cons_of_mem _ q'.start_mem_support, hadj.ne.symm, hadj⟩
      have h13 : ∃ x ∈ B 1, ∃ y ∈ B 3, M'.toSimpleGraph.Adj x y := by
        obtain ⟨x, hx, hxu, hadj⟩ := hwalk_first p₁ (fun h ↦ hord.ne_ac (hC h))
        exact ⟨some (C a), ⟨a, rfl, by rw [q4cDist_self]; exact h0b⟩,
          some x, Or.inr ⟨x, hx, hxu, rfl⟩, hadj' _ _ hadj⟩
      have h24 : ∃ x ∈ B 2, ∃ y ∈ B 4, M'.toSimpleGraph.Adj x y := by
        obtain ⟨x, hx, hxu, hadj⟩ := hwalk_first p₂ (fun h ↦ hord.ne_bd (hC h))
        exact ⟨some (C b), ⟨b, rfl, le_rfl, hbc⟩,
          some x, Or.inr ⟨x, hx, hxu, rfl⟩, hadj' _ _ hadj⟩
      fin_cases k₁ <;> fin_cases k₂
      all_goals
        first
        | exact (hne rfl).elim
        | exact h01 | exact h02 | exact h03 | exact h04
        | exact h12 | exact h23 | exact h34 | exact h41 | exact h13 | exact h24
        | exact hadj_symm 0 1 h01 | exact hadj_symm 0 2 h02
        | exact hadj_symm 0 3 h03 | exact hadj_symm 0 4 h04
        | exact hadj_symm 1 2 h12 | exact hadj_symm 2 3 h23
        | exact hadj_symm 3 4 h34 | exact hadj_symm 4 1 h41
        | exact hadj_symm 1 3 h13 | exact hadj_symm 2 4 h24
  exact M'.isWagnerPlanar.1 ⟨B, hmod⟩

/-! ### 4. Monotonicity of Disjoint Paths Leaving a Boundary Vertex Star -/

/-- Two vertex-disjoint walks leaving a boundary vertex `C i₀` along darts
`(M.ρ ^ r₁) (fc.dart i₀)` and `(M.ρ ^ r₂) (fc.dart i₀)` (`0 < r₁ < r₂ < deg`) without returning
to `C i₀`, and ending at boundary vertices `C j₁, C j₂`, respect the cyclic order of the outer
face: `q4cDist i₀ j₁ < q4cDist i₀ j₂`. -/
theorem monotone_endpoints_of_vertex_star (M : Q4CMap W) {m : ℕ} (hm : 3 ≤ m)
    {C : Fin m → W} (hC : Function.Injective C) (fc : M.FaceCycle C)
    (i₀ j₁ j₂ : Fin m) (hj₁ : j₁ ≠ i₀) (hj₂ : j₂ ≠ i₀)
    {r₁ r₂ : ℕ} (hr₁_pos : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hper : ∀ t, 0 < t → t ≤ r₂ → (M.ρ ^ t) (fc.dart i₀) ≠ fc.dart i₀)
    (hα₁ : M.vtx (M.α ((M.ρ ^ r₁) (fc.dart i₀))) ≠ C i₀)
    (hα₂ : M.vtx (M.α ((M.ρ ^ r₂) (fc.dart i₀))) ≠ C i₀)
    (p₁ : M.toSimpleGraph.Walk (M.vtx (M.α ((M.ρ ^ r₁) (fc.dart i₀)))) (C j₁))
    (p₂ : M.toSimpleGraph.Walk (M.vtx (M.α ((M.ρ ^ r₂) (fc.dart i₀)))) (C j₂))
    (hp₁_av : C i₀ ∉ p₁.support) (hp₂_av : C i₀ ∉ p₂.support)
    (hdisj : List.Disjoint p₁.support p₂.support) :
    q4cDist i₀ j₁ < q4cDist i₀ j₂ := by
  classical
  let d₀ : Fin M.n := fc.dart i₀
  let q : Fin M.n := (M.ρ ^ r₁) d₀
  let e₂d : Fin M.n := (M.ρ ^ r₂) d₀
  have hpq : d₀ ≠ q := (hper r₁ hr₁_pos (le_of_lt hr₁₂)).symm
  have hv_pow : ∀ t : ℕ, M.vtx ((M.ρ ^ t) d₀) = C i₀ := by
    intro t
    induction t with
    | zero => exact fc.hvtx i₀
    | succ t ih => rw [pow_succ', Perm.mul_apply, M.vtx_rot, ih]
  have hv_pq : M.vtx d₀ = M.vtx q := (fc.hvtx i₀).trans (hv_pow r₁).symm
  obtain ⟨M', ι, e₁, e₂, he₁_out, he₂_out, he₁₂, _, hve₁, hve₂, hαe₁, hαe₂, hα_ι,
    hv_p, hv_q, hv_other, _, hρ_e₁, hρ_q, hρ_e₂, hρ_p, hρ_other,
    hf_p, hf_e₁, hf_q, hf_e₂, hf_other⟩ := M.exists_splitVertex d₀ q hpq hv_pq
  have hvp_eq : M.vtx d₀ = C i₀ := fc.hvtx i₀
  -- Step 1: `ι e₂d` has vertex `none` because it lies on the `M'.ρ`-orbit of `e₂`.
  have hv_e₂d : M'.vtx (ι e₂d) = none := by
    have hsc : ∀ s : ℕ, 1 ≤ s → s ≤ r₂ - r₁ →
        M'.ρ.SameCycle e₂ (ι ((M.ρ ^ (r₁ + s)) d₀)) := by
      intro s
      induction s with
      | zero => omega
      | succ s ih =>
        intro _ hsle
        by_cases hs0 : s = 0
        · subst hs0
          refine ⟨1, ?_⟩
          rw [zpow_one, hρ_e₂, pow_succ', Perm.mul_apply]
        · have hprev := ih (by omega) (by omega)
          let x := (M.ρ ^ (r₁ + s)) d₀
          have hx_ne_p : x ≠ d₀ := hper (r₁ + s) (by omega) (by omega)
          have hx_ne_q : x ≠ q := fun heq ↦ by
            have hcancel : (M.ρ ^ s) d₀ = d₀ := (M.ρ ^ r₁).injective (by
              rw [← Perm.mul_apply, ← pow_add]; exact heq)
            exact hper s (by omega) (by omega) hcancel
          have hstep : M'.ρ (ι x) = ι ((M.ρ ^ (r₁ + (s + 1))) d₀) := by
            rw [hρ_other x hx_ne_p hx_ne_q]
            congr 1
            rw [show r₁ + (s + 1) = (r₁ + s) + 1 by omega, pow_succ', Perm.mul_apply]
          exact hprev.trans ⟨1, by rw [zpow_one, hstep]⟩
    have hsc_e₂d : M'.ρ.SameCycle e₂ (ι e₂d) := by
      have h1 := hsc (r₂ - r₁) (by omega) le_rfl
      rw [show r₁ + (r₂ - r₁) = r₂ by omega] at h1
      exact h1
    exact ((M'.hvtx_sameCycle e₂ (ι e₂d)).mp hsc_e₂d).symm.trans hve₂
  -- Step 2: Build the expanded `(m + 1)`-face cycle `C'` in `M'`.
  let C' : Fin (m + 1) → Option W := fun k ↦
    if k.1 = 0 then none
    else if k.1 = 1 then some (C i₀)
    else some (C ((finRotate m ^ (k.1 - 1)) i₀))
  let dart' : Fin (m + 1) → Fin M'.n := fun k ↦
    if k.1 = 0 then ι d₀
    else if k.1 = 1 then e₁
    else ι (fc.dart ((finRotate m ^ (k.1 - 1)) i₀))
  have hrot_ne : ∀ t : ℕ, 1 ≤ t → t < m → (finRotate m ^ t) i₀ ≠ i₀ := fun t ht1 htm h ↦ by
    have := q4cDist_pow_finRotate i₀ t htm
    rw [h, q4cDist_self] at this; omega
  have hC'_inj : Function.Injective C' := by
    intro k₁ k₂ heq
    dsimp only [C'] at heq
    by_cases h10 : k₁.1 = 0 <;> by_cases h20 : k₂.1 = 0
    · exact Fin.ext (by omega)
    · simp only [h10, h20, ↓reduceIte] at heq
      split_ifs at heq
    · simp only [h10, h20, ↓reduceIte] at heq
      split_ifs at heq
    · simp only [h10, h20, ↓reduceIte] at heq
      by_cases h11 : k₁.1 = 1 <;> by_cases h21 : k₂.1 = 1
      · exact Fin.ext (by omega)
      · simp only [h11, h21, ↓reduceIte] at heq
        exact (hrot_ne (k₂.1 - 1) (by omega) (by omega) (hC (Option.some.inj heq)).symm).elim
      · simp only [h11, h21, ↓reduceIte] at heq
        exact (hrot_ne (k₁.1 - 1) (by omega) (by omega) (hC (Option.some.inj heq))).elim
      · simp only [h11, h21, ↓reduceIte] at heq
        have h1 : (finRotate m ^ (k₁.1 - 1)) i₀ = (finRotate m ^ (k₂.1 - 1)) i₀ :=
          hC (Option.some.inj heq)
        have h2 := q4cDist_pow_finRotate i₀ (k₁.1 - 1) (by omega)
        have h3 := q4cDist_pow_finRotate i₀ (k₂.1 - 1) (by omega)
        rw [h1] at h2; exact Fin.ext (by omega)
  have hdart'_inj : Function.Injective dart' := by
    intro k₁ k₂ heq
    dsimp only [dart'] at heq
    by_cases h11 : k₁.1 = 1 <;> by_cases h21 : k₂.1 = 1
    · exact Fin.ext (by omega)
    · simp only [h11, ↓reduceIte] at heq
      by_cases h20 : k₂.1 = 0
      · simp only [h20, ↓reduceIte] at heq; exact (he₁_out ⟨_, heq.symm⟩).elim
      · simp only [h20, h21, ↓reduceIte] at heq; exact (he₁_out ⟨_, heq.symm⟩).elim
    · simp only [h21, ↓reduceIte] at heq
      by_cases h10 : k₁.1 = 0
      · simp only [h10, ↓reduceIte] at heq; exact (he₁_out ⟨_, heq⟩).elim
      · simp only [h10, h11, ↓reduceIte] at heq; exact (he₁_out ⟨_, heq⟩).elim
    · by_cases h10 : k₁.1 = 0 <;> by_cases h20 : k₂.1 = 0
      · exact Fin.ext (by omega)
      · simp only [h10, h20, h21, ↓reduceIte] at heq
        exact (hrot_ne (k₂.1 - 1) (by omega) (by omega) (fc.hinj (ι.injective heq)).symm).elim
      · simp only [h10, h11, h20, ↓reduceIte] at heq
        exact (hrot_ne (k₁.1 - 1) (by omega) (by omega) (fc.hinj (ι.injective heq))).elim
      · simp only [h10, h11, h20, h21, ↓reduceIte] at heq
        have h1 := fc.hinj (ι.injective heq)
        have h2 := q4cDist_pow_finRotate i₀ (k₁.1 - 1) (by omega)
        have h3 := q4cDist_pow_finRotate i₀ (k₂.1 - 1) (by omega)
        rw [h1] at h2; exact Fin.ext (by omega)
  have hfc' : M'.FaceCycle C' :=
    { dart := dart'
      hvtx := fun k ↦ by
        dsimp only [dart', C']
        by_cases hk0 : k.1 = 0
        · simp only [hk0, ↓reduceIte]; exact hv_p
        · by_cases hk1 : k.1 = 1
          · simp only [hk0, ↓reduceIte]; simp only [hk1, ↓reduceIte]; rw [hve₁, hvp_eq]
          · simp only [hk0, hk1, ↓reduceIte]
            have hne_v : M.vtx (fc.dart ((finRotate m ^ (k.1 - 1)) i₀)) ≠ M.vtx d₀ := by
              rw [fc.hvtx, hvp_eq]
              exact fun h ↦ hrot_ne (k.1 - 1) (by omega) (by omega) (hC h)
            rw [hv_other _ hne_v, fc.hvtx]
      hstep := fun k ↦ by
        have hrot_v := finRotate_val_eq k
        dsimp only [dart']
        by_cases hk0 : k.1 = 0
        · simp only [hk0, ↓reduceIte]
          have hr1 : (finRotate (m + 1) k).1 = 1 := by
            rw [hrot_v, hk0, zero_add, Nat.mod_eq_of_lt (by omega)]
          have hr0 : (finRotate (m + 1) k).1 ≠ 0 := by omega
          simp only [hr0, ↓reduceIte]; simp only [hr1, ↓reduceIte]
          exact hf_p
        · by_cases hk1 : k.1 = 1
          · simp only [hk0, ↓reduceIte]; simp only [hk1, ↓reduceIte]
            have hr2 : (finRotate (m + 1) k).1 = 2 := by
              rw [hrot_v, hk1, Nat.mod_eq_of_lt (by omega)]
            have hr0 : (finRotate (m + 1) k).1 ≠ 0 := by omega
            have hr1 : (finRotate (m + 1) k).1 ≠ 1 := by omega
            simp only [hr0, hr1, ↓reduceIte]
            rw [hf_e₁, fc.hstep]
            congr 2; rw [hr2]; simp
          · simp only [hk0, hk1, ↓reduceIte]
            let idx := (finRotate m ^ (k.1 - 1)) i₀
            have hne_i₀ : idx ≠ i₀ := hrot_ne (k.1 - 1) (by omega) (by omega)
            have hne_p : fc.dart idx ≠ d₀ := fun h ↦ hne_i₀ (fc.hinj h)
            have hne_q : fc.dart idx ≠ q := fun h ↦ by
              have hv := congrArg M.vtx h
              rw [fc.hvtx, hv_pow r₁] at hv
              exact hne_i₀ (hC hv)
            rw [hf_other _ hne_p hne_q, fc.hstep]
            by_cases hlast : k.1 = m
            · have hr0 : (finRotate (m + 1) k).1 = 0 := by
                rw [hrot_v, hlast, Nat.mod_self]
              simp only [hr0, ↓reduceIte]
              congr 2
              dsimp only [idx]
              rw [← Perm.mul_apply, ← pow_succ', show k.1 - 1 + 1 = m by omega]
              apply Fin.ext
              rw [finRotate_pow_val, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
            · have hrs : (finRotate (m + 1) k).1 = k.1 + 1 := by
                rw [hrot_v, Nat.mod_eq_of_lt (by omega)]
              have hr0 : (finRotate (m + 1) k).1 ≠ 0 := by omega
              have hr1 : (finRotate (m + 1) k).1 ≠ 1 := by omega
              simp only [hr0, hr1, ↓reduceIte]
              congr 2
              dsimp only [idx]
              rw [← Perm.mul_apply, ← pow_succ', show k.1 - 1 + 1 = k.1 by omega,
                show (finRotate (m + 1) k).1 - 1 = k.1 by omega]
      hinj := hdart'_inj }
  -- Step 3: Lift `p₁` and `p₂` to disjoint walks `Q₁` (from `C' 1`) and `Q₂` (from `C' 0`).
  have hlift : ∀ {u v : W} (p : M.toSimpleGraph.Walk u v), C i₀ ∉ p.support →
      ∃ Q : M'.toSimpleGraph.Walk (some u) (some v),
        Q.support = p.support.map some := by
    intro u v p hav
    induction p with
    | nil => exact ⟨.nil, rfl⟩
    | cons hadj p' ih =>
      rename_i a b c'
      have ha : a ≠ C i₀ := fun h ↦ hav (h ▸ List.mem_cons_self)
      have hb : b ≠ C i₀ := fun h ↦ hav (List.mem_cons_of_mem _ (h ▸ p'.start_mem_support))
      have hav' : C i₀ ∉ p'.support := fun h ↦ hav (List.mem_cons_of_mem _ h)
      obtain ⟨Q', hQ'⟩ := ih hav'
      have hadj' : M'.toSimpleGraph.Adj (some a) (some b) := by
        obtain ⟨hne_ab, d, hd1, hd2⟩ := hadj
        refine ⟨fun h ↦ hne_ab (Option.some.inj h), ι d, ?_, ?_⟩
        · rw [hv_other d (by rw [hd1, hvp_eq]; exact ha), hd1]
        · rw [hα_ι, hv_other (M.α d) (by rw [hd2, hvp_eq]; exact hb), hd2]
      exact ⟨.cons hadj' Q', by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hQ']⟩
  obtain ⟨Q₁', hQ₁'⟩ := hlift p₁ hp₁_av
  obtain ⟨Q₂', hQ₂'⟩ := hlift p₂ hp₂_av
  have hedge₁ : M'.toSimpleGraph.Adj (some (C i₀)) (some (M.vtx (M.α q))) := by
    refine ⟨fun h ↦ hα₁ (Option.some.inj h).symm, ι q, ?_, ?_⟩
    · rw [hv_q, hvp_eq]
    · rw [hα_ι, hv_other (M.α q) (by rw [hvp_eq]; exact hα₁)]
  have hedge₂ : M'.toSimpleGraph.Adj none (some (M.vtx (M.α e₂d))) := by
    refine ⟨by simp, ι e₂d, hv_e₂d, ?_⟩
    rw [hα_ι, hv_other (M.α e₂d) (by rw [hvp_eq]; exact hα₂)]
  let d₁ := q4cDist i₀ j₁
  let d₂ := q4cDist i₀ j₂
  have hd₁_pos : 0 < d₁ := q4cDist_pos_iff.mpr hj₁.symm
  have hd₂_pos : 0 < d₂ := q4cDist_pos_iff.mpr hj₂.symm
  have hd₁_lt : d₁ < m := q4cDist_lt i₀ j₁
  have hd₂_lt : d₂ < m := q4cDist_lt i₀ j₂
  have hne_j : j₁ ≠ j₂ := fun h ↦
    hdisj p₁.end_mem_support (h ▸ p₂.end_mem_support)
  have hd_ne : d₁ ≠ d₂ := fun heq ↦ by
    have h1 := pow_finRotate_q4cDist i₀ j₁
    have h2 := pow_finRotate_q4cDist i₀ j₂
    rw [show q4cDist i₀ j₁ = q4cDist i₀ j₂ from heq, h2] at h1
    exact hne_j h1.symm
  by_contra hge
  have hlt : d₂ < d₁ := by omega
  let k0 : Fin (m + 1) := ⟨0, by omega⟩
  let k1 : Fin (m + 1) := ⟨1, by omega⟩
  let k2 : Fin (m + 1) := ⟨1 + d₂, by omega⟩
  let k3 : Fin (m + 1) := ⟨1 + d₁, by omega⟩
  have hC'0 : C' k0 = none := by simp [C', k0]
  have hC'1 : C' k1 = some (C i₀) := by simp [C', k1]
  have hC'2 : C' k2 = some (C j₂) := by
    dsimp only [C', k2]
    have h0 : ¬ (1 + d₂ = 0) := by omega
    have h1 : ¬ (1 + d₂ = 1) := by omega
    simp only [h0, h1, ↓reduceIte, show 1 + d₂ - 1 = d₂ by omega]
    rw [pow_finRotate_q4cDist]
  have hC'3 : C' k3 = some (C j₁) := by
    dsimp only [C', k3]
    have h0 : ¬ (1 + d₁ = 0) := by omega
    have h1 : ¬ (1 + d₁ = 1) := by omega
    simp only [h0, h1, ↓reduceIte, show 1 + d₁ - 1 = d₁ by omega]
    rw [pow_finRotate_q4cDist]
  have hord' : CyclicOrder4 k0 k1 k2 k3 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [q4cDist_of_le (by dsimp [k0, k1]; omega)]; dsimp [k0, k1]; omega
    · rw [q4cDist_of_le (by dsimp [k0, k1]; omega), q4cDist_of_le (by dsimp [k0, k2]; omega)]
      dsimp [k0, k1, k2]; omega
    · rw [q4cDist_of_le (by dsimp [k0, k2]; omega), q4cDist_of_le (by dsimp [k0, k3]; omega)]
      dsimp [k0, k2, k3]; omega
  let Q₁ : M'.toSimpleGraph.Walk (C' k1) (C' k3) :=
    (Walk.cons hedge₁ Q₁').copy hC'1.symm hC'3.symm
  let Q₂ : M'.toSimpleGraph.Walk (C' k0) (C' k2) :=
    (Walk.cons hedge₂ Q₂').copy hC'0.symm hC'2.symm
  have hQ_disj : List.Disjoint Q₂.support Q₁.support := by
    intro w hw2 hw1
    rw [Walk.support_copy, Walk.support_cons, hQ₂', List.mem_cons] at hw2
    rw [Walk.support_copy, Walk.support_cons, hQ₁', List.mem_cons] at hw1
    rcases hw2 with rfl | hw2'
    · rcases hw1 with h | h
      · nomatch h
      · rw [List.mem_map] at h; obtain ⟨_, _, h'⟩ := h; nomatch h'
    · rw [List.mem_map] at hw2'
      obtain ⟨u₂, hu₂, rfl⟩ := hw2'
      rcases hw1 with h | h
      · exact hp₂_av (Option.some.inj h ▸ hu₂)
      · rw [List.mem_map] at h
        obtain ⟨u₁, hu₁, heq⟩ := h
        exact hdisj hu₁ (Option.some.inj heq ▸ hu₂)
  exact not_hasCross_of_hasFaceCycle M' hC'_inj hfc' ⟨k0, k1, k2, k3, hord', Q₂, Q₁, hQ_disj⟩

end Q4CMap

end SimpleGraph
