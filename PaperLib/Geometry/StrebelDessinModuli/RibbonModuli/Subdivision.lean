module

public import PaperLib.Geometry.StrebelDessinModuli.RibbonModuli.Basic

import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Ribbon Graph Edge Subdivision and Bipartiteness Parity

Foundations (under standard Lean axioms) for edge subdivision on `PaperLib.RibbonGraph`:

1. **Edge subdivision (`RibbonGraph.subdivide`)**: replacing each edge `e` by `k e ≥ 1` consecutive
   edges preserves `faceCount`, `eulerChar`, `genus`, and `IsConnected`, updates `edgeCount` to
   `∑ e, k e` and `vertexCount` to `V + ∑ e, (k e - 1)`, transports `faceDegree`, and lifts
   isomorphisms functorially via `Iso.liftSubdivide`.
2. **Uniform subdivisions and bipartiteness parity**: `IsUniformSubdivision` and
   `isBipartite_subdivide_iff` characterize when an edge subdivision of `M` admits a proper
   `2`-coloring in terms of the mod-`2` parity of `k`.

## Main declarations

* `PaperLib.RibbonGraph.SubdividedDart`, `PaperLib.RibbonGraph.subdivide`,
  `PaperLib.RibbonGraph.subMk`, `PaperLib.RibbonGraph.subMk0`,
  `PaperLib.RibbonGraph.subdivideFaceEquiv`, `PaperLib.RibbonGraph.Iso.liftSubdivide`,
  `PaperLib.RibbonGraph.IsUniformSubdivision`: edge subdivision construction and topological
  invariants.
* `PaperLib.RibbonGraph.isBipartite_subdivide_iff`: parity characterization of bipartiteness for
  edge subdivisions.
-/

public section

universe u

namespace TauCeti


open PaperLib
private theorem apply_zpow_eq_of_step {α β : Type*} (σ : Equiv.Perm α) (f : α → β)
    (hf : ∀ x, f (σ x) = f x) (n : ℤ) (x : α) : f ((σ ^ n) x) = f x := by
  induction n generalizing x with
  | zero => rfl
  | succ _ ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hf]
  | pred _ ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]; exact (hf (σ⁻¹ x)).symm.trans (by simp)

private theorem apply_mem_closure_eq {α β : Type*} {S : Set (Equiv.Perm α)} (f : α → β)
    (hf : ∀ σ ∈ S, ∀ x, f (σ x) = f x) {g : Equiv.Perm α} (hg : g ∈ Subgroup.closure S) (x : α) :
    f (g x) = f x :=
  Subgroup.closure_induction (fun τ hτ ↦ hf τ hτ) (fun _ ↦ rfl)
    (fun _ _ _ _ h₁ h₂ z ↦ (h₁ _).trans (h₂ z))
    (fun τ _ hτ z ↦ (hτ (τ⁻¹ z)).symm.trans (by simp)) hg x

private theorem mod_two_sub_eq_one {a b : ℕ} (h : b ≤ a) :
    ((a - b) % 2 == 1) = xor (a % 2 == 1) (b % 2 == 1) := by
  have hsub : (a - b) % 2 = (a % 2 + b % 2) % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [hsub, ha, hb]

end TauCeti
namespace PaperLib.RibbonGraph
open TauCeti

section Subdivide

variable (M : RibbonGraph.{u})

/-- The dart type `(d : M.D) × Fin (k (M.edgeOf d))` of the edge subdivision of `M`. -/
abbrev SubdividedDart (k : M.Edge → ℕ) : Type u := (d : M.D) × Fin (k (M.edgeOf d))

private theorem subdividedDart_ext {k : M.Edge → ℕ} {x y : M.SubdividedDart k}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨_, ⟨_, _⟩⟩; rcases y with ⟨_, ⟨_, _⟩⟩; dsimp at h1 h2; subst h1; subst h2; rfl

/-- **Edge subdivision** of `M` replacing each edge `e` by `k e ≥ 1` consecutive edges. -/
@[expose] def subdivide (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) : RibbonGraph.{u} where
  D := M.SubdividedDart k; fintypeD := inferInstance; decidableEqD := inferInstance
  rot :=
    let ext (a b : M.SubdividedDart k) (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) : a = b := by
      rcases a with ⟨_, ⟨_, _⟩⟩; rcases b with ⟨_, ⟨_, _⟩⟩; dsimp at h1 h2; subst h1; subst h2; rfl
    let step (σ : Equiv.Perm M.D) : M.SubdividedDart k → M.SubdividedDart k := fun ⟨d, j⟩ ↦
      if h : j.1 = 0 then ⟨σ d, ⟨0, hk _⟩⟩
      else ⟨M.edgeRev d, ⟨k (M.edgeOf (M.edgeRev d)) - j.1, by
        have := j.2; rw [M.edgeOf_edgeRev]; omega⟩⟩
    have hcomp (σ : Equiv.Perm M.D) (x : M.SubdividedDart k) : step σ⁻¹ (step σ x) = x := by
      rcases x with ⟨d, j⟩; dsimp only [step]
      by_cases h1 : j.1 = 0
      · rw [dite_eq_left h1, dite_eq_left rfl]; exact ext _ _ (σ.symm_apply_apply d) h1.symm
      · have h2 : k (M.edgeOf (M.edgeRev d)) - j.1 ≠ 0 := by
          have := j.2; rw [M.edgeOf_edgeRev]; omega
        rw [dite_eq_right h1, dite_eq_right h2]; exact ext _ _ (M.edgeRev_apply_apply d) (by
          change k (M.edgeOf (M.edgeRev (M.edgeRev d))) - (k (M.edgeOf (M.edgeRev d)) - j.1) = j.1
          have := j.2; rw [M.edgeOf_edgeRev, M.edgeOf_edgeRev]; omega)
    ⟨step M.rot, step M.rot⁻¹, hcomp M.rot, fun x ↦ by simpa using hcomp M.rot⁻¹ x⟩
  edgeRev :=
    let ext (a b : M.SubdividedDart k) (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) : a = b := by
      rcases a with ⟨_, ⟨_, _⟩⟩; rcases b with ⟨_, ⟨_, _⟩⟩; dsimp at h1 h2; subst h1; subst h2; rfl
    let f : M.SubdividedDart k → M.SubdividedDart k := fun x ↦
      ⟨M.edgeRev x.1, x.2.rev.cast (congrArg k (M.edgeOf_edgeRev x.1).symm)⟩
    have hf : Function.Involutive f := fun ⟨d, ⟨j, hj⟩⟩ ↦ ext _ _ (M.edgeRev_apply_apply d) (by
      simp only [f, Fin.val_cast, Fin.val_rev, M.edgeOf_edgeRev]; omega)
    ⟨f, f, hf, hf⟩
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    refine ⟨fun ⟨d, j⟩ ↦ M.subdividedDart_ext (M.edgeRev_apply_apply d) ?_,
      fun x hx ↦ M.edgeRev_ne x.1 (congrArg Sigma.fst hx)⟩
    change k (M.edgeOf (M.edgeRev d)) - (k (M.edgeOf d) - (j.1 + 1) + 1) = j.1
    have := j.2; rw [M.edgeOf_edgeRev]; omega

/-- Constructor for a dart in the subdivision `M.subdivide k hk`. -/
@[expose] def subMk (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e)
    (d : M.D) (j : Fin (k (M.edgeOf d))) : (M.subdivide k hk).D := ⟨d, j⟩

/-- First projection of a subdivided dart `M.subMk k hk d j`. -/
@[simp] theorem subMk_fst (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e)
    (d : M.D) (j : Fin (k (M.edgeOf d))) : (M.subMk k hk d j).1 = d := rfl

/-- Second projection of a subdivided dart `M.subMk k hk d j`. -/
@[simp] theorem subMk_snd (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e)
    (d : M.D) (j : Fin (k (M.edgeOf d))) : (M.subMk k hk d j).2 = j := rfl

/-- The initial dart `(d, 0)` of a subdivided edge in `M.subdivide k hk`. -/
@[expose] def subMk0 (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) (d : M.D) : (M.subdivide k hk).D :=
  M.subMk k hk d ⟨0, hk (M.edgeOf d)⟩

private theorem subMk_ext {k : M.Edge → ℕ} {hk : ∀ e, 0 < k e}
    {x y : (M.subdivide k hk).D} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y :=
  M.subdividedDart_ext h1 h2

/-- Action of `edgeRev` on a subdivided dart `M.subMk k hk d j`. -/
theorem subdivide_edgeRev_subMk (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e)
    (d : M.D) (j : Fin (k (M.edgeOf d))) :
    (M.subdivide k hk).edgeRev (M.subMk k hk d j) =
      M.subMk k hk (M.edgeRev d) (j.rev.cast (congrArg k (M.edgeOf_edgeRev d).symm)) := rfl

/-- Action of `rot` on an initial subdivided dart `M.subMk0 k hk d`. -/
theorem subdivide_rot_zero (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) (d : M.D) :
    (M.subdivide k hk).rot (M.subMk0 k hk d) = M.subMk0 k hk (M.rot d) := rfl

private theorem subdivide_rot_inv_zero (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) (d : M.D) :
    (M.subdivide k hk).rot⁻¹ (M.subMk0 k hk d) = M.subMk0 k hk (M.rot⁻¹ d) := rfl

/-- Action of `rot` on an interior subdivided dart `M.subMk k hk d j` with `0 < j.1`. -/
theorem subdivide_rot_of_pos (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e)
    (d : M.D) (j : Fin (k (M.edgeOf d))) (hj : 0 < j.1) :
    (M.subdivide k hk).rot (M.subMk k hk d j) =
      M.subMk k hk (M.edgeRev d) ⟨k (M.edgeOf (M.edgeRev d)) - j.1, by
        have := j.2; rw [M.edgeOf_edgeRev]; omega⟩ := by
  dsimp only [subdivide, subMk]; exact dite_eq_right (Nat.ne_of_gt hj)

private theorem subdivide_edgeRev_mul_rot_of_pos (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e)
    (d : M.D) (j : Fin (k (M.edgeOf d))) (hj : 0 < j.1) :
    ((M.subdivide k hk).edgeRev * (M.subdivide k hk).rot) (M.subMk k hk d j) =
      M.subMk k hk d ⟨j.1 - 1, by omega⟩ := by
  rw [Equiv.Perm.mul_apply, M.subdivide_rot_of_pos k hk d j hj, M.subdivide_edgeRev_subMk]
  exact M.subMk_ext (M.edgeRev_apply_apply d)
    (by simp only [subMk, Fin.val_cast, Fin.val_rev, M.edgeOf_edgeRev]; omega)

private theorem subdivide_edgeRev_mul_rot_zero (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) (d : M.D) :
    ((M.subdivide k hk).edgeRev * (M.subdivide k hk).rot) (M.subMk0 k hk d) =
      M.subMk k hk (M.edgeRev (M.rot d)) ⟨k (M.edgeOf (M.edgeRev (M.rot d))) - 1, by
        have := hk (M.edgeOf (M.edgeRev (M.rot d))); omega⟩ := by
  rw [Equiv.Perm.mul_apply, M.subdivide_rot_zero, subMk0, M.subdivide_edgeRev_subMk]
  exact M.subMk_ext rfl (by simp [subMk, Fin.val_rev, M.edgeOf_edgeRev])

private theorem sameCycle_subdivide_edgeRev_mul_rot_zero (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e)
    (d : M.D) (j : Fin (k (M.edgeOf d))) :
    ((M.subdivide k hk).edgeRev * (M.subdivide k hk).rot).SameCycle
      (M.subMk k hk d j) (M.subMk0 k hk d) := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih =>
    have hstep : ((M.subdivide k hk).edgeRev * (M.subdivide k hk).rot).SameCycle
        (M.subMk k hk d ⟨n + 1, hm⟩) (M.subMk k hk d ⟨n, Nat.lt_of_succ_lt hm⟩) :=
      ⟨1, by simpa using M.subdivide_edgeRev_mul_rot_of_pos k hk d ⟨n + 1, hm⟩ (Nat.succ_pos n)⟩
    exact hstep.trans (ih (Nat.lt_of_succ_lt hm))

/-- Subdividing each edge `e` into `k e` edges yields `∑ e : M.Edge, k e` edges. -/
theorem edgeCount_subdivide (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) :
    (M.subdivide k hk).edgeCount = ∑ e : M.Edge, k e := by
  have h2 := (M.subdivide k hk).two_mul_edgeCount
  have hcard : Fintype.card (M.subdivide k hk).D = ∑ d : M.D, k (M.edgeOf d) := by
    change Fintype.card ((d : M.D) × Fin (k (M.edgeOf d))) = _; simp [Fintype.card_sigma]
  have hsum : ∑ d : M.D, k (M.edgeOf d) = 2 * ∑ e : M.Edge, k e := by
    rw [(Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := M.edgeOf)
      (fun d _ ↦ Finset.mem_univ _) (fun d ↦ k (M.edgeOf d))).symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    have hp : Finset.univ.filter (fun x : M.D ↦ M.edgeOf x = M.edgeOf d) = {d, M.edgeRev d} := by
      ext x; simp [M.edgeOf_eq_edgeOf_iff]
    rw [hp, Finset.sum_pair (M.edgeRev_ne d).symm, M.edgeOf_edgeRev, two_mul]
  omega

/-- Canonical face equivalence `(M.subdivide k hk).Face ≃ M.Face`. -/
def subdivideFaceEquiv (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) :
    (M.subdivide k hk).Face ≃ M.Face where
  toFun := Quotient.lift (fun x : (M.subdivide k hk).D ↦ M.faceOf x.1) fun x y hxy ↦ by
    have hsc : ((M.subdivide k hk).edgeRev * (M.subdivide k hk).rot).SameCycle x y := by
      have h := (M.subdivide k hk).faceOf_eq_faceOf_iff.mp (Quotient.sound hxy)
      rwa [(M.subdivide k hk).facePerm_def, Equiv.Perm.sameCycle_inv] at h
    obtain ⟨n, rfl⟩ := hsc
    refine (apply_zpow_eq_of_step _ (fun z : (M.subdivide k hk).D ↦ M.faceOf z.1) (fun z ↦ ?_)
      n x).symm
    rcases z with ⟨d, j⟩
    by_cases hj : j.1 = 0
    · have h0 : (⟨d, j⟩ : (M.subdivide k hk).D) = M.subMk0 k hk d := M.subMk_ext rfl hj
      rw [show (⟨d, j⟩ : M.SubdividedDart k) = M.subMk0 k hk d from h0,
        M.subdivide_edgeRev_mul_rot_zero k hk d]
      change M.faceOf ((M.edgeRev * M.rot) d) = M.faceOf d
      rw [M.faceOf_eq_faceOf_iff, M.facePerm_def]; exact Equiv.Perm.sameCycle_inv.mpr ⟨-1, by simp⟩
    · change M.faceOf (((M.subdivide k hk).edgeRev * (M.subdivide k hk).rot)
        (M.subMk k hk d j)).1 = M.faceOf d
      rw [M.subdivide_edgeRev_mul_rot_of_pos k hk d j (Nat.pos_of_ne_zero hj)]; rfl
  invFun := Quotient.lift (fun d : M.D ↦ (M.subdivide k hk).faceOf (M.subMk0 k hk d))
    fun d₁ d₂ hd ↦ by
      have hsc : (M.edgeRev * M.rot).SameCycle d₁ d₂ := by
        have h := M.faceOf_eq_faceOf_iff.mp (Quotient.sound hd)
        rwa [M.facePerm_def, Equiv.Perm.sameCycle_inv] at h
      obtain ⟨n, rfl⟩ := hsc
      refine (apply_zpow_eq_of_step _ (fun d : M.D ↦ (M.subdivide k hk).faceOf (M.subMk0 k hk d))
        (fun d ↦ ?_) n d₁).symm
      rw [(M.subdivide k hk).faceOf_eq_faceOf_iff, (M.subdivide k hk).facePerm_def,
        Equiv.Perm.sameCycle_inv]
      have h1 : ((M.subdivide k hk).edgeRev * (M.subdivide k hk).rot).SameCycle
          (M.subMk0 k hk d) (M.subMk k hk ((M.edgeRev * M.rot) d)
            ⟨k (M.edgeOf ((M.edgeRev * M.rot) d)) - 1, by
              have := hk (M.edgeOf ((M.edgeRev * M.rot) d)); omega⟩) :=
        ⟨1, by simpa using M.subdivide_edgeRev_mul_rot_zero k hk d⟩
      exact (h1.trans
        (M.sameCycle_subdivide_edgeRev_mul_rot_zero k hk ((M.edgeRev * M.rot) d) _)).symm
  left_inv := Quotient.ind fun x ↦ by
    change (M.subdivide k hk).faceOf (M.subMk0 k hk x.1) =
      (M.subdivide k hk).faceOf (M.subMk k hk x.1 x.2)
    rw [(M.subdivide k hk).faceOf_eq_faceOf_iff, (M.subdivide k hk).facePerm_def,
      Equiv.Perm.sameCycle_inv]
    exact (M.sameCycle_subdivide_edgeRev_mul_rot_zero k hk x.1 x.2).symm
  right_inv := Quotient.ind fun _ ↦ rfl

/-- Action of `subdivideFaceEquiv` on face quotients of subdivided darts. -/
@[simp, grind =] theorem subdivideFaceEquiv_faceOf (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e)
    (x : (M.subdivide k hk).D) :
    M.subdivideFaceEquiv k hk ((M.subdivide k hk).faceOf x) = M.faceOf x.1 := (rfl)

/-- Edge subdivision preserves the number of faces. -/
theorem faceCount_subdivide (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) :
    (M.subdivide k hk).faceCount = M.faceCount := Fintype.card_congr (M.subdivideFaceEquiv k hk)

/-- The face degree of a subdivided face equals `∑ d ∈ face f, k (M.edgeOf d)`. -/
theorem faceDegree_subdivide (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) (f : M.Face) :
    (M.subdivide k hk).faceDegree ((M.subdivideFaceEquiv k hk).symm f) =
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f), k (M.edgeOf d) := by
  rw [(M.subdivide k hk).faceDegree_def, ← Fintype.card_subtype]
  have hEq : {x : (M.subdivide k hk).D //
        (M.subdivide k hk).faceOf x = (M.subdivideFaceEquiv k hk).symm f} ≃
      (d : {d : M.D // M.faceOf d = f}) × Fin (k (M.edgeOf d.1)) :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x.1, by simpa using congrArg (M.subdivideFaceEquiv k hk) hx⟩, x.2⟩,
     fun ⟨⟨d, hd⟩, j⟩ ↦ ⟨M.subMk k hk d j, (M.subdivideFaceEquiv k hk).injective <| by
        rw [subdivideFaceEquiv_faceOf, Equiv.apply_symm_apply]; exact hd⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr hEq, Fintype.card_sigma]; simp only [Fintype.card_fin]
  exact (Finset.sum_subtype (Finset.univ.filter fun d : M.D ↦ M.faceOf d = f)
    (fun _ ↦ by simp) (fun d ↦ k (M.edgeOf d))).symm

/-- Vertex count of an edge subdivision: each edge `e` contributes `k e - 1` degree-`2` vertices. -/
theorem vertexCount_subdivide (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) :
    (M.subdivide k hk).vertexCount = M.vertexCount + ∑ e : M.Edge, (k e - 1) := by
  let IntDart := {x : (M.subdivide k hk).D // 0 < x.2.1}
  let splitEquiv : (M.subdivide k hk).D ≃ M.D ⊕ IntDart :=
    ⟨fun x ↦ if hx : x.2.1 = 0 then .inl x.1 else .inr ⟨x, Nat.pos_of_ne_zero hx⟩,
     Sum.elim (M.subMk0 k hk) Subtype.val,
     fun x ↦ by
       dsimp only; split_ifs with hj
       · exact M.subMk_ext rfl hj.symm
       · rfl,
     by rintro (d | ⟨x, hx⟩)
        · exact dite_eq_left rfl
        · exact dite_eq_right (Nat.ne_of_gt hx)⟩
  let intFn : IntDart → IntDart := fun ⟨x, hx⟩ ↦
    ⟨M.subMk k hk (M.edgeRev x.1) ⟨k (M.edgeOf (M.edgeRev x.1)) - x.2.1, by
      have h1 : 0 < x.2.1 := hx; have h2 := x.2.2; rw [M.edgeOf_edgeRev]; omega⟩,
      by change 0 < k (M.edgeOf (M.edgeRev x.1)) - x.2.1
         have h2 := x.2.2; rw [M.edgeOf_edgeRev]; omega⟩
  have hint : Function.Involutive intFn := fun ⟨x, _⟩ ↦
    Subtype.ext <| M.subMk_ext (M.edgeRev_apply_apply x.1) <| by
      change k (M.edgeOf (M.edgeRev (M.edgeRev x.1))) -
        (k (M.edgeOf (M.edgeRev x.1)) - x.2.1) = x.2.1
      have := x.2.2; rw [M.edgeOf_edgeRev, M.edgeOf_edgeRev]; omega
  let intRot : Equiv.Perm IntDart := ⟨intFn, intFn, hint, hint⟩
  have hconj : splitEquiv.permCongr (M.subdivide k hk).rot = Equiv.Perm.sumCongr M.rot intRot := by
    ext z; rcases z with d | ⟨⟨d, j⟩, hj⟩
    · change splitEquiv ((M.subdivide k hk).rot (M.subMk0 k hk d)) = .inl (M.rot d)
      rw [M.subdivide_rot_zero]; rfl
    · have hne' : k (M.edgeOf (M.edgeRev d)) - j.1 ≠ 0 := by
        have := j.2; rw [M.edgeOf_edgeRev]; omega
      change splitEquiv ((M.subdivide k hk).rot (M.subMk k hk d j)) = .inr (intFn ⟨⟨d, j⟩, hj⟩)
      rw [M.subdivide_rot_of_pos k hk d j hj]; exact dite_eq_right hne'
  have hpm : IsPerfectMatching intRot := by
    rw [isPerfectMatching_iff]
    exact ⟨hint, fun x hx ↦ M.edgeRev_ne x.1.1 (congrArg (fun y : IntDart ↦ y.1.1) hx)⟩
  have horb : (M.subdivide k hk).vertexCount = M.vertexCount + orbitCount intRot := by
    rw [(M.subdivide k hk).vertexCount_eq_orbitCount, M.vertexCount_eq_orbitCount,
      orbitCount_def, orbitCount_def, orbitCount_def, ← Nat.card_sum]
    refine Nat.card_congr <| (Quotient.congr splitEquiv fun x y ↦ ?_).trans
      (Equiv.Perm.sameCycleQuotientSumCongrEquiv M.rot intRot)
    rw [← hconj]; exact (Equiv.Perm.sameCycle_permCongr (M.subdivide k hk).rot splitEquiv).symm
  have hcard_int : Fintype.card IntDart = 2 * ∑ e : M.Edge, (k e - 1) := by
    have h1 := Fintype.card_congr splitEquiv; rw [Fintype.card_sum] at h1
    have h2 := (M.subdivide k hk).two_mul_edgeCount; rw [M.edgeCount_subdivide k hk] at h2
    have hD := M.two_mul_edgeCount.symm
    have hsum : ∑ e : M.Edge, (k e - 1) + M.edgeCount = ∑ e : M.Edge, k e := by
      rw [show M.edgeCount = ∑ _ : M.Edge, 1 by simp [M.edgeCount_def], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ Nat.sub_add_cancel (hk e)
    omega
  have h2orb : 2 * orbitCount intRot = Fintype.card IntDart := by
    simpa [Nat.card_eq_fintype_card] using hpm.two_mul_orbitCount
  omega

/-- Edge subdivision preserves the Euler characteristic. -/
theorem eulerChar_subdivide (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) :
    (M.subdivide k hk).eulerChar = M.eulerChar := by
  have hsum : ∑ e : M.Edge, (k e - 1) + M.edgeCount = ∑ e : M.Edge, k e := by
    rw [show M.edgeCount = ∑ _ : M.Edge, 1 by simp [M.edgeCount_def], ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ Nat.sub_add_cancel (hk e)
  rw [(M.subdivide k hk).eulerChar_def, M.eulerChar_def, M.vertexCount_subdivide k hk,
    M.edgeCount_subdivide k hk, M.faceCount_subdivide k hk]; omega

/-- Edge subdivision preserves the combinatorial genus. -/
theorem genus_subdivide (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) :
    (M.subdivide k hk).genus = M.genus := by
  rw [(M.subdivide k hk).genus_def, M.genus_def, M.eulerChar_subdivide k hk]

/-- Edge subdivision preserves connectedness. -/
theorem isConnected_subdivide_iff (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) :
    (M.subdivide k hk).IsConnected ↔ M.IsConnected := by
  rw [(M.subdivide k hk).isConnected_iff, M.isConnected_iff]
  refine and_congr ⟨fun ⟨x⟩ ↦ ⟨x.1⟩, fun ⟨d⟩ ↦ ⟨M.subMk0 k hk d⟩⟩
    ⟨fun hpre ↦ ⟨fun d₁ d₂ ↦ ?_⟩, fun hpre ↦ ⟨fun x y ↦ ?_⟩⟩
  · let π : (M.subdivide k hk).D → MulAction.orbitRel.Quotient M.monodromyGroup M.D :=
      fun x ↦ Quotient.mk (MulAction.orbitRel _ _) x.1
    obtain ⟨g, hg⟩ := hpre.exists_smul_eq (M.subMk0 k hk d₁) (M.subMk0 k hk d₂)
    have hmem : (g : Equiv.Perm (M.subdivide k hk).D) ∈
        Subgroup.closure {(M.subdivide k hk).rot, (M.subdivide k hk).edgeRev} := by
      rw [← (M.subdivide k hk).monodromyGroup_def]; exact g.2
    have heq := apply_mem_closure_eq π (by
      rintro τ (rfl | rfl) ⟨d, j⟩
      · by_cases hj : j.1 = 0
        · have h0 : (⟨d, j⟩ : (M.subdivide k hk).D) = M.subMk0 k hk d := M.subMk_ext rfl hj
          rw [show (⟨d, j⟩ : M.SubdividedDart k) = M.subMk0 k hk d from h0, M.subdivide_rot_zero]
          exact Quotient.sound (MulAction.mem_orbit_iff.mpr
            ⟨⟨M.rot, M.rot_mem_monodromyGroup⟩, rfl⟩)
        · change π ((M.subdivide k hk).rot (M.subMk k hk d j)) = π (M.subMk k hk d j)
          rw [M.subdivide_rot_of_pos k hk d j (Nat.pos_of_ne_zero hj)]
          exact Quotient.sound (MulAction.mem_orbit_iff.mpr
            ⟨⟨M.edgeRev, M.edgeRev_mem_monodromyGroup⟩, rfl⟩)
      · exact Quotient.sound (MulAction.mem_orbit_iff.mpr
          ⟨⟨M.edgeRev, M.edgeRev_mem_monodromyGroup⟩, rfl⟩)) hmem (M.subMk0 k hk d₁)
    have hq : π (M.subMk0 k hk d₂) = π (M.subMk0 k hk d₁) := by
      rw [← show g.1 (M.subMk0 k hk d₁) = M.subMk0 k hk d₂ from hg, heq]
    obtain ⟨m, hm⟩ := Quotient.exact hq; exact ⟨m, hm⟩
  · let H := (M.subdivide k hk).monodromyGroup
    let Q := MulAction.orbitRel.Quotient H (M.subdivide k hk).D
    have hstep : (M.subdivide k hk).edgeRev * (M.subdivide k hk).rot ∈ H :=
      mul_mem (M.subdivide k hk).edgeRev_mem_monodromyGroup
        (M.subdivide k hk).rot_mem_monodromyGroup
    have hto0 : ∀ z : (M.subdivide k hk).D,
        (Quotient.mk (MulAction.orbitRel H _) z : Q) =
          Quotient.mk (MulAction.orbitRel H _) (M.subMk0 k hk z.1) := fun ⟨d, j⟩ ↦ by
      obtain ⟨n, hn⟩ := M.sameCycle_subdivide_edgeRev_mul_rot_zero k hk d j
      exact (Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨⟨_, zpow_mem hstep n⟩, hn⟩)).symm
    obtain ⟨g, hg⟩ := hpre.exists_smul_eq x.1 y.1
    have hmem : (g : Equiv.Perm M.D) ∈ Subgroup.closure {M.rot, M.edgeRev} := by
      rw [← M.monodromyGroup_def]; exact g.2
    have hgen := apply_mem_closure_eq
      (fun d : M.D ↦ (Quotient.mk (MulAction.orbitRel H _) (M.subMk0 k hk d) : Q)) (by
      rintro τ (rfl | rfl) d
      · exact Quotient.sound (MulAction.mem_orbit_iff.mpr
          ⟨⟨(M.subdivide k hk).rot, (M.subdivide k hk).rot_mem_monodromyGroup⟩,
            M.subdivide_rot_zero k hk d⟩)
      · exact (hto0 ((M.subdivide k hk).edgeRev (M.subMk0 k hk d))).symm.trans <|
          Quotient.sound (MulAction.mem_orbit_iff.mpr
            ⟨⟨(M.subdivide k hk).edgeRev, (M.subdivide k hk).edgeRev_mem_monodromyGroup⟩, rfl⟩))
      hmem x.1
    have hyx : (Quotient.mk (MulAction.orbitRel H _) y : Q) =
        Quotient.mk (MulAction.orbitRel H _) x := by
      rw [hto0 y, hto0 x, ← show g.1 x.1 = y.1 from hg, hgen]
    obtain ⟨m, hm⟩ := Quotient.exact hyx; exact ⟨m, hm⟩

/-- Functorial lift of `φ : M.Iso N` to edge subdivisions with `k₂ (φ.edgeEquiv e) = k₁ e`. -/
def Iso.liftSubdivide {M N : RibbonGraph.{u}} (φ : M.Iso N)
    {k₁ : M.Edge → ℕ} (hk₁ : ∀ e, 0 < k₁ e)
    {k₂ : N.Edge → ℕ} (hk₂ : ∀ e, 0 < k₂ e)
    (hk : ∀ e, k₂ (φ.edgeEquiv e) = k₁ e) :
    (M.subdivide k₁ hk₁).Iso (N.subdivide k₂ hk₂) := by
  have hke : ∀ d : M.D, k₂ (N.edgeOf (φ.dart d)) = k₁ (M.edgeOf d) := fun d ↦ by
    rw [← φ.edgeEquiv_edgeOf, hk]
  refine
    { dart := ⟨fun ⟨d, j⟩ ↦ N.subMk k₂ hk₂ (φ.dart d) (j.cast (hke d).symm),
        fun ⟨d, j⟩ ↦ M.subMk k₁ hk₁ (φ.dart.symm d) (j.cast (by
          have h := hke (φ.dart.symm d); rw [φ.dart.apply_symm_apply] at h; exact h)),
        fun ⟨d, _⟩ ↦ M.subMk_ext (φ.dart.symm_apply_apply d) rfl,
        fun ⟨d, _⟩ ↦ N.subMk_ext (φ.dart.apply_symm_apply d) rfl⟩
      map_rot := fun ⟨d, j⟩ ↦ ?_, map_edgeRev := fun ⟨d, j⟩ ↦ ?_ }
  · by_cases hj : j.1 = 0
    · have h0 : (⟨d, j⟩ : (M.subdivide k₁ hk₁).D) = M.subMk0 k₁ hk₁ d := M.subMk_ext rfl hj
      have h0' : N.subMk k₂ hk₂ (φ.dart d) (j.cast (hke d).symm) = N.subMk0 k₂ hk₂ (φ.dart d) :=
        N.subMk_ext rfl hj
      refine N.subMk_ext ?_ ?_
      · change φ.dart ((M.subdivide k₁ hk₁).rot ⟨d, j⟩).1 =
          ((N.subdivide k₂ hk₂).rot (N.subMk k₂ hk₂ (φ.dart d) (j.cast (hke d).symm))).1
        rw [h0, h0', M.subdivide_rot_zero, N.subdivide_rot_zero]; exact φ.map_rot d
      · change ((M.subdivide k₁ hk₁).rot ⟨d, j⟩).2.1 =
          ((N.subdivide k₂ hk₂).rot (N.subMk k₂ hk₂ (φ.dart d) (j.cast (hke d).symm))).2.1
        rw [h0, h0', M.subdivide_rot_zero, N.subdivide_rot_zero]; rfl
    · have hpos : 0 < j.1 := Nat.pos_of_ne_zero hj
      refine N.subMk_ext ?_ ?_
      · change φ.dart ((M.subdivide k₁ hk₁).rot (M.subMk k₁ hk₁ d j)).1 =
          ((N.subdivide k₂ hk₂).rot (N.subMk k₂ hk₂ (φ.dart d) (j.cast (hke d).symm))).1
        rw [M.subdivide_rot_of_pos k₁ hk₁ d j hpos,
          N.subdivide_rot_of_pos k₂ hk₂ (φ.dart d) (j.cast (hke d).symm) hpos]
        exact φ.map_edgeRev d
      · change ((M.subdivide k₁ hk₁).rot (M.subMk k₁ hk₁ d j)).2.1 =
          ((N.subdivide k₂ hk₂).rot (N.subMk k₂ hk₂ (φ.dart d) (j.cast (hke d).symm))).2.1
        rw [M.subdivide_rot_of_pos k₁ hk₁ d j hpos,
          N.subdivide_rot_of_pos k₂ hk₂ (φ.dart d) (j.cast (hke d).symm) hpos]
        simp [subMk, M.edgeOf_edgeRev, N.edgeOf_edgeRev, hke d]
  · refine N.subMk_ext ?_ ?_
    · change φ.dart ((M.subdivide k₁ hk₁).edgeRev (M.subMk k₁ hk₁ d j)).1 =
        ((N.subdivide k₂ hk₂).edgeRev (N.subMk k₂ hk₂ (φ.dart d) (j.cast (hke d).symm))).1
      rw [M.subdivide_edgeRev_subMk, N.subdivide_edgeRev_subMk]; exact φ.map_edgeRev d
    · change ((M.subdivide k₁ hk₁).edgeRev (M.subMk k₁ hk₁ d j)).2.1 =
        ((N.subdivide k₂ hk₂).edgeRev (N.subMk k₂ hk₂ (φ.dart d) (j.cast (hke d).symm))).2.1
      rw [M.subdivide_edgeRev_subMk, N.subdivide_edgeRev_subMk]; simp [subMk, Fin.val_rev, hke d]

/-- First coordinate of a subdivided dart under `Iso.liftSubdivide`. -/
@[simp, grind =] theorem Iso.liftSubdivide_dart_fst {M N : RibbonGraph.{u}} (φ : M.Iso N)
    {k₁ : M.Edge → ℕ} (hk₁ : ∀ e, 0 < k₁ e)
    {k₂ : N.Edge → ℕ} (hk₂ : ∀ e, 0 < k₂ e)
    (hk : ∀ e, k₂ (φ.edgeEquiv e) = k₁ e) (x : (M.subdivide k₁ hk₁).D) :
    ((φ.liftSubdivide hk₁ hk₂ hk).dart x).1 = φ.dart x.1 := by rcases x with ⟨_, _⟩; rfl

/-- Second coordinate (natural-number value) of a subdivided dart under `Iso.liftSubdivide`. -/
@[simp, grind =] theorem Iso.liftSubdivide_dart_snd_val {M N : RibbonGraph.{u}} (φ : M.Iso N)
    {k₁ : M.Edge → ℕ} (hk₁ : ∀ e, 0 < k₁ e)
    {k₂ : N.Edge → ℕ} (hk₂ : ∀ e, 0 < k₂ e)
    (hk : ∀ e, k₂ (φ.edgeEquiv e) = k₁ e) (x : (M.subdivide k₁ hk₁).D) :
    ((φ.liftSubdivide hk₁ hk₂ hk).dart x).2.1 = x.2.1 := by rcases x with ⟨_, _⟩; rfl

/-- `(M, ℓ)` admits a uniform subdivision `k` when `∀ e, 0 < k e` and `ℓ e = k e * δ` (`δ > 0`). -/
def IsUniformSubdivision (ℓ : M.Edge → ℝ) (k : M.Edge → ℕ) : Prop :=
  (∀ e : M.Edge, 0 < k e) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ e : M.Edge, ℓ e = (k e : ℝ) * δ

/-- Characterization of `RibbonGraph.IsUniformSubdivision`. -/
@[simp, grind =] theorem isUniformSubdivision_iff (ℓ : M.Edge → ℝ) (k : M.Edge → ℕ) :
    M.IsUniformSubdivision ℓ k ↔
      (∀ e : M.Edge, 0 < k e) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ e : M.Edge, ℓ e = (k e : ℝ) * δ := Iff.rfl

private theorem color_edgeRev_eq_not {N : RibbonGraph.{u}} {c : N.Vertex → Bool}
    (hc : ∀ d : N.D, c (N.vertexOf (N.edgeRev d)) ≠ c (N.vertexOf d)) (d : N.D) :
    c (N.vertexOf (N.edgeRev d)) = !c (N.vertexOf d) := by
  have := hc d; cases h1 : c (N.vertexOf (N.edgeRev d)) <;> cases h2 : c (N.vertexOf d) <;> simp_all

private theorem subdivide_rot_zpow_zero (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) (m : ℤ) (d : M.D) :
    ((M.subdivide k hk).rot ^ m) (M.subMk0 k hk d) = M.subMk0 k hk ((M.rot ^ m) d) := by
  induction m generalizing d with
  | zero => rfl
  | succ _ ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, M.subdivide_rot_zero, ih (M.rot d), zpow_add_one,
      Equiv.Perm.mul_apply]
  | pred _ ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, M.subdivide_rot_inv_zero, ih (M.rot⁻¹ d), zpow_sub_one,
      Equiv.Perm.mul_apply]

/-- Parity characterization of bipartiteness for edge subdivisions. -/
theorem isBipartite_subdivide_iff (k : M.Edge → ℕ) (hk : ∀ e, 0 < k e) :
    PaperLib.RibbonGraph.IsBipartite (M.subdivide k hk) ↔
      ∃ c : M.Vertex → Bool, ∀ d : M.D,
        (c (M.vertexOf (M.edgeRev d)) != c (M.vertexOf d)) = (k (M.edgeOf d) % 2 == 1) := by
  rw [PaperLib.RibbonGraph.isBipartite_iff]
  constructor
  · rintro ⟨c', hc'⟩
    refine ⟨Quotient.lift (fun d : M.D ↦ c' ((M.subdivide k hk).vertexOf (M.subMk0 k hk d)))
      fun d₁ d₂ hd ↦ ?_, fun d ↦ ?_⟩
    · obtain ⟨n, rfl⟩ := hd
      exact congrArg c' (Quotient.sound ⟨n, M.subdivide_rot_zpow_zero k hk n d₁⟩)
    · have hwalk : ∀ (m : ℕ) (hm : m < k (M.edgeOf d)),
          c' ((M.subdivide k hk).vertexOf (M.subMk k hk d ⟨m, hm⟩)) =
            xor (c' ((M.subdivide k hk).vertexOf (M.subMk0 k hk d))) (m % 2 == 1) := by
        intro m; induction m with
        | zero => intro _; simp [subMk0]
        | succ n ih =>
          intro hlt; have hn : n < k (M.edgeOf d) := by omega
          have hrot : (M.subdivide k hk).rot (M.subMk k hk d ⟨n + 1, hlt⟩) =
              (M.subdivide k hk).edgeRev (M.subMk k hk d ⟨n, hn⟩) := by
            rw [M.subdivide_rot_of_pos k hk d ⟨n + 1, hlt⟩ (Nat.succ_pos n),
              M.subdivide_edgeRev_subMk]
            exact M.subMk_ext rfl (by simp [subMk, Fin.val_rev, M.edgeOf_edgeRev])
          rw [← (M.subdivide k hk).vertexOf_rot (M.subMk k hk d ⟨n + 1, hlt⟩), hrot,
            color_edgeRev_eq_not hc' (M.subMk k hk d ⟨n, hn⟩), ih hn]
          have hpar : ((n + 1) % 2 == 1) = !(n % 2 == 1) := by
            rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2 <;> simp [Nat.add_mod, hn2]
          rw [hpar]
          cases c' ((M.subdivide k hk).vertexOf (M.subMk0 k hk d)) <;>
            cases (n % 2 == 1) <;> decide
      have hk1 : k (M.edgeOf d) - 1 < k (M.edgeOf d) := by have := hk (M.edgeOf d); omega
      have hlast : (M.subdivide k hk).edgeRev (M.subMk k hk d ⟨k (M.edgeOf d) - 1, hk1⟩) =
          M.subMk0 k hk (M.edgeRev d) := by
        rw [M.subdivide_edgeRev_subMk]
        exact M.subMk_ext rfl (by simp [subMk0, subMk, Fin.val_rev]; omega)
      have hcr := color_edgeRev_eq_not hc' (M.subMk k hk d ⟨k (M.edgeOf d) - 1, hk1⟩)
      rw [hlast] at hcr
      change (c' ((M.subdivide k hk).vertexOf (M.subMk0 k hk (M.edgeRev d))) !=
        c' ((M.subdivide k hk).vertexOf (M.subMk0 k hk d))) = (k (M.edgeOf d) % 2 == 1)
      rw [hcr, hwalk (k (M.edgeOf d) - 1) hk1, mod_two_sub_eq_one (hk (M.edgeOf d))]
      cases c' ((M.subdivide k hk).vertexOf (M.subMk0 k hk d)) <;>
        cases (k (M.edgeOf d) % 2 == 1) <;> decide
  · rintro ⟨c, hc⟩
    let col : (M.subdivide k hk).D → Bool := fun x ↦ xor (c (M.vertexOf x.1)) (x.2.1 % 2 == 1)
    have hrot_inv : ∀ x : (M.subdivide k hk).D, col ((M.subdivide k hk).rot x) = col x := by
      rintro ⟨d, j⟩
      by_cases hj : j.1 = 0
      · have h0 : (⟨d, j⟩ : (M.subdivide k hk).D) = M.subMk0 k hk d := M.subMk_ext rfl hj
        change col ((M.subdivide k hk).rot (M.subMk k hk d j)) = col (M.subMk k hk d j)
        rw [show M.subMk k hk d j = M.subMk0 k hk d from h0, M.subdivide_rot_zero]
        simp [col, subMk0, subMk, M.vertexOf_rot]
      · change col ((M.subdivide k hk).rot (M.subMk k hk d j)) = col (M.subMk k hk d j)
        rw [M.subdivide_rot_of_pos k hk d j (Nat.pos_of_ne_zero hj)]; dsimp only [col, subMk]
        have hcd := hc d; rw [M.edgeOf_edgeRev, mod_two_sub_eq_one (Nat.le_of_lt j.2)]
        generalize c (M.vertexOf (M.edgeRev d)) = a at hcd ⊢
        generalize c (M.vertexOf d) = b at hcd ⊢
        generalize (k (M.edgeOf d) % 2 == 1) = p at hcd ⊢; generalize (j.1 % 2 == 1) = q
        cases a <;> cases b <;> cases p <;> cases q <;> simp_all
    refine ⟨Quotient.lift col fun x y hxy ↦ ?_, fun ⟨d, j⟩ ↦ ?_⟩
    · obtain ⟨n, rfl⟩ := hxy
      exact (apply_zpow_eq_of_step (M.subdivide k hk).rot col hrot_inv n x).symm
    · change col ((M.subdivide k hk).edgeRev (M.subMk k hk d j)) ≠ col (M.subMk k hk d j)
      rw [M.subdivide_edgeRev_subMk]; dsimp only [col, subMk]
      have hcd := hc d
      have hval : (j.rev.cast (congrArg k (M.edgeOf_edgeRev d).symm)).1 =
          k (M.edgeOf d) - (j.1 + 1) := by simp [Fin.val_rev]
      rw [hval, mod_two_sub_eq_one j.2]
      have hpar : ((j.1 + 1) % 2 == 1) = !(j.1 % 2 == 1) := by
        rcases Nat.mod_two_eq_zero_or_one j.1 with hj2 | hj2 <;> simp [Nat.add_mod, hj2]
      rw [hpar]
      generalize c (M.vertexOf (M.edgeRev d)) = a at hcd ⊢
      generalize c (M.vertexOf d) = b at hcd ⊢
      generalize (k (M.edgeOf d) % 2 == 1) = p at hcd ⊢; generalize (j.1 % 2 == 1) = q
      cases a <;> cases b <;> cases p <;> cases q <;> simp_all

end Subdivide

end PaperLib.RibbonGraph
