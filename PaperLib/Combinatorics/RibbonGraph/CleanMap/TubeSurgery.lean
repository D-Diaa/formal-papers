module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.SurfaceBridge

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
import Mathlib.Tactic.FinCases

/-!
# Handle Addition (Tube Surgery) on Ribbon Graphs

Constructs handle addition via a six-triangle prism tube (`PaperLib.RibbonGraph.tubeSurgery`)
joining two distinct triangular faces `M.faceOf a₀` and `M.faceOf b₀` of a ribbon graph `M`,
proving permutation transition laws (`facePerm`, `edgeRev`, `rot`), triangulation preservation,
face and edge count formulas (`+4` faces, `+6` edges), connectivity preservation, genus increase
`+1`, exact vertex degrees (`+2` at the six glued vertices), and wall-face vertex disjointness for
iterating tube surgery.

## Main declarations

* `PaperLib.RibbonGraph.tubeSurgery`: six-triangle prism tube surgery between two distinct
  triangles.
* `PaperLib.RibbonGraph.facePerm_tubeSurgery_inl_ne`,
  `PaperLib.RibbonGraph.facePerm_pow_tubeSurgery_inl_ne`,
  `PaperLib.RibbonGraph.facePerm_tubeSurgery_a`, `PaperLib.RibbonGraph.facePerm_tubeSurgery_b`,
  `PaperLib.RibbonGraph.facePerm_tubeSurgery_inr`, `PaperLib.RibbonGraph.edgeRev_tubeSurgery_inl`,
  `PaperLib.RibbonGraph.edgeRev_tubeSurgery_inr`, `PaperLib.RibbonGraph.rot_tubeSurgery_inl_ne`,
  `PaperLib.RibbonGraph.rot_tubeSurgery_a`, `PaperLib.RibbonGraph.rot_tubeSurgery_b`,
  `PaperLib.RibbonGraph.rot_tubeSurgery_inr`, `PaperLib.RibbonGraph.exists_pow_rot_tubeSurgery_inl`:
  permutation transition laws on `tubeSurgery`.
* `PaperLib.RibbonGraph.isTriangulation_tubeSurgery`, `PaperLib.RibbonGraph.faceCount_tubeSurgery`,
  `PaperLib.RibbonGraph.edgeCount_tubeSurgery`, `PaperLib.RibbonGraph.isConnected_tubeSurgery`,
  `PaperLib.RibbonGraph.vertexCount_and_degrees_tubeSurgery`,
  `PaperLib.RibbonGraph.tubeSurgery_wallFaces_disjoint`: topological invariants, vertex degrees,
  and wall-face disjointness under `tubeSurgery`.
-/

public section

universe u

namespace PaperLib.RibbonGraph
open TauCeti

open RibbonGraphTriangulation

/-! ### Private permutation, orbit, and triangle helpers -/

section Helpers

variable (M : RibbonGraph.{u})

private theorem rot_eq_edgeRev_mul_facePerm_inv : M.rot = M.edgeRev * M.facePerm⁻¹ := by
  rw [M.facePerm_def, inv_inv, ← mul_assoc, M.edgeRev_mul_self, one_mul]

private theorem rot_apply_eq (d : M.D) : M.rot d = M.edgeRev (M.facePerm⁻¹ d) := by
  rw [M.rot_eq_edgeRev_mul_facePerm_inv, Equiv.Perm.mul_apply]

private theorem rot_facePerm (d : M.D) : M.rot (M.facePerm d) = M.edgeRev d := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]; simp

private theorem perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  (Equiv.Perm.mul_apply σ σ⁻¹ x).symm.trans (by simp)

private theorem perm_inv_eq_of_eq {α : Type*} (σ : Equiv.Perm α) {x y : α} (h : σ y = x) :
    σ⁻¹ x = y := σ.injective (by rw [perm_apply_inv, h])

private theorem faceOf_facePerm_inv (d : M.D) : M.faceOf (M.facePerm⁻¹ d) = M.faceOf d := by
  simpa using (M.faceOf_facePerm (M.facePerm⁻¹ d)).symm

private theorem faceOf_pow_facePerm (k : ℕ) (d : M.D) :
    M.faceOf ((M.facePerm ^ k) d) = M.faceOf d := (M.faceOf_eq_faceOf_iff.mpr ⟨k, rfl⟩).symm

private theorem facePerm_pow_faceDegree (d : M.D) :
    (M.facePerm ^ M.faceDegree (M.faceOf d)) d = d := by
  rw [Equiv.Perm.coe_pow, M.faceDegree_faceOf_eq_minimalPeriod]
  exact Function.iterate_minimalPeriod

private theorem sameCycle_iff_exists_nat_pow {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (x y : α) : σ.SameCycle x y ↔ ∃ k : ℕ, (σ ^ k) x = y := by
  have _ := Fintype.ofFinite α; refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k, hk⟩⟩
  have hpos : 0 < orderOf σ := orderOf_pos σ
  refine ⟨(n % (orderOf σ : ℤ)).toNat, ?_⟩
  rw [← hn, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by positivity))]
  conv_rhs => rw [← Int.emod_add_mul_ediv n (orderOf σ : ℤ), zpow_add, zpow_mul,
    zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]

private theorem exists_pow_facePerm {a b : M.D} (h : M.faceOf a = M.faceOf b) :
    ∃ k : ℕ, (M.facePerm ^ k) a = b :=
  (sameCycle_iff_exists_nat_pow M.facePerm a b).mp (M.faceOf_eq_faceOf_iff.mp h)

private theorem exists_pow_rot {a b : M.D} (h : M.vertexOf a = M.vertexOf b) :
    ∃ k : ℕ, (M.rot ^ k) a = b :=
  (sameCycle_iff_exists_nat_pow M.rot a b).mp (M.vertexOf_eq_vertexOf_iff.mp h)

private theorem perm_sameCycle_invariant {α β : Type*} [Finite α] (σ : Equiv.Perm α)
    (f : α → β) (hstep : ∀ x, f (σ x) = f x) {x y : α} (hsc : σ.SameCycle x y) : f x = f y := by
  obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_pow σ x y).mp hsc; clear hsc
  induction k with | zero => rfl | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]

private noncomputable def faceEquivOf (N : RibbonGraph.{u}) {β : Type*} (f : N.D → β)
    (hstep : ∀ d, f (N.facePerm d) = f d)
    (hinj : ∀ d₁ d₂, f d₁ = f d₂ → N.facePerm.SameCycle d₁ d₂)
    (hsurj : Function.Surjective f) : N.Face ≃ β :=
  Equiv.ofBijective (Quotient.lift f fun _ _ ↦ perm_sameCycle_invariant N.facePerm f hstep)
    ⟨fun q₁ q₂ hEq ↦ by
      obtain ⟨d₁, rfl⟩ := N.faceOf_surjective q₁; obtain ⟨d₂, rfl⟩ := N.faceOf_surjective q₂
      exact N.faceOf_eq_faceOf_iff.mpr (hinj d₁ d₂ hEq),
     fun b ↦ by obtain ⟨d, rfl⟩ := hsurj b; exact ⟨N.faceOf d, rfl⟩⟩

private noncomputable def vertexEquivOf (N : RibbonGraph.{u}) {β : Type*} (f : N.D → β)
    (hstep : ∀ d, f (N.rot d) = f d) (hinj : ∀ d₁ d₂, f d₁ = f d₂ → N.rot.SameCycle d₁ d₂)
    (hsurj : Function.Surjective f) : N.Vertex ≃ β :=
  Equiv.ofBijective (Quotient.lift f fun _ _ ↦ perm_sameCycle_invariant N.rot f hstep)
    ⟨fun q₁ q₂ hEq ↦ by
      obtain ⟨d₁, rfl⟩ := N.vertexOf_surjective q₁; obtain ⟨d₂, rfl⟩ := N.vertexOf_surjective q₂
      exact N.vertexOf_eq_vertexOf_iff.mpr (hinj d₁ d₂ hEq),
     fun b ↦ by obtain ⟨d, rfl⟩ := hsurj b; exact ⟨N.vertexOf d, rfl⟩⟩

private theorem pow_mod_of_pow_eq {α : Type*} (σ : Equiv.Perm α) {L : ℕ} {x : α}
    (hL : (σ ^ L) x = x) (k : ℕ) : (σ ^ (k % L)) x = (σ ^ k) x := by
  have hdiv (q : ℕ) : (σ ^ (L * q)) x = x := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hL, ih]
  conv_rhs => rw [← Nat.mod_add_div k L, pow_add, Equiv.Perm.mul_apply, hdiv (k / L)]

private theorem pow_inj_lt_minimalPeriod {α : Type*} (σ : Equiv.Perm α) (x : α) {p q : ℕ}
    (hp : p < Function.minimalPeriod σ x) (hq : q < Function.minimalPeriod σ x)
    (heq : (σ ^ p) x = (σ ^ q) x) : p = q := by
  have hlt {a b : ℕ} (hab : a < b) (hb : b < Function.minimalPeriod σ x) :
      (σ ^ a) x ≠ (σ ^ b) x := fun h ↦ by
    have hfix : Function.IsPeriodicPt σ (b - a) x := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
      exact (σ ^ a).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add,
        show a + (b - a) = b by omega, h])
    have := hfix.minimalPeriod_le (by omega); omega
  rcases lt_trichotomy p q with h | h | h
  exacts [absurd heq (hlt h hq), h, absurd heq.symm (hlt h hp)]

private theorem faceDegree_eq_of_pow_iff {N M₁ : RibbonGraph.{u}} (x : N.D) (y : M₁.D)
    (h : ∀ k : ℕ, (N.facePerm ^ k) x = x ↔ (M₁.facePerm ^ k) y = y) :
    N.faceDegree (N.faceOf x) = M₁.faceDegree (M₁.faceOf y) := by
  rw [N.faceDegree_faceOf_eq_minimalPeriod, M₁.faceDegree_faceOf_eq_minimalPeriod,
    Function.minimalPeriod_eq_minimalPeriod_iff]
  simpa [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] using h

private theorem minimalPeriod_eq_three_of_cycle {N : RibbonGraph.{u}} {x y z : N.D}
    (hxy : x ≠ y) (hxz : x ≠ z) (h1 : N.facePerm x = y) (h2 : N.facePerm y = z)
    (h3 : N.facePerm z = x) : N.faceDegree (N.faceOf x) = 3 := by
  rw [N.faceDegree_faceOf_eq_minimalPeriod]
  have hle := (show Function.IsPeriodicPt N.facePerm 3 x by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, h1, h2, h3]).minimalPeriod_le (by omega)
  have hpos := (N.faceDegree_faceOf_eq_minimalPeriod x) ▸ N.faceDegree_pos (N.faceOf x)
  have hit := Function.iterate_minimalPeriod (f := N.facePerm) (x := x)
  by_contra hne
  have hm : Function.minimalPeriod N.facePerm x = 1 ∨
      Function.minimalPeriod N.facePerm x = 2 := by omega
  rcases hm with h | h <;> rw [h] at hit
  · exact hxy (h1.symm.trans hit).symm
  · exact hxz (by simp [h1, h2] at hit; exact hit.symm)

private theorem faceTri_injective {a₀ : M.D} (ha : M.faceDegree (M.faceOf a₀) = 3) :
    Function.Injective (fun i : Fin 3 ↦ (M.facePerm ^ i.1) a₀) := fun i j hij ↦ by
  have hper := (M.faceDegree_faceOf_eq_minimalPeriod a₀).symm.trans ha
  exact Fin.ext (pow_inj_lt_minimalPeriod M.facePerm a₀
    (lt_of_lt_of_eq i.2 hper.symm) (lt_of_lt_of_eq j.2 hper.symm) hij)

private theorem faceTri_ne {a₀ : M.D} (ha : M.faceDegree (M.faceOf a₀) = 3) :
    a₀ ≠ M.facePerm a₀ ∧ a₀ ≠ M.facePerm (M.facePerm a₀) ∧
      M.facePerm a₀ ≠ M.facePerm (M.facePerm a₀) :=
  have hi := M.faceTri_injective ha
  ⟨fun h ↦ absurd (hi (a₁ := 0) (a₂ := 1) (by simpa using h)) (by decide),
   fun h ↦ absurd (hi (a₁ := 0) (a₂ := 2) (by
     simpa [pow_succ', Equiv.Perm.mul_apply] using h)) (by decide),
   fun h ↦ absurd (hi (a₁ := 1) (a₂ := 2) (by
     simpa [pow_succ', Equiv.Perm.mul_apply] using h)) (by decide)⟩

private theorem facePerm_faceTri {a₀ : M.D} (ha : M.faceDegree (M.faceOf a₀) = 3) (i : Fin 3) :
    M.facePerm ((M.facePerm ^ i.1) a₀) = (M.facePerm ^ (i + 1).1) a₀ := by
  have h3 := M.facePerm_pow_faceDegree a₀; rw [ha] at h3
  fin_cases i; exacts [by simp, by simp [pow_succ', Equiv.Perm.mul_apply],
    by simpa [pow_succ', Equiv.Perm.mul_apply] using h3]

private theorem mem_faceTri_iff_exists {a₀ : M.D} (ha : M.faceDegree (M.faceOf a₀) = 3)
    (x : M.D) : M.faceOf x = M.faceOf a₀ ↔ ∃ i : Fin 3, x = (M.facePerm ^ i.1) a₀ := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ M.faceOf_pow_facePerm i.1 a₀⟩
  obtain ⟨k, hk⟩ := M.exists_pow_facePerm h.symm
  exact ⟨⟨k % 3, Nat.mod_lt k (by omega)⟩,
    ((pow_mod_of_pow_eq M.facePerm (ha ▸ M.facePerm_pow_faceDegree a₀) k).trans hk).symm⟩

private theorem mem_faceTri_iff {a₀ : M.D} (ha : M.faceDegree (M.faceOf a₀) = 3) (x : M.D) :
    M.faceOf x = M.faceOf a₀ ↔
      x = a₀ ∨ x = M.facePerm a₀ ∨ x = M.facePerm (M.facePerm a₀) := by
  rw [M.mem_faceTri_iff_exists ha]; refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · fin_cases i <;> simp [pow_succ', Equiv.Perm.mul_apply] at hi <;> simp [hi]
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp [pow_succ', Equiv.Perm.mul_apply]⟩]

private theorem card_filter_sum {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α ⊕ β → γ) (t : γ) :
    (Finset.univ.filter fun d : α ⊕ β ↦ f d = t).card =
      (Finset.univ.filter fun x : α ↦ f (Sum.inl x) = t).card +
        (Finset.univ.filter fun y : β ↦ f (Sum.inr y) = t).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
  exact Fintype.card_congr
    { toFun := fun | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩ | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, hy⟩
      invFun := fun | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩ | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩
      left_inv := fun ⟨d, _⟩ ↦ by cases d <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }

private theorem isConnected_of_reach (N : RibbonGraph.{u}) (d₀ : N.D)
    (hreach : ∀ d : N.D, ∃ g : N.monodromyGroup, g • d₀ = d) : N.IsConnected := by
  rw [N.isConnected_iff]; refine ⟨⟨d₀⟩, ⟨fun u v ↦ ?_⟩⟩
  obtain ⟨gu, hgu⟩ := hreach u; obtain ⟨gv, hgv⟩ := hreach v
  exact ⟨gv * gu⁻¹, by rw [mul_smul, ← hgu, inv_smul_smul, hgv]⟩

private theorem orb_step {N : RibbonGraph.{u}} {d₀ d : N.D} {σ : Equiv.Perm N.D}
    (hσ : σ ∈ N.monodromyGroup) (hd : ∃ g : N.monodromyGroup, g • d₀ = d) :
    ∃ g : N.monodromyGroup, g • d₀ = σ d :=
  let ⟨g, hg⟩ := hd; ⟨⟨_, hσ⟩ * g, by rw [mul_smul, hg]; rfl⟩

private theorem lift_pair (σ₁ σ₂ : Equiv.Perm M.D)
    (hgen : Subgroup.closure {σ₁, σ₂} = M.monodromyGroup) (P : M.D → Prop)
    (h1 : ∀ d, P d → P (σ₁ d)) (h2 : ∀ d, P d → P (σ₂ d))
    (hc : M.IsConnected) (d₀ : M.D) (hd₀ : P d₀) (d : M.D) : P d := by
  have _ := Fintype.ofFinite M.D
  have hinv : ∀ σ ∈ M.monodromyGroup, ∀ x, P x → P (σ x) := fun σ hσ ↦ by
    rw [← hgen] at hσ; induction hσ using Subgroup.closure_induction with
    | mem _ hg => rcases hg with rfl | rfl; exacts [h1, h2]
    | one => exact fun _ h ↦ h
    | mul _ _ _ _ ihf ihg => exact fun x hx ↦ ihf _ (ihg x hx)
    | inv f _ ihf =>
      intro x hx
      have hp (k : ℕ) : P ((f ^ k) x) := by
        induction k with
        | zero => exact hx
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ihf _ ih
      have hord : f⁻¹ = f ^ (orderOf f - 1) := mul_right_cancel (b := f) (by
        rw [inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel (orderOf_pos f), pow_orderOf_eq_one])
      rw [hord]; exact hp _
  obtain ⟨_, htr⟩ := M.isConnected_iff.mp hc
  obtain ⟨⟨σ, hσ⟩, hσd⟩ := htr.exists_smul_eq d₀ d; exact hσd ▸ hinv σ hσ d₀ hd₀

private theorem lift_monodromy (P : M.D → Prop)
    (hrot : ∀ d, P d → P (M.rot d)) (hrev : ∀ d, P d → P (M.edgeRev d)) :
    M.IsConnected → ∀ d₀, P d₀ → ∀ d, P d :=
  M.lift_pair M.rot M.edgeRev M.monodromyGroup_def.symm P hrot hrev

private theorem card_subtype_not_mem_finset {α : Type*} [Fintype α]
    (S : Finset α) [DecidablePred (· ∉ S)] :
    Fintype.card {x : α // x ∉ S} + S.card = Fintype.card α := by
  classical
  rw [Fintype.card_subtype, show Finset.univ.filter (fun x : α ↦ x ∉ S) = Finset.univ \ S from by
    ext x; simp]
  simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)

end Helpers

/-! ### Handle addition / tube surgery (`tubeSurgery`) -/

section TubeSurgery

variable (M : RibbonGraph.{u})

/-- Handle addition (six-triangle prism tube surgery) connecting two distinct triangular faces
`M.faceOf a₀` and `M.faceOf b₀` of `M`. -/
@[expose] def tubeSurgery (a₀ b₀ : M.D) (hne : M.faceOf a₀ ≠ M.faceOf b₀)
    (ha : M.faceDegree (M.faceOf a₀) = 3) (hb : M.faceDegree (M.faceOf b₀) = 3) :
    RibbonGraph.{u} :=
  let fpFun : M.D ⊕ (Fin 4 × Fin 3) → M.D ⊕ (Fin 4 × Fin 3)
    | Sum.inl d =>
      if d = a₀ then Sum.inr (0, 0) else if d = M.facePerm a₀ then Sum.inr (0, 1)
      else if d = M.facePerm (M.facePerm a₀) then Sum.inr (0, 2)
      else if d = b₀ then Sum.inr (2, 0) else if d = M.facePerm b₀ then Sum.inr (2, 1)
      else if d = M.facePerm (M.facePerm b₀) then Sum.inr (2, 2) else Sum.inl (M.facePerm d)
    | Sum.inr (0, i) => Sum.inr (1, i)
    | Sum.inr (1, 0) => Sum.inl a₀ | Sum.inr (1, 1) => Sum.inl (M.facePerm a₀)
    | Sum.inr (1, 2) => Sum.inl (M.facePerm (M.facePerm a₀))
    | Sum.inr (2, j) => Sum.inr (3, j)
    | Sum.inr (3, 0) => Sum.inl b₀ | Sum.inr (3, 1) => Sum.inl (M.facePerm b₀)
    | Sum.inr (3, 2) => Sum.inl (M.facePerm (M.facePerm b₀))
  let fpInv : M.D ⊕ (Fin 4 × Fin 3) → M.D ⊕ (Fin 4 × Fin 3)
    | Sum.inl d =>
      if d = a₀ then Sum.inr (1, 0) else if d = M.facePerm a₀ then Sum.inr (1, 1)
      else if d = M.facePerm (M.facePerm a₀) then Sum.inr (1, 2)
      else if d = b₀ then Sum.inr (3, 0) else if d = M.facePerm b₀ then Sum.inr (3, 1)
      else if d = M.facePerm (M.facePerm b₀) then Sum.inr (3, 2) else Sum.inl (M.facePerm⁻¹ d)
    | Sum.inr (0, 0) => Sum.inl a₀ | Sum.inr (0, 1) => Sum.inl (M.facePerm a₀)
    | Sum.inr (0, 2) => Sum.inl (M.facePerm (M.facePerm a₀))
    | Sum.inr (1, i) => Sum.inr (0, i)
    | Sum.inr (2, 0) => Sum.inl b₀ | Sum.inr (2, 1) => Sum.inl (M.facePerm b₀)
    | Sum.inr (2, 2) => Sum.inl (M.facePerm (M.facePerm b₀))
    | Sum.inr (3, j) => Sum.inr (2, j)
  let revFun : M.D ⊕ (Fin 4 × Fin 3) → M.D ⊕ (Fin 4 × Fin 3)
    | Sum.inl d => Sum.inl (M.edgeRev d)
    | Sum.inr (0, i) => Sum.inr (2, -i - 1) | Sum.inr (1, i) => Sum.inr (3, -i)
    | Sum.inr (2, j) => Sum.inr (0, -j - 1) | Sum.inr (3, j) => Sum.inr (1, -j)
  have hper3 {x : M.D} (hx : M.faceDegree (M.faceOf x) = 3) :
      M.facePerm (M.facePerm (M.facePerm x)) = x ∧ M.facePerm x ≠ x ∧
        M.facePerm (M.facePerm x) ≠ x ∧ M.facePerm (M.facePerm x) ≠ M.facePerm x := by
    have hp := Function.iterate_minimalPeriod (f := M.facePerm) (x := x)
    rw [← M.faceDegree_faceOf_eq_minimalPeriod, hx] at hp
    have h1 : M.facePerm x ≠ x := fun h ↦ by
      have := (show Function.IsPeriodicPt M.facePerm 1 x from h).minimalPeriod_le (by omega)
      rw [← M.faceDegree_faceOf_eq_minimalPeriod, hx] at this; omega
    have h2 : M.facePerm (M.facePerm x) ≠ x := fun h ↦ by
      have := (show Function.IsPeriodicPt M.facePerm 2 x from h).minimalPeriod_le (by omega)
      rw [← M.faceDegree_faceOf_eq_minimalPeriod, hx] at this; omega
    exact ⟨hp, h1, h2, fun h ↦ h1 (M.facePerm.injective h)⟩
  have ⟨ha3, ha01, ha02, ha12⟩ := hper3 ha
  have ⟨hb3, hb01, hb02, hb12⟩ := hper3 hb
  have hba {x y : M.D} (hx : M.faceOf x = M.faceOf a₀) (hy : M.faceOf y = M.faceOf b₀) :
      y ≠ x := fun h ↦ hne (hx ▸ hy ▸ h ▸ rfl)
  have hfa1 := M.faceOf_facePerm a₀; have hfa2 := (M.faceOf_facePerm _).trans hfa1
  have hfb1 := M.faceOf_facePerm b₀; have hfb2 := (M.faceOf_facePerm _).trans hfb1
  have hdisj (x : M.D) (hx : M.faceOf x = M.faceOf a₀) :
      x ≠ b₀ ∧ x ≠ M.facePerm b₀ ∧ x ≠ M.facePerm (M.facePerm b₀) :=
    ⟨(hba hx rfl).symm, (hba hx hfb1).symm, (hba hx hfb2).symm⟩
  have hba0 := hdisj a₀ rfl; have hba1 := hdisj _ hfa1; have hba2 := hdisj _ hfa2
  have hleft : Function.LeftInverse fpInv fpFun := by
    rintro (d | ⟨t, i⟩)
    · dsimp only [fpFun]; split_ifs with c0 c1 c2 c3 c4 c5 <;> try (subst_vars; rfl)
      have hi := M.facePerm.injective; dsimp only [fpInv]; split_ifs with d0 d1 d2 d3 d4 d5
      exacts [absurd (hi (d0.trans ha3.symm)) c2, absurd (hi d1) c0, absurd (hi d2) c1,
        absurd (hi (d3.trans hb3.symm)) c5, absurd (hi d4) c3, absurd (hi d5) c4, by simp]
    · fin_cases t <;> fin_cases i <;> dsimp only [fpFun, fpInv]
      · rfl
      · rfl
      · rfl
      · simp
      · simp [ha01]
      · simp [ha02, ha12]
      · rfl
      · rfl
      · rfl
      · simp [hba0.1.symm, hba1.1.symm, hba2.1.symm]
      · simp [hba0.2.1.symm, hba1.2.1.symm, hba2.2.1.symm, hb01]
      · simp [hba0.2.2.symm, hba1.2.2.symm, hba2.2.2.symm, hb02, hb12]
  have hright : Function.RightInverse fpInv fpFun := by
    rintro (d | ⟨t, i⟩)
    · dsimp only [fpInv]; split_ifs with c0 c1 c2 c3 c4 c5 <;> try (subst_vars; rfl)
      dsimp only [fpFun]; split_ifs with d0 d1 d2 d3 d4 d5
      exacts [absurd (by simpa using congrArg M.facePerm d0) c1,
        absurd (by simpa using congrArg M.facePerm d1) c2,
        absurd (by simpa [ha3] using congrArg M.facePerm d2) c0,
        absurd (by simpa using congrArg M.facePerm d3) c4,
        absurd (by simpa using congrArg M.facePerm d4) c5,
        absurd (by simpa [hb3] using congrArg M.facePerm d5) c3, by simp]
    · fin_cases t <;> fin_cases i <;> dsimp only [fpFun, fpInv]
      · simp
      · simp [ha01]
      · simp [ha02, ha12]
      · rfl
      · rfl
      · rfl
      · simp [hba0.1.symm, hba1.1.symm, hba2.1.symm]
      · simp [hba0.2.1.symm, hba1.2.1.symm, hba2.2.1.symm, hb01]
      · simp [hba0.2.2.symm, hba1.2.2.symm, hba2.2.2.symm, hb02, hb12]
      · rfl
      · rfl
      · rfl
  have hrev_inv : Function.Involutive revFun := by
    rintro (d | ⟨t, i⟩); · simp [revFun, M.edgeRev_apply_apply]
    fin_cases t <;> fin_cases i <;> rfl
  have hrev_pm : IsPerfectMatching ⟨revFun, revFun, fun x ↦ hrev_inv x, fun x ↦ hrev_inv x⟩ :=
    isPerfectMatching_iff.mpr ⟨hrev_inv, fun x h ↦ by
      rcases x with d | ⟨t, i⟩
      exacts [M.edgeRev_ne d (Sum.inl.inj h), by fin_cases t <;> cases h]⟩
  ofFaceEdgeRev (M.D ⊕ (Fin 4 × Fin 3)) ⟨fpFun, fpInv, hleft, hright⟩
    ⟨revFun, revFun, fun x ↦ hrev_inv x, fun x ↦ hrev_inv x⟩ hrev_pm

section TubeAPI

variable {a₀ b₀ : M.D} {hne : M.faceOf a₀ ≠ M.faceOf b₀}
  {ha : M.faceDegree (M.faceOf a₀) = 3} {hb : M.faceDegree (M.faceOf b₀) = 3}

private theorem tube_ne_a_b (hne : M.faceOf a₀ ≠ M.faceOf b₀) (i j : Fin 3) :
    (M.facePerm ^ i.1) a₀ ≠ (M.facePerm ^ j.1) b₀ := fun h ↦
  hne (by rw [← M.faceOf_pow_facePerm i.1 a₀, h, M.faceOf_pow_facePerm])

private theorem facePerm_tubeSurgery_inl_eq (d : M.D) :
    (M.tubeSurgery a₀ b₀ hne ha hb).facePerm (Sum.inl d) =
      if d = a₀ then Sum.inr (0, 0) else if d = M.facePerm a₀ then Sum.inr (0, 1)
      else if d = M.facePerm (M.facePerm a₀) then Sum.inr (0, 2)
      else if d = b₀ then Sum.inr (2, 0) else if d = M.facePerm b₀ then Sum.inr (2, 1)
      else if d = M.facePerm (M.facePerm b₀) then Sum.inr (2, 2)
      else Sum.inl (M.facePerm d) := by
  dsimp only [tubeSurgery]; rw [facePerm_ofFaceEdgeRev]; rfl

/-- Face permutation of `tubeSurgery` on darts outside `faceOf a₀` and `faceOf b₀`. -/
theorem facePerm_tubeSurgery_inl_ne {d : M.D}
    (ha' : M.faceOf d ≠ M.faceOf a₀) (hb' : M.faceOf d ≠ M.faceOf b₀) :
    (M.tubeSurgery a₀ b₀ hne ha hb).facePerm (Sum.inl d) = Sum.inl (M.facePerm d) := by
  have hda := (M.mem_faceTri_iff ha d).not.mp ha'
  have hdb := (M.mem_faceTri_iff hb d).not.mp hb'; push Not at hda hdb
  rw [M.facePerm_tubeSurgery_inl_eq]; split_ifs with c0 c1 c2 c3 c4 c5
  exacts [absurd c0 hda.1, absurd c1 hda.2.1, absurd c2 hda.2.2,
    absurd c3 hdb.1, absurd c4 hdb.2.1, absurd c5 hdb.2.2, rfl]

/-- Iterated face permutation of `tubeSurgery` on darts outside `faceOf a₀` and `faceOf b₀`. -/
theorem facePerm_pow_tubeSurgery_inl_ne (k : ℕ) {d : M.D}
    (ha' : M.faceOf d ≠ M.faceOf a₀) (hb' : M.faceOf d ≠ M.faceOf b₀) :
    ((M.tubeSurgery a₀ b₀ hne ha hb).facePerm ^ k) (Sum.inl d) =
      Sum.inl ((M.facePerm ^ k) d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change (M.tubeSurgery a₀ b₀ hne ha hb).facePerm
      (((M.tubeSurgery a₀ b₀ hne ha hb).facePerm ^ k) (Sum.inl d)) = _
    rw [ih, M.facePerm_tubeSurgery_inl_ne (by rw [M.faceOf_pow_facePerm]; exact ha')
      (by rw [M.faceOf_pow_facePerm]; exact hb'), pow_succ']; rfl

/-- Face permutation of `tubeSurgery` on boundary darts of `faceOf a₀`. -/
theorem facePerm_tubeSurgery_a (i : Fin 3) :
    (M.tubeSurgery a₀ b₀ hne ha hb).facePerm (Sum.inl ((M.facePerm ^ i.1) a₀)) =
      Sum.inr (0, i) := by
  have ⟨h01, h02, h12⟩ := M.faceTri_ne ha; rw [M.facePerm_tubeSurgery_inl_eq]
  fin_cases i <;> dsimp only <;>
    simp only [pow_zero, Equiv.Perm.one_apply, pow_one, pow_two, Equiv.Perm.mul_apply] <;>
    split_ifs <;> first
    | rfl | exact absurd ‹_› h01.symm | exact absurd ‹_› h02.symm | exact absurd ‹_› h12.symm

/-- Face permutation of `tubeSurgery` on boundary darts of `faceOf b₀`. -/
theorem facePerm_tubeSurgery_b (j : Fin 3) :
    (M.tubeSurgery a₀ b₀ hne ha hb).facePerm (Sum.inl ((M.facePerm ^ j.1) b₀)) =
      Sum.inr (2, j) := by
  have ⟨h01, h02, h12⟩ := M.faceTri_ne hb
  have hba (i k : Fin 3) : (M.facePerm ^ k.1) b₀ ≠ (M.facePerm ^ i.1) a₀ :=
    (M.tube_ne_a_b hne i k).symm
  rw [M.facePerm_tubeSurgery_inl_eq]
  match j with
  | 0 => simp [by simpa using hba 0 0, by simpa using hba 1 0,
      by simpa [pow_two, Equiv.Perm.mul_apply] using hba 2 0]; rfl
  | 1 => simp [by simpa using hba 0 1, by simpa using hba 1 1,
      by simpa [pow_two, Equiv.Perm.mul_apply] using hba 2 1, h01.symm]; rfl
  | 2 => simp [pow_two, Equiv.Perm.mul_apply,
      by simpa [pow_two, Equiv.Perm.mul_apply] using hba 0 2,
      by simpa [pow_two, Equiv.Perm.mul_apply] using hba 1 2,
      by simpa [pow_two, Equiv.Perm.mul_apply] using hba 2 2, h02.symm, h12.symm]; rfl

/-- Face permutation of `tubeSurgery` on prism-tube darts. -/
@[simp] theorem facePerm_tubeSurgery_inr (t : Fin 4) (k : Fin 3) :
    (M.tubeSurgery a₀ b₀ hne ha hb).facePerm (Sum.inr (t, k)) = match t with
      | 0 => Sum.inr (1, k) | 1 => Sum.inl ((M.facePerm ^ k.1) a₀)
      | 2 => Sum.inr (3, k) | 3 => Sum.inl ((M.facePerm ^ k.1) b₀) := by
  dsimp only [tubeSurgery]; rw [facePerm_ofFaceEdgeRev]; fin_cases t
  · rfl
  · fin_cases k <;> [rfl; exact congrArg Sum.inl (by simp);
      exact congrArg Sum.inl (by simp [pow_succ', Equiv.Perm.mul_apply])]
  · rfl
  · fin_cases k <;> [rfl; exact congrArg Sum.inl (by simp);
      exact congrArg Sum.inl (by simp [pow_succ', Equiv.Perm.mul_apply])]

/-- Edge reversal of `tubeSurgery` on base darts of `M`. -/
@[simp] theorem edgeRev_tubeSurgery_inl (d : M.D) :
    (M.tubeSurgery a₀ b₀ hne ha hb).edgeRev (Sum.inl d) = Sum.inl (M.edgeRev d) := rfl

/-- Edge reversal of `tubeSurgery` on prism-tube darts. -/
@[simp] theorem edgeRev_tubeSurgery_inr (t : Fin 4) (k : Fin 3) :
    (M.tubeSurgery a₀ b₀ hne ha hb).edgeRev (Sum.inr (t, k)) = match t with
      | 0 => Sum.inr (2, -k - 1) | 1 => Sum.inr (3, -k)
      | 2 => Sum.inr (0, -k - 1) | 3 => Sum.inr (1, -k) := by fin_cases t <;> rfl

/-- Rotation of `tubeSurgery` on darts outside `faceOf a₀` and `faceOf b₀`. -/
theorem rot_tubeSurgery_inl_ne {d : M.D}
    (ha' : M.faceOf d ≠ M.faceOf a₀) (hb' : M.faceOf d ≠ M.faceOf b₀) :
    (M.tubeSurgery a₀ b₀ hne ha hb).rot (Sum.inl d) = Sum.inl (M.rot d) := by
  let N := M.tubeSurgery a₀ b₀ hne ha hb; let inlN (x : M.D) : N.D := Sum.inl x
  have hfp : N.facePerm (inlN (M.facePerm⁻¹ d)) = inlN d := by
    change (M.tubeSurgery a₀ b₀ hne ha hb).facePerm (Sum.inl (M.facePerm⁻¹ d)) = Sum.inl d
    rw [M.facePerm_tubeSurgery_inl_ne (by rwa [M.faceOf_facePerm_inv])
      (by rwa [M.faceOf_facePerm_inv]), perm_apply_inv]
  change N.rot (inlN d) = inlN (M.rot d)
  rw [N.rot_apply_eq, perm_inv_eq_of_eq N.facePerm hfp]
  exact (M.edgeRev_tubeSurgery_inl _).trans (congrArg inlN (M.rot_apply_eq d).symm)

/-- Rotation of `tubeSurgery` on boundary darts of `faceOf a₀`. -/
theorem rot_tubeSurgery_a (i : Fin 3) :
    (M.tubeSurgery a₀ b₀ hne ha hb).rot (Sum.inl ((M.facePerm ^ i.1) a₀)) = Sum.inr (3, -i) := by
  let N := M.tubeSurgery a₀ b₀ hne ha hb
  let inlN (x : M.D) : N.D := Sum.inl x; let inrN (p : Fin 4 × Fin 3) : N.D := Sum.inr p
  change N.rot (inlN ((M.facePerm ^ i.1) a₀)) = inrN (3, -i)
  rw [N.rot_apply_eq, perm_inv_eq_of_eq N.facePerm (M.facePerm_tubeSurgery_inr 1 i)]
  exact M.edgeRev_tubeSurgery_inr 1 i

/-- Rotation of `tubeSurgery` on boundary darts of `faceOf b₀`. -/
theorem rot_tubeSurgery_b (j : Fin 3) :
    (M.tubeSurgery a₀ b₀ hne ha hb).rot (Sum.inl ((M.facePerm ^ j.1) b₀)) = Sum.inr (1, -j) := by
  let N := M.tubeSurgery a₀ b₀ hne ha hb
  let inlN (x : M.D) : N.D := Sum.inl x; let inrN (p : Fin 4 × Fin 3) : N.D := Sum.inr p
  change N.rot (inlN ((M.facePerm ^ j.1) b₀)) = inrN (1, -j)
  rw [N.rot_apply_eq, perm_inv_eq_of_eq N.facePerm (M.facePerm_tubeSurgery_inr 3 j)]
  exact M.edgeRev_tubeSurgery_inr 3 j

/-- Rotation of `tubeSurgery` on prism-tube darts. -/
@[simp] theorem rot_tubeSurgery_inr (t : Fin 4) (k : Fin 3) :
    (M.tubeSurgery a₀ b₀ hne ha hb).rot (Sum.inr (t, k)) = match t with
      | 0 => Sum.inl (M.rot ((M.facePerm ^ (k + 1).1) a₀)) | 1 => Sum.inr (2, -k - 1)
      | 2 => Sum.inl (M.rot ((M.facePerm ^ (k + 1).1) b₀)) | 3 => Sum.inr (0, -k - 1) := by
  let N := M.tubeSurgery a₀ b₀ hne ha hb
  let inlN (x : M.D) : N.D := Sum.inl x; let inrN (p : Fin 4 × Fin 3) : N.D := Sum.inr p
  change N.rot (inrN (t, k)) = _; rw [N.rot_apply_eq]
  match t with
  | 0 =>
    rw [perm_inv_eq_of_eq N.facePerm (M.facePerm_tubeSurgery_a k)]
    change N.edgeRev (inlN ((M.facePerm ^ k.1) a₀)) = inlN _
    rw [M.edgeRev_tubeSurgery_inl]
    exact congrArg inlN (by rw [← M.facePerm_faceTri ha k, M.rot_facePerm])
  | 1 =>
    rw [perm_inv_eq_of_eq N.facePerm (M.facePerm_tubeSurgery_inr 0 k)]
    exact M.edgeRev_tubeSurgery_inr 0 k
  | 2 =>
    rw [perm_inv_eq_of_eq N.facePerm (M.facePerm_tubeSurgery_b k)]
    change N.edgeRev (inlN ((M.facePerm ^ k.1) b₀)) = inlN _
    rw [M.edgeRev_tubeSurgery_inl]
    exact congrArg inlN (by rw [← M.facePerm_faceTri hb k, M.rot_facePerm])
  | 3 =>
    rw [perm_inv_eq_of_eq N.facePerm (M.facePerm_tubeSurgery_inr 2 k)]
    exact M.edgeRev_tubeSurgery_inr 2 k

/-- Every step of `M.rot` on a base dart is realized by a positive power (`1` or `3`) of
`rot` in `M.tubeSurgery a₀ b₀`. -/
theorem exists_pow_rot_tubeSurgery_inl (d : M.D) :
    ∃ k : ℕ, ((M.tubeSurgery a₀ b₀ hne ha hb).rot ^ k) (Sum.inl d) = Sum.inl (M.rot d) := by
  by_cases ha' : M.faceOf d = M.faceOf a₀
  · obtain ⟨i, rfl⟩ := (M.mem_faceTri_iff_exists ha d).mp ha'; refine ⟨3, ?_⟩
    rw [pow_succ', pow_succ', pow_one]
    change (M.tubeSurgery a₀ b₀ hne ha hb).rot ((M.tubeSurgery a₀ b₀ hne ha hb).rot
      ((M.tubeSurgery a₀ b₀ hne ha hb).rot (Sum.inl ((M.facePerm ^ i.1) a₀)))) = _
    rw [M.rot_tubeSurgery_a, M.rot_tubeSurgery_inr, M.rot_tubeSurgery_inr]; dsimp only
    congr 3; fin_cases i <;> rfl
  by_cases hb' : M.faceOf d = M.faceOf b₀
  · obtain ⟨j, rfl⟩ := (M.mem_faceTri_iff_exists hb d).mp hb'; refine ⟨3, ?_⟩
    rw [pow_succ', pow_succ', pow_one]
    change (M.tubeSurgery a₀ b₀ hne ha hb).rot ((M.tubeSurgery a₀ b₀ hne ha hb).rot
      ((M.tubeSurgery a₀ b₀ hne ha hb).rot (Sum.inl ((M.facePerm ^ j.1) b₀)))) = _
    rw [M.rot_tubeSurgery_b, M.rot_tubeSurgery_inr, M.rot_tubeSurgery_inr]; dsimp only
    congr 3; fin_cases j <;> rfl
  exact ⟨1, by rw [pow_one, M.rot_tubeSurgery_inl_ne ha' hb']⟩

private theorem tube_rot_sameCycle_inl (d : M.D) :
    (M.tubeSurgery a₀ b₀ hne ha hb).rot.SameCycle (Sum.inl d) (Sum.inl (M.rot d)) :=
  let ⟨k, hk⟩ := M.exists_pow_rot_tubeSurgery_inl d; ⟨k, hk⟩

end TubeAPI

/-- Tube surgery preserves triangulations. -/
theorem isTriangulation_tubeSurgery {a₀ b₀ : M.D} (hne : M.faceOf a₀ ≠ M.faceOf b₀)
    (ha : M.faceDegree (M.faceOf a₀) = 3) (hb : M.faceDegree (M.faceOf b₀) = 3)
    (ht : M.IsTriangulation) : (M.tubeSurgery a₀ b₀ hne ha hb).IsTriangulation := by
  let N := M.tubeSurgery a₀ b₀ hne ha hb; let inlN (d : M.D) : N.D := Sum.inl d
  have hdisj {α β} {x : α} {y : β} : (Sum.inl x : α ⊕ β) ≠ Sum.inr y := fun h ↦ Sum.inl_ne_inr h
  have hdisj' {α β} {x : α} {y : β} : (Sum.inr y : α ⊕ β) ≠ Sum.inl x := fun h ↦ Sum.inr_ne_inl h
  have hrr {t₁ t₂ : Fin 4} {k₁ k₂ : Fin 3} (h : t₁ ≠ t₂) :
      (Sum.inr (t₁, k₁) : N.D) ≠ Sum.inr (t₂, k₂) :=
    fun e ↦ h (congrArg Prod.fst (Sum.inr.inj e))
  rw [N.isTriangulation_iff]; intro f; obtain ⟨d | ⟨t, i⟩, rfl⟩ := N.faceOf_surjective f
  · by_cases ha' : M.faceOf d = M.faceOf a₀
    · obtain ⟨i, rfl⟩ := (M.mem_faceTri_iff_exists ha d).mp ha'
      exact minimalPeriod_eq_three_of_cycle hdisj hdisj (M.facePerm_tubeSurgery_a i)
        (M.facePerm_tubeSurgery_inr 0 i) (M.facePerm_tubeSurgery_inr 1 i)
    by_cases hb' : M.faceOf d = M.faceOf b₀
    · obtain ⟨j, rfl⟩ := (M.mem_faceTri_iff_exists hb d).mp hb'
      exact minimalPeriod_eq_three_of_cycle hdisj hdisj (M.facePerm_tubeSurgery_b j)
        (M.facePerm_tubeSurgery_inr 2 j) (M.facePerm_tubeSurgery_inr 3 j)
    exact (faceDegree_eq_of_pow_iff (inlN d) d fun k ↦ by
      dsimp only [N, inlN]; rw [M.facePerm_pow_tubeSurgery_inl_ne k ha' hb']
      exact ⟨Sum.inl.inj, congrArg Sum.inl⟩).trans (M.isTriangulation_iff.mp ht _)
  · fin_cases t
    exacts [minimalPeriod_eq_three_of_cycle (hrr (by decide)) hdisj'
        (M.facePerm_tubeSurgery_inr 0 i) (M.facePerm_tubeSurgery_inr 1 i)
        (M.facePerm_tubeSurgery_a i),
      minimalPeriod_eq_three_of_cycle hdisj' (hrr (by decide))
        (M.facePerm_tubeSurgery_inr 1 i) (M.facePerm_tubeSurgery_a i)
        (M.facePerm_tubeSurgery_inr 0 i),
      minimalPeriod_eq_three_of_cycle (hrr (by decide)) hdisj'
        (M.facePerm_tubeSurgery_inr 2 i) (M.facePerm_tubeSurgery_inr 3 i)
        (M.facePerm_tubeSurgery_b i),
      minimalPeriod_eq_three_of_cycle hdisj' (hrr (by decide))
        (M.facePerm_tubeSurgery_inr 3 i) (M.facePerm_tubeSurgery_b i)
        (M.facePerm_tubeSurgery_inr 2 i)]

/-- Tube surgery adds four faces (replacing `2` triangles with `6` prism triangles). -/
theorem faceCount_tubeSurgery {a₀ b₀ : M.D} (hne : M.faceOf a₀ ≠ M.faceOf b₀)
    (ha : M.faceDegree (M.faceOf a₀) = 3) (hb : M.faceDegree (M.faceOf b₀) = 3) :
    (M.tubeSurgery a₀ b₀ hne ha hb).faceCount = M.faceCount + 4 := by
  let N := M.tubeSurgery a₀ b₀ hne ha hb; let S : Finset M.Face := {M.faceOf a₀, M.faceOf b₀}
  let F' := {f : M.Face // f ∉ S}
  let faceTag (d : M.D) : F' ⊕ (Fin 2 × Fin 3) :=
    if h1 : M.faceOf d = M.faceOf a₀ then
      Sum.inr (0, Classical.choose ((M.mem_faceTri_iff_exists ha d).mp h1))
    else if h2 : M.faceOf d = M.faceOf b₀ then
      Sum.inr (1, Classical.choose ((M.mem_faceTri_iff_exists hb d).mp h2))
    else Sum.inl ⟨M.faceOf d, by simp [S, h1, h2]⟩
  have htag_a (i : Fin 3) : faceTag ((M.facePerm ^ i.1) a₀) = Sum.inr (0, i) := by
    dsimp only [faceTag]; split_ifs with h1
    · congr 2; exact M.faceTri_injective ha
        (Classical.choose_spec ((M.mem_faceTri_iff_exists ha _).mp h1)).symm
    · exact absurd (M.faceOf_pow_facePerm i.1 a₀) h1
    · exact absurd (M.faceOf_pow_facePerm i.1 a₀) h1
  have htag_b (j : Fin 3) : faceTag ((M.facePerm ^ j.1) b₀) = Sum.inr (1, j) := by
    dsimp only [faceTag]; split_ifs with h1 h2
    · exact absurd ((M.faceOf_pow_facePerm j.1 b₀).symm.trans h1) hne.symm
    · congr 2; exact M.faceTri_injective hb
        (Classical.choose_spec ((M.mem_faceTri_iff_exists hb _).mp h2)).symm
    · exact absurd (M.faceOf_pow_facePerm j.1 b₀) h2
  have htag_out {d : M.D} (ha' : M.faceOf d ≠ M.faceOf a₀) (hb' : M.faceOf d ≠ M.faceOf b₀) :
      faceTag d = Sum.inl ⟨M.faceOf d, by simp [S, ha', hb']⟩ := by simp [faceTag, ha', hb']
  let toF : N.D → F' ⊕ (Fin 2 × Fin 3)
    | Sum.inl d => faceTag d
    | Sum.inr (0, i) => Sum.inr (0, i) | Sum.inr (1, i) => Sum.inr (0, i)
    | Sum.inr (2, j) => Sum.inr (1, j) | Sum.inr (3, j) => Sum.inr (1, j)
  let canon : F' ⊕ (Fin 2 × Fin 3) → N.D
    | Sum.inl f => Sum.inl (Quotient.out f.1)
    | Sum.inr (0, i) => Sum.inr (0, i) | Sum.inr (1, j) => Sum.inr (2, j)
  have hsc : ∀ x : N.D, N.facePerm.SameCycle x (canon (toF x)) := by
    rintro (d | ⟨t, k⟩)
    · by_cases ha' : M.faceOf d = M.faceOf a₀
      · obtain ⟨i, rfl⟩ := (M.mem_faceTri_iff_exists ha d).mp ha'
        change N.facePerm.SameCycle _ (canon (faceTag _)); rw [htag_a i]
        exact ⟨1, by rw [zpow_one]; dsimp only [N]; rw [M.facePerm_tubeSurgery_a]⟩
      by_cases hb' : M.faceOf d = M.faceOf b₀
      · obtain ⟨j, rfl⟩ := (M.mem_faceTri_iff_exists hb d).mp hb'
        change N.facePerm.SameCycle _ (canon (faceTag _)); rw [htag_b j]
        exact ⟨1, by rw [zpow_one]; dsimp only [N]; rw [M.facePerm_tubeSurgery_b]⟩
      change N.facePerm.SameCycle _ (canon (faceTag d)); rw [htag_out ha' hb']
      obtain ⟨k, hk⟩ := M.exists_pow_facePerm (M.faceOf_def (Quotient.out _) ▸
        (Quotient.out_eq (M.faceOf d)).symm)
      exact ⟨k, by
        rw [zpow_natCast]; dsimp only [N]; rw [M.facePerm_pow_tubeSurgery_inl_ne k ha' hb', hk]⟩
    · fin_cases t
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact Equiv.Perm.SameCycle.symm ⟨1, by
          rw [zpow_one]; dsimp only [N]; exact M.facePerm_tubeSurgery_inr 0 k⟩
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact Equiv.Perm.SameCycle.symm ⟨1, by
          rw [zpow_one]; dsimp only [N]; exact M.facePerm_tubeSurgery_inr 2 k⟩
  let eF := faceEquivOf N toF (by
    rintro (d | ⟨t, i⟩)
    · by_cases ha' : M.faceOf d = M.faceOf a₀
      · obtain ⟨i, rfl⟩ := (M.mem_faceTri_iff_exists ha d).mp ha'
        dsimp only [N]; rw [M.facePerm_tubeSurgery_a]; exact (htag_a i).symm
      by_cases hb' : M.faceOf d = M.faceOf b₀
      · obtain ⟨j, rfl⟩ := (M.mem_faceTri_iff_exists hb d).mp hb'
        dsimp only [N]; rw [M.facePerm_tubeSurgery_b]; exact (htag_b j).symm
      dsimp only [N]; rw [M.facePerm_tubeSurgery_inl_ne ha' hb']
      change faceTag (M.facePerm d) = faceTag d
      rw [htag_out (by rwa [M.faceOf_facePerm]) (by rwa [M.faceOf_facePerm]), htag_out ha' hb']
      simp [M.faceOf_facePerm]
    · dsimp only [N]; match t with
      | 0 => rw [M.facePerm_tubeSurgery_inr]
      | 1 => rw [M.facePerm_tubeSurgery_inr]; dsimp only; exact htag_a i
      | 2 => rw [M.facePerm_tubeSurgery_inr]
      | 3 => rw [M.facePerm_tubeSurgery_inr]; dsimp only; exact htag_b i)
    (fun d₁ d₂ hEq ↦ (hsc d₁).trans (hEq ▸ (hsc d₂).symm))
    (by
      rintro (⟨f, hf⟩ | ⟨t, i⟩)
      · obtain ⟨d, rfl⟩ := M.faceOf_surjective f; simp only [S, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hf
        exact ⟨Sum.inl d, htag_out hf.1 hf.2⟩
      · fin_cases t; exacts [⟨Sum.inr (0, i), rfl⟩, ⟨Sum.inr (2, i), rfl⟩])
  have hcard : N.faceCount = Fintype.card F' + 6 := by
    rw [N.faceCount_def, Fintype.card_congr eF, Fintype.card_sum]; rfl
  have hF' : Fintype.card F' + S.card = Fintype.card M.Face := card_subtype_not_mem_finset S
  have hS : S.card = 2 := Finset.card_pair hne
  rw [hS, ← M.faceCount_def] at hF'; dsimp only [N] at hcard; omega

/-- Tube surgery adds six edges (twelve new darts). -/
theorem edgeCount_tubeSurgery {a₀ b₀ : M.D} (hne : M.faceOf a₀ ≠ M.faceOf b₀)
    (ha : M.faceDegree (M.faceOf a₀) = 3) (hb : M.faceDegree (M.faceOf b₀) = 3) :
    (M.tubeSurgery a₀ b₀ hne ha hb).edgeCount = M.edgeCount + 6 := by
  let N := M.tubeSurgery a₀ b₀ hne ha hb
  have hN := N.two_mul_edgeCount; have hM := M.two_mul_edgeCount
  rw [show @Fintype.card N.D N.fintypeD = Fintype.card (M.D ⊕ (Fin 4 × Fin 3)) from
    Fintype.card_congr (Equiv.refl _), Fintype.card_sum] at hN
  dsimp only [N] at hN; simp at hN; omega

/-- Tube surgery preserves connectivity. -/
theorem isConnected_tubeSurgery {a₀ b₀ : M.D} (hne : M.faceOf a₀ ≠ M.faceOf b₀)
    (ha : M.faceDegree (M.faceOf a₀) = 3) (hb : M.faceDegree (M.faceOf b₀) = 3)
    (hc : M.IsConnected) : (M.tubeSurgery a₀ b₀ hne ha hb).IsConnected := by
  let N := M.tubeSurgery a₀ b₀ hne ha hb; let inlN (d : M.D) : N.D := Sum.inl d
  let InOrb (x : N.D) : Prop := ∃ g : N.monodromyGroup, g • inlN a₀ = x
  have hrot_sc {x y : N.D} (hsc : N.rot.SameCycle x y) (hx : InOrb x) : InOrb y := by
    obtain ⟨k, rfl⟩ := hsc; exact orb_step (zpow_mem N.rot_mem_monodromyGroup k) hx
  have hinl : ∀ d : M.D, InOrb (inlN d) := M.lift_monodromy (fun d ↦ InOrb (inlN d))
    (fun d hd ↦ hrot_sc (M.tube_rot_sameCycle_inl d) hd)
    (fun d hd ↦ by
      dsimp only [inlN]; rw [← M.edgeRev_tubeSurgery_inl (hne := hne) (ha := ha) (hb := hb) d]
      exact orb_step N.edgeRev_mem_monodromyGroup hd)
    hc a₀ ⟨1, one_smul _ _⟩
  refine isConnected_of_reach N (inlN a₀) fun x ↦ ?_
  rcases x with d | ⟨t, k⟩
  · exact hinl d
  · fin_cases t
    · exact hrot_sc (Equiv.Perm.SameCycle.symm ⟨1, by
        rw [zpow_one]; dsimp only [N]; exact M.rot_tubeSurgery_inr 0 k⟩) (hinl _)
    · have hrb : N.rot (inlN ((M.facePerm ^ (-k).1) b₀)) = Sum.inr (1, k) := by
        dsimp only [N, inlN]
        simpa using M.rot_tubeSurgery_b (hne := hne) (ha := ha) (hb := hb) (-k)
      exact hrot_sc ⟨1, by rw [zpow_one]; simpa using hrb⟩ (hinl _)
    · exact hrot_sc (Equiv.Perm.SameCycle.symm ⟨1, by
        rw [zpow_one]; dsimp only [N]; exact M.rot_tubeSurgery_inr 2 k⟩) (hinl _)
    · have hra : N.rot (inlN ((M.facePerm ^ (-k).1) a₀)) = Sum.inr (3, k) := by
        dsimp only [N, inlN]
        simpa using M.rot_tubeSurgery_a (hne := hne) (ha := ha) (hb := hb) (-k)
      exact hrot_sc ⟨1, by rw [zpow_one]; simpa using hra⟩ (hinl _)

/-- Vertex count, genus increase `+1`, and exact vertex degrees for tube surgery when the six
vertices of `M.faceOf a₀` and `M.faceOf b₀` are pairwise distinct: each of those six vertices
gains degree `+2` and all other vertices retain their exact degree. -/
theorem vertexCount_and_degrees_tubeSurgery {a₀ b₀ : M.D} (hne : M.faceOf a₀ ≠ M.faceOf b₀)
    (ha : M.faceDegree (M.faceOf a₀) = 3) (hb : M.faceDegree (M.faceOf b₀) = 3)
    (h6 : Function.Injective (fun p : Fin 2 × Fin 3 ↦
      match p.1 with
      | 0 => M.vertexOf ((M.facePerm ^ p.2.1) a₀)
      | 1 => M.vertexOf ((M.facePerm ^ p.2.1) b₀))) :
    let N := M.tubeSurgery a₀ b₀ hne ha hb
    N.vertexCount = M.vertexCount ∧ (M.IsConnected → N.genus = M.genus + 1) ∧
      ∃ e : N.Vertex ≃ M.Vertex,
        (∀ d : M.D, e (N.vertexOf (Sum.inl d)) = M.vertexOf d) ∧
        (∀ i : Fin 3, N.vertexDegree (N.vertexOf (Sum.inl ((M.facePerm ^ i.1) a₀))) =
          M.vertexDegree (M.vertexOf ((M.facePerm ^ i.1) a₀)) + 2) ∧
        (∀ j : Fin 3, N.vertexDegree (N.vertexOf (Sum.inl ((M.facePerm ^ j.1) b₀))) =
          M.vertexDegree (M.vertexOf ((M.facePerm ^ j.1) b₀)) + 2) ∧
        (∀ d : M.D,
          (∀ i : Fin 3, M.vertexOf d ≠ M.vertexOf ((M.facePerm ^ i.1) a₀)) →
          (∀ j : Fin 3, M.vertexOf d ≠ M.vertexOf ((M.facePerm ^ j.1) b₀)) →
          N.vertexDegree (N.vertexOf (Sum.inl d)) = M.vertexDegree (M.vertexOf d)) := by
  dsimp only; let N := M.tubeSurgery a₀ b₀ hne ha hb; let inlN (d : M.D) : N.D := Sum.inl d
  let toV : N.D → M.Vertex
    | Sum.inl d => M.vertexOf d
    | Sum.inr (0, k) => M.vertexOf ((M.facePerm ^ (k + 1).1) a₀)
    | Sum.inr (1, k) => M.vertexOf ((M.facePerm ^ (-k).1) b₀)
    | Sum.inr (2, k) => M.vertexOf ((M.facePerm ^ (k + 1).1) b₀)
    | Sum.inr (3, k) => M.vertexOf ((M.facePerm ^ (-k).1) a₀)
  have htoV_rot : ∀ x : N.D, toV (N.rot x) = toV x := by
    rintro (d | ⟨t, k⟩)
    · by_cases ha' : M.faceOf d = M.faceOf a₀
      · obtain ⟨i, rfl⟩ := (M.mem_faceTri_iff_exists ha d).mp ha'
        dsimp only [N]; rw [M.rot_tubeSurgery_a]; simp [toV]
      by_cases hb' : M.faceOf d = M.faceOf b₀
      · obtain ⟨j, rfl⟩ := (M.mem_faceTri_iff_exists hb d).mp hb'
        dsimp only [N]; rw [M.rot_tubeSurgery_b]; simp [toV]
      dsimp only [N]; rw [M.rot_tubeSurgery_inl_ne ha' hb']; exact M.vertexOf_rot d
    · fin_cases t <;> (dsimp only [N]; rw [M.rot_tubeSurgery_inr]) <;> simp [toV, M.vertexOf_rot]
  have hsc_inl (d₁ d₂ : M.D) (hsc : M.rot.SameCycle d₁ d₂) :
      N.rot.SameCycle (inlN d₁) (inlN d₂) := by
    obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_pow M.rot d₁ d₂).mp hsc
    clear hsc; induction k with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans (M.tube_rot_sameCycle_inl _)
  have hred : ∀ x : N.D, ∃ d : M.D, N.rot.SameCycle x (inlN d) ∧ toV x = M.vertexOf d := by
    rintro (d | ⟨t, k⟩)
    · exact ⟨d, Equiv.Perm.SameCycle.refl _ _, rfl⟩
    · fin_cases t
      · exact ⟨_, ⟨1, by rw [zpow_one]; dsimp only [N]; exact M.rot_tubeSurgery_inr 0 k⟩,
          by dsimp only [toV]; rw [M.vertexOf_rot]⟩
      · have hrb : N.rot (inlN ((M.facePerm ^ (-k).1) b₀)) = Sum.inr (1, k) := by
          dsimp only [N, inlN]
          simpa using M.rot_tubeSurgery_b (hne := hne) (ha := ha) (hb := hb) (-k)
        exact ⟨_, Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; simpa using hrb⟩, rfl⟩
      · exact ⟨_, ⟨1, by rw [zpow_one]; dsimp only [N]; exact M.rot_tubeSurgery_inr 2 k⟩,
          by dsimp only [toV]; rw [M.vertexOf_rot]⟩
      · have hra : N.rot (inlN ((M.facePerm ^ (-k).1) a₀)) = Sum.inr (3, k) := by
          dsimp only [N, inlN]
          simpa using M.rot_tubeSurgery_a (hne := hne) (ha := ha) (hb := hb) (-k)
        exact ⟨_, Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; simpa using hra⟩, rfl⟩
  let e : N.Vertex ≃ M.Vertex := vertexEquivOf N toV htoV_rot
    (fun x₁ x₂ hEq ↦ by
      obtain ⟨d₁, h1, hv1⟩ := hred x₁; obtain ⟨d₂, h2, hv2⟩ := hred x₂
      exact (h1.trans (hsc_inl d₁ d₂ (M.vertexOf_eq_vertexOf_iff.mp
        (hv1.symm.trans (hEq.trans hv2))))).trans h2.symm)
    (fun v ↦ by obtain ⟨d, rfl⟩ := M.vertexOf_surjective v; exact ⟨inlN d, rfl⟩)
  have hV : N.vertexCount = M.vertexCount := by
    rw [N.vertexCount_def, M.vertexCount_def, Fintype.card_congr e]
  have hgenus : M.IsConnected → N.genus = M.genus + 1 := fun hc ↦ by
    have hχN := (M.isConnected_tubeSurgery hne ha hb hc).two_sub_two_mul_genus
    have hχM := hc.two_sub_two_mul_genus
    have hF := M.faceCount_tubeSurgery hne ha hb; have hE := M.edgeCount_tubeSurgery hne ha hb
    dsimp only [N] at hV ⊢; rw [eulerChar_def] at hχN hχM; omega
  have hdeg (d : M.D) : N.vertexDegree (N.vertexOf (inlN d)) = M.vertexDegree (M.vertexOf d) +
      (Finset.univ.filter fun p : Fin 4 × Fin 3 ↦ toV (Sum.inr p) = M.vertexOf d).card := by
    rw [N.vertexDegree_def, M.vertexDegree_def,
      show (Finset.univ.filter fun x : N.D ↦ N.vertexOf x = N.vertexOf (inlN d)) =
        Finset.univ.filter fun x : N.D ↦ toV x = M.vertexOf d from by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ by change e (N.vertexOf x) = e (N.vertexOf (inlN d)); rw [h],
            fun h ↦ e.injective h⟩]
    exact card_filter_sum toV (M.vertexOf d)
  have hha (i k : Fin 3) : M.vertexOf ((M.facePerm ^ k.1) a₀) =
      M.vertexOf ((M.facePerm ^ i.1) a₀) ↔ k = i :=
    ⟨fun h ↦ (Prod.mk.inj (h6 (a₁ := (0, k)) (a₂ := (0, i)) h)).2, fun h ↦ by rw [h]⟩
  have hhb (j k : Fin 3) : M.vertexOf ((M.facePerm ^ k.1) b₀) =
      M.vertexOf ((M.facePerm ^ j.1) b₀) ↔ k = j :=
    ⟨fun h ↦ (Prod.mk.inj (h6 (a₁ := (1, k)) (a₂ := (1, j)) h)).2, fun h ↦ by rw [h]⟩
  have hhab (i j : Fin 3) : M.vertexOf ((M.facePerm ^ i.1) a₀) ≠
      M.vertexOf ((M.facePerm ^ j.1) b₀) := fun h ↦
    absurd (Prod.mk.inj (h6 (a₁ := (0, i)) (a₂ := (1, j)) h)).1 (by decide)
  refine ⟨hV, hgenus, e, fun _ ↦ rfl, fun i ↦ ?_, fun j ↦ ?_, fun d hda hdb ↦ ?_⟩
  · rw [hdeg, show (Finset.univ.filter fun p : Fin 4 × Fin 3 ↦
        toV (Sum.inr p) = M.vertexOf ((M.facePerm ^ i.1) a₀)) = {(0, i - 1), (3, -i)} from by
      ext ⟨t, k⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      fin_cases t <;>
        simp [toV, hha, (hhab i _).symm, eq_sub_iff_add_eq, neg_eq_iff_eq_neg]]
    simp
  · rw [hdeg, show (Finset.univ.filter fun p : Fin 4 × Fin 3 ↦
        toV (Sum.inr p) = M.vertexOf ((M.facePerm ^ j.1) b₀)) = {(1, -j), (2, j - 1)} from by
      ext ⟨t, k⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      fin_cases t <;> simp [toV, hhb, hhab, eq_sub_iff_add_eq, neg_eq_iff_eq_neg]]; simp
  · rw [hdeg, show (Finset.univ.filter fun p : Fin 4 × Fin 3 ↦
        toV (Sum.inr p) = M.vertexOf d).card = 0 from by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro ⟨t, k⟩ _
      fin_cases t <;> simp [toV, (hda _).symm, (hdb _).symm], add_zero]

/-- In `M.tubeSurgery a₀ b₀`, the two wall triangles represented by `Sum.inl a₀` (`U₀`) and
`Sum.inl (M.facePerm b₀)` (`L₁`) are distinct triangular faces whose six vertices partition the
six original vertices `{v(a₀), v(a₁), v(b₀)}` and `{v(b₁), v(b₂), v(a₂)}` and hence remain
pairwise distinct, allowing tube surgery to be iterated. -/
theorem tubeSurgery_wallFaces_disjoint {a₀ b₀ : M.D} (hne : M.faceOf a₀ ≠ M.faceOf b₀)
    (ha : M.faceDegree (M.faceOf a₀) = 3) (hb : M.faceDegree (M.faceOf b₀) = 3)
    (h6 : Function.Injective (fun p : Fin 2 × Fin 3 ↦
      match p.1 with
      | 0 => M.vertexOf ((M.facePerm ^ p.2.1) a₀)
      | 1 => M.vertexOf ((M.facePerm ^ p.2.1) b₀))) :
    let N := M.tubeSurgery a₀ b₀ hne ha hb
    let a' : N.D := Sum.inl a₀; let b' : N.D := Sum.inl (M.facePerm b₀)
    N.faceOf a' ≠ N.faceOf b' ∧ N.faceDegree (N.faceOf a') = 3 ∧
      N.faceDegree (N.faceOf b') = 3 ∧
      Function.Injective (fun p : Fin 2 × Fin 3 ↦
        match p.1 with
        | 0 => N.vertexOf ((N.facePerm ^ p.2.1) a')
        | 1 => N.vertexOf ((N.facePerm ^ p.2.1) b')) := by
  dsimp only; let N := M.tubeSurgery a₀ b₀ hne ha hb
  let inlN (d : M.D) : N.D := Sum.inl d; let inrN (p : Fin 4 × Fin 3) : N.D := Sum.inr p
  let a' := inlN a₀; let b' := inlN (M.facePerm b₀)
  have hlr {d : M.D} {p : Fin 4 × Fin 3} : inlN d ≠ inrN p := fun h ↦ Sum.inl_ne_inr h
  have hu0 : N.facePerm a' = inrN (0, 0) := M.facePerm_tubeSurgery_a 0
  have hu1 : N.facePerm (inrN (0, 0)) = inrN (1, 0) := M.facePerm_tubeSurgery_inr 0 0
  have hl0 : N.facePerm b' = inrN (2, 1) := M.facePerm_tubeSurgery_b 1
  have hl1 : N.facePerm (inrN (2, 1)) = inrN (3, 1) := M.facePerm_tubeSurgery_inr 2 1
  have hdeg_a' := minimalPeriod_eq_three_of_cycle hlr hlr hu0 hu1 (M.facePerm_tubeSurgery_inr 1 0)
  have hdeg_b' := minimalPeriod_eq_three_of_cycle hlr hlr hl0 hl1 (M.facePerm_tubeSurgery_inr 3 1)
  have hne' : N.faceOf a' ≠ N.faceOf b' := fun heq ↦ by
    rcases (N.mem_faceTri_iff hdeg_a' b').mp heq.symm with h | h | h
    · exact hne (by rw [← Sum.inl.inj h, M.faceOf_facePerm])
    · rw [hu0] at h; exact hlr h
    · rw [hu0, hu1] at h; exact hlr h
  obtain ⟨_, _, e, he, _, _, _⟩ := M.vertexCount_and_degrees_tubeSurgery hne ha hb h6
  have he_inr0 : e (N.vertexOf (inrN (0, 0))) = M.vertexOf (M.facePerm a₀) := by
    rw [← N.vertexOf_rot (inrN (0, 0))]; dsimp only [N, inrN]
    rw [M.rot_tubeSurgery_inr, he, M.vertexOf_rot]; rfl
  have he_inr1 : e (N.vertexOf (inrN (1, 0))) = M.vertexOf b₀ := by
    rw [show N.vertexOf (inrN (1, 0)) = N.vertexOf (inlN b₀) from by
      rw [← N.vertexOf_rot (inlN b₀)]; congr 1
      dsimp only [N, inlN, inrN]; simpa using (M.rot_tubeSurgery_b 0).symm, he]
  have he_inr2 : e (N.vertexOf (inrN (2, 1))) = M.vertexOf (M.facePerm (M.facePerm b₀)) := by
    rw [← N.vertexOf_rot (inrN (2, 1))]; dsimp only [N, inrN]
    rw [M.rot_tubeSurgery_inr, he, M.vertexOf_rot]; simp [pow_succ', Equiv.Perm.mul_apply]
  have he_inr3 : e (N.vertexOf (inrN (3, 1))) = M.vertexOf (M.facePerm (M.facePerm a₀)) := by
    have ha2 : N.rot (inlN (M.facePerm (M.facePerm a₀))) = inrN (3, 1) := by
      dsimp only [N, inlN, inrN]
      rw [show M.facePerm (M.facePerm a₀) = (M.facePerm ^ (2 : Fin 3).1) a₀ from by
          simp [pow_two],
        M.rot_tubeSurgery_a]; rfl
    rw [show N.vertexOf (inrN (3, 1)) = N.vertexOf (inlN (M.facePerm (M.facePerm a₀))) from
      ((N.vertexOf_rot _).symm.trans (congrArg N.vertexOf ha2)).symm, he]
  refine ⟨hne', hdeg_a', hdeg_b', fun p q hpq ↦ ?_⟩
  let perm : Fin 2 × Fin 3 → Fin 2 × Fin 3
    | (0, 0) => (0, 0) | (0, 1) => (0, 1) | (0, 2) => (1, 0)
    | (1, 0) => (1, 1) | (1, 1) => (1, 2) | (1, 2) => (0, 2)
  have hperm_eq (r : Fin 2 × Fin 3) :
      e (match r.1 with
        | 0 => N.vertexOf ((N.facePerm ^ r.2.1) a')
        | 1 => N.vertexOf ((N.facePerm ^ r.2.1) b')) =
      match (perm r).1 with
        | 0 => M.vertexOf ((M.facePerm ^ (perm r).2.1) a₀)
        | 1 => M.vertexOf ((M.facePerm ^ (perm r).2.1) b₀) := by
    rcases r with ⟨t, i⟩; fin_cases t <;> fin_cases i
    · dsimp only; rw [pow_zero, Equiv.Perm.one_apply]; exact he a₀
    · dsimp only; rw [pow_one, hu0, he_inr0]; rfl
    · dsimp only; rw [pow_two, Equiv.Perm.mul_apply, hu0, hu1, he_inr1]; rfl
    · dsimp only [perm]; rw [pow_zero, Equiv.Perm.one_apply]; exact he (M.facePerm b₀)
    · dsimp only [perm]; rw [pow_one, hl0, he_inr2]; simp [pow_succ', Equiv.Perm.mul_apply]
    · dsimp only [perm]; rw [pow_two, Equiv.Perm.mul_apply, hl0, hl1, he_inr3]
      simp [pow_succ', Equiv.Perm.mul_apply]
  have hpeq := h6 ((hperm_eq p).symm.trans ((congrArg e hpq).trans (hperm_eq q)))
  rcases p with ⟨tp, ip⟩; rcases q with ⟨tq, iq⟩
  fin_cases tp <;> fin_cases ip <;> fin_cases tq <;> fin_cases iq <;>
    simp [perm] at hpeq <;> rfl

end TubeSurgery

end PaperLib.RibbonGraph
