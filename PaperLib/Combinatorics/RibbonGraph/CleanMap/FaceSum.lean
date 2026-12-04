module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.SurfaceBridge

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
import Mathlib.Tactic.FinCases

/-!
# Connected Face Sum of Ribbon Graphs

Constructs the connected face sum (`PaperLib.RibbonGraph.faceSum`) of two finite ribbon graphs
along two triangular faces without self-edges, removing both triangles and gluing their boundary
cycles in opposite orientation, and establishes its permutation API (`facePerm`, `edgeRev`,
`rot`), triangulation preservation, face and edge count formulas, connectivity, genus additivity,
and exact vertex-degree preservation/merging formulas.

## Main declarations

* `PaperLib.RibbonGraph.faceSum`: connected face sum along two self-edge-free triangles.
* `PaperLib.RibbonGraph.facePerm_faceSum_inl`, `PaperLib.RibbonGraph.facePerm_faceSum_inr`,
  `PaperLib.RibbonGraph.edgeRev_faceSum_inl_eq`, `PaperLib.RibbonGraph.edgeRev_faceSum_inl_ne`,
  `PaperLib.RibbonGraph.edgeRev_faceSum_inr_eq`, `PaperLib.RibbonGraph.edgeRev_faceSum_inr_ne`,
  `PaperLib.RibbonGraph.rot_faceSum_inl_eq`, `PaperLib.RibbonGraph.rot_faceSum_inl_ne`,
  `PaperLib.RibbonGraph.rot_faceSum_inr_eq`, `PaperLib.RibbonGraph.rot_faceSum_inr_ne`:
  permutation transition laws on `faceSum`.
* `PaperLib.RibbonGraph.isTriangulation_faceSum`, `PaperLib.RibbonGraph.faceCount_faceSum`,
  `PaperLib.RibbonGraph.edgeCount_faceSum`, `PaperLib.RibbonGraph.isConnected_faceSum`,
  `PaperLib.RibbonGraph.vertexCount_and_degrees_faceSum`: cell counts, triangulation preservation,
  connectivity, genus additivity, and exact vertex degrees under `faceSum`.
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

private theorem facePerm_edgeRev (d : M.D) : M.facePerm (M.edgeRev d) = M.rot⁻¹ d := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, M.edgeRev_apply_apply]

private theorem rot_facePerm (d : M.D) : M.rot (M.facePerm d) = M.edgeRev d := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]; simp

private theorem perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  (Equiv.Perm.mul_apply σ σ⁻¹ x).symm.trans (by simp)

private theorem faceOf_facePerm_inv (d : M.D) : M.faceOf (M.facePerm⁻¹ d) = M.faceOf d := by
  simpa using (M.faceOf_facePerm (M.facePerm⁻¹ d)).symm

private theorem faceOf_pow_facePerm (k : ℕ) (d : M.D) :
    M.faceOf ((M.facePerm ^ k) d) = M.faceOf d := (M.faceOf_eq_faceOf_iff.mpr ⟨k, rfl⟩).symm

private theorem vertexOf_pow_rot (k : ℕ) (d : M.D) :
    M.vertexOf ((M.rot ^ k) d) = M.vertexOf d := (M.vertexOf_eq_vertexOf_iff.mpr ⟨k, rfl⟩).symm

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

private theorem facePerm_inv_faceTri {a₀ : M.D} (ha : M.faceDegree (M.faceOf a₀) = 3)
    (i : Fin 3) : M.facePerm⁻¹ ((M.facePerm ^ i.1) a₀) = (M.facePerm ^ (i - 1).1) a₀ := by
  apply M.facePerm.injective; rw [M.facePerm_faceTri ha (i - 1), sub_add_cancel]; simp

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

private theorem facePerm_mem_monodromy_closure :
    Subgroup.closure ({M.facePerm, M.edgeRev} : Set (Equiv.Perm M.D)) = M.monodromyGroup := by
  rw [M.monodromyGroup_def]; apply le_antisymm <;> rw [Subgroup.closure_le]
  · rintro g (rfl | rfl)
    · exact M.monodromyGroup_def ▸ M.facePerm_mem_monodromyGroup
    · exact Subgroup.subset_closure (Or.inr rfl)
  · rintro g (rfl | rfl)
    · rw [M.rot_eq_edgeRev_mul_facePerm_inv]
      exact mul_mem (Subgroup.subset_closure (Or.inr rfl))
        (inv_mem (Subgroup.subset_closure (Or.inl rfl)))
    · exact Subgroup.subset_closure (Or.inr rfl)

private theorem isConnected_of_reach (N : RibbonGraph.{u}) (d₀ : N.D)
    (hreach : ∀ d : N.D, ∃ g : N.monodromyGroup, g • d₀ = d) : N.IsConnected := by
  rw [N.isConnected_iff]; refine ⟨⟨d₀⟩, ⟨fun u v ↦ ?_⟩⟩
  obtain ⟨gu, hgu⟩ := hreach u; obtain ⟨gv, hgv⟩ := hreach v
  exact ⟨gv * gu⁻¹, by rw [mul_smul, ← hgu, inv_smul_smul, hgv]⟩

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

private theorem rot_chain_avoiding {D : Type*} (σ : Equiv.Perm D) {a₀ : M.D}
    (ha : M.faceDegree (M.faceOf a₀) = 3)
    (ha_no : ∀ x : M.D, M.faceOf x = M.faceOf a₀ → M.faceOf (M.edgeRev x) ≠ M.faceOf a₀)
    (ha_v : Function.Injective fun i : Fin 3 ↦ M.vertexOf ((M.facePerm ^ i.1) a₀))
    (ι : {x : M.D // M.faceOf x ≠ M.faceOf a₀} → D)
    (hstep : ∀ x : {x : M.D // M.faceOf x ≠ M.faceOf a₀},
      ∀ hx : M.faceOf (M.rot x.1) ≠ M.faceOf a₀, σ (ι x) = ι ⟨M.rot x.1, hx⟩)
    (i : Fin 3) (x : {x : M.D // M.faceOf x ≠ M.faceOf a₀})
    (hvx : M.vertexOf x.1 = M.vertexOf ((M.facePerm ^ i.1) a₀)) :
    σ.SameCycle (ι ⟨M.rot ((M.facePerm ^ i.1) a₀), by
      rw [M.rot_apply_eq, M.facePerm_inv_faceTri ha]; exact ha_no _ (M.faceOf_pow_facePerm _ a₀)⟩)
      (ι x) := by
  set ai := (M.facePerm ^ i.1) a₀; set L := M.vertexDegree (M.vertexOf ai)
  have hper := (M.vertexDegree_vertexOf_eq_minimalPeriod ai).symm
  have hpowL : (M.rot ^ L) ai = ai := by
    dsimp only [L]; rw [Equiv.Perm.coe_pow, ← hper]; exact Function.iterate_minimalPeriod
  have havoid (j : ℕ) (hj0 : 0 < j) (hjL : j < L) :
      M.faceOf ((M.rot ^ j) ai) ≠ M.faceOf a₀ := fun hmem ↦ by
    obtain ⟨j', hj'⟩ := (M.mem_faceTri_iff_exists ha _).mp hmem
    have hij' : j' = i := ha_v (show M.vertexOf ((M.facePerm ^ j'.1) a₀) =
      M.vertexOf ((M.facePerm ^ i.1) a₀) by rw [← hj', M.vertexOf_pow_rot])
    subst hij'
    have := pow_inj_lt_minimalPeriod M.rot ai (lt_of_lt_of_eq hjL hper.symm)
      (lt_of_lt_of_eq (M.vertexDegree_pos _) hper.symm) (by simpa [ai] using hj')
    omega
  have h1L : 1 < L := by
    have hne : M.rot ai ≠ ai := fun h ↦ by
      rw [M.rot_apply_eq, M.facePerm_inv_faceTri ha] at h
      exact ha_no _ (M.faceOf_pow_facePerm _ a₀)
        (by dsimp only [ai] at h; rw [h, M.faceOf_pow_facePerm])
    have h1 : L ≠ 1 := fun h1 ↦ hne (by simpa [h1] using hpowL)
    have := M.vertexDegree_pos (M.vertexOf ai); omega
  have hwalk (j : ℕ) (hj1 : 1 ≤ j) (hjL : j < L) :
      σ.SameCycle (ι ⟨M.rot ai, havoid 1 (by omega) h1L⟩)
        (ι ⟨(M.rot ^ j) ai, havoid j hj1 hjL⟩) := by
    induction j with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; exact ⟨0, by simp⟩
      · refine (ih (by omega) (by omega)).trans ⟨1, ?_⟩
        rw [zpow_one, hstep _ (by
          rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact havoid (m + 1) (by omega) hjL)]
        congr 1; exact Subtype.ext (by dsimp only; rw [pow_succ', Equiv.Perm.mul_apply])
  obtain ⟨k, hk⟩ := M.exists_pow_rot hvx.symm
  have hmod : (M.rot ^ (k % L)) ai = x.1 := (pow_mod_of_pow_eq M.rot hpowL k).trans hk
  have hne0 : k % L ≠ 0 := fun h0 ↦ by
    rw [h0, pow_zero, Equiv.Perm.one_apply] at hmod
    exact x.2 (hmod ▸ M.faceOf_pow_facePerm i.1 a₀)
  have hsub : (⟨(M.rot ^ (k % L)) ai,
      havoid (k % L) (Nat.one_le_iff_ne_zero.mpr hne0)
        (Nat.mod_lt k (M.vertexDegree_pos _))⟩ : {x : M.D // M.faceOf x ≠ M.faceOf a₀}) = x :=
    Subtype.ext hmod
  exact hsub ▸ hwalk (k % L) (Nat.one_le_iff_ne_zero.mpr hne0)
    (Nat.mod_lt k (M.vertexDegree_pos _))

private theorem rot_untouched_sameCycle {D : Type*} (σ : Equiv.Perm D) {a₀ : M.D}
    (ha : M.faceDegree (M.faceOf a₀) = 3)
    (ι : {x : M.D // M.faceOf x ≠ M.faceOf a₀} → D)
    (hstep : ∀ x : {x : M.D // M.faceOf x ≠ M.faceOf a₀},
      ∀ hx : M.faceOf (M.rot x.1) ≠ M.faceOf a₀, σ (ι x) = ι ⟨M.rot x.1, hx⟩)
    (x₁ x₂ : {x : M.D // M.faceOf x ≠ M.faceOf a₀}) (hv : M.vertexOf x₁.1 = M.vertexOf x₂.1)
    (havoid : ∀ i : Fin 3, M.vertexOf x₁.1 ≠ M.vertexOf ((M.facePerm ^ i.1) a₀)) :
    σ.SameCycle (ι x₁) (ι x₂) := by
  obtain ⟨k, hk⟩ := M.exists_pow_rot hv
  have hne (n : ℕ) : M.faceOf ((M.rot ^ n) x₁.1) ≠ M.faceOf a₀ := fun hmem ↦ by
    obtain ⟨i, hi⟩ := (M.mem_faceTri_iff_exists ha _).mp hmem
    exact havoid i (by rw [← M.vertexOf_pow_rot n x₁.1, hi])
  have hpow (n : ℕ) : (σ ^ n) (ι x₁) = ι ⟨(M.rot ^ n) x₁.1, hne n⟩ := by
    induction n with | zero => rfl | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep _
        (by rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hne (n + 1))]
      congr 1; exact Subtype.ext (by dsimp only; rw [pow_succ', Equiv.Perm.mul_apply])
  exact ⟨k, by rw [zpow_natCast, hpow k]; congr 1; exact Subtype.ext hk⟩

private theorem monodromy_fill_avoiding {N : RibbonGraph.{u}} {a₀ : M.D}
    (ha : M.faceDegree (M.faceOf a₀) = 3)
    (ha_no : ∀ x : M.D, M.faceOf x = M.faceOf a₀ → M.faceOf (M.edgeRev x) ≠ M.faceOf a₀)
    (hc : M.IsConnected) (InOrb : N.D → Prop)
    (hfp_orb : ∀ d, InOrb d → InOrb (N.facePerm d))
    (hrev_orb : ∀ d, InOrb d → InOrb (N.edgeRev d))
    (ι : {x : M.D // M.faceOf x ≠ M.faceOf a₀} → N.D)
    (hι_fp : ∀ x, N.facePerm (ι x) = ι ⟨M.facePerm x.1, by rw [M.faceOf_facePerm]; exact x.2⟩)
    (hι_rev : ∀ x (hx : M.faceOf (M.edgeRev x.1) ≠ M.faceOf a₀),
      N.edgeRev (ι x) = ι ⟨M.edgeRev x.1, hx⟩)
    (hbdy : ∀ i : Fin 3,
      InOrb (ι ⟨M.edgeRev ((M.facePerm ^ i.1) a₀), ha_no _ (M.faceOf_pow_facePerm _ a₀)⟩)) :
    ∀ x : {x : M.D // M.faceOf x ≠ M.faceOf a₀}, InOrb (ι x) := fun x ↦
  M.lift_pair M.facePerm M.edgeRev M.facePerm_mem_monodromy_closure
    (fun z ↦ ∀ hz : M.faceOf z ≠ M.faceOf a₀, InOrb (ι ⟨z, hz⟩))
    (fun z hz hsz ↦ by
      have h := hfp_orb _ (hz (by rwa [M.faceOf_facePerm] at hsz)); rwa [hι_fp] at h)
    (fun z hz hsz ↦ by
      by_cases hm : M.faceOf z = M.faceOf a₀
      · obtain ⟨i, rfl⟩ := (M.mem_faceTri_iff_exists ha z).mp hm; exact hbdy i
      · have h := hrev_orb _ (hz hm); rwa [hι_rev ⟨z, hm⟩ hsz] at h)
    hc (M.edgeRev a₀) (fun _ ↦ by simpa using hbdy 0) x.1 x.2

private theorem card_filter_vertex_sub {a₀ : M.D} (ha : M.faceDegree (M.faceOf a₀) = 3)
    (ha_v : Function.Injective fun i : Fin 3 ↦ M.vertexOf ((M.facePerm ^ i.1) a₀)) (i : Fin 3) :
    (Finset.univ.filter fun x : {x : M.D // M.faceOf x ≠ M.faceOf a₀} ↦
      M.vertexOf x.1 = M.vertexOf ((M.facePerm ^ i.1) a₀)).card + 1 =
      M.vertexDegree (M.vertexOf ((M.facePerm ^ i.1) a₀)) := by
  set ai := (M.facePerm ^ i.1) a₀; rw [M.vertexDegree_def]
  have hbij : (Finset.univ.filter fun x : {x : M.D // M.faceOf x ≠ M.faceOf a₀} ↦
      M.vertexOf x.1 = M.vertexOf ai).card =
      ((Finset.univ.filter fun x : M.D ↦ M.vertexOf x = M.vertexOf ai).erase ai).card := by
    refine Finset.card_nbij (fun x ↦ x.1)
      (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun h ↦ x.2 (by change x.1 = ai at h; rw [h]; exact M.faceOf_pow_facePerm i.1 a₀),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩⟩))
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hx
    have hnot : M.faceOf x ≠ M.faceOf a₀ := fun hmem ↦ by
      obtain ⟨j, hj⟩ := (M.mem_faceTri_iff_exists ha x).mp hmem
      have hij : j = i := ha_v (by
        change M.vertexOf ((M.facePerm ^ j.1) a₀) = M.vertexOf ((M.facePerm ^ i.1) a₀)
        rw [← hj, hx.2.2])
      subst hij; exact hx.1 hj
    exact ⟨⟨x, hnot⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.2⟩), rfl⟩
  rw [hbij]; exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

end Helpers

/-! ### Connected face sum (`faceSum`) -/

section FaceSum

variable (M₁ M₂ : RibbonGraph.{u})

/-- Connected sum of ribbon graphs `M₁` and `M₂` along triangular faces `M₁.faceOf a₀` and
`M₂.faceOf b₀` having no self-edges: removes both triangular faces and identifies their three
boundary edges via `(a₀, b₀)`, `(a₁, b₂)`, `(a₂, b₁)`. -/
@[expose] def faceSum (a₀ : M₁.D) (b₀ : M₂.D)
    (ha : M₁.faceDegree (M₁.faceOf a₀) = 3) (hb : M₂.faceDegree (M₂.faceOf b₀) = 3)
    (ha_no : ∀ x : M₁.D, M₁.faceOf x = M₁.faceOf a₀ → M₁.faceOf (M₁.edgeRev x) ≠ M₁.faceOf a₀)
    (hb_no : ∀ y : M₂.D, M₂.faceOf y = M₂.faceOf b₀ → M₂.faceOf (M₂.edgeRev y) ≠ M₂.faceOf b₀) :
    RibbonGraph.{u} :=
  have htri : ∀ (M : RibbonGraph.{u}) (d₀ : M.D), M.faceDegree (M.faceOf d₀) = 3 →
      (M.facePerm d₀ ≠ d₀ ∧ M.facePerm (M.facePerm d₀) ≠ d₀ ∧
        M.facePerm (M.facePerm d₀) ≠ M.facePerm d₀) ∧
      ∀ z : M.D, M.faceOf z = M.faceOf d₀ →
        z = d₀ ∨ z = M.facePerm d₀ ∨ z = M.facePerm (M.facePerm d₀) := by
    intro M d₀ hd
    have h1 : M.facePerm d₀ ≠ d₀ := fun h ↦ by
      have := (show Function.IsPeriodicPt M.facePerm 1 d₀ from h).minimalPeriod_le (by omega)
      rw [← M.faceDegree_faceOf_eq_minimalPeriod, hd] at this; omega
    have h2 : M.facePerm (M.facePerm d₀) ≠ d₀ := fun h ↦ by
      have := (show Function.IsPeriodicPt M.facePerm 2 d₀ from h).minimalPeriod_le (by omega)
      rw [← M.faceDegree_faceOf_eq_minimalPeriod, hd] at this; omega
    have hne : M.facePerm d₀ ≠ d₀ ∧ M.facePerm (M.facePerm d₀) ≠ d₀ ∧
        M.facePerm (M.facePerm d₀) ≠ M.facePerm d₀ :=
      ⟨h1, h2, fun h ↦ h1 (M.facePerm.injective h)⟩
    refine ⟨hne, fun z hz ↦ ?_⟩
    let S : Finset M.D := {d₀, M.facePerm d₀, M.facePerm (M.facePerm d₀)}
    have hSc : S.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne.1.symm, hne.2.1.symm]),
        Finset.card_pair hne.2.2.symm]
    have hSsub : S ⊆ Finset.univ.filter (fun w : M.D ↦ M.faceOf w = M.faceOf d₀) := by
      intro w hw; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [M.faceOf_facePerm]⟩
    have hSeq := Finset.eq_of_subset_of_card_le hSsub (by rw [← M.faceDegree_def, hd, hSc])
    have hmem : z ∈ Finset.univ.filter (fun w : M.D ↦ M.faceOf w = M.faceOf d₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
    rw [← hSeq] at hmem; simpa [S] using hmem
  have ⟨⟨ha01, ha02, ha12⟩, hmemA⟩ := htri M₁ a₀ ha
  have ⟨⟨hb01, hb02, hb12⟩, hmemB⟩ := htri M₂ b₀ hb
  let fp := Equiv.sumCongr
    (Equiv.Perm.subtypePerm M₁.facePerm fun _ ↦ by rw [M₁.faceOf_facePerm])
    (Equiv.Perm.subtypePerm M₂.facePerm fun _ ↦ by rw [M₂.faceOf_facePerm])
  let revFun : {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀} ⊕
      {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀} →
      {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀} ⊕ {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀}
    | Sum.inl ⟨x, _⟩ =>
      if h0 : M₁.edgeRev x = a₀ then Sum.inr ⟨M₂.edgeRev b₀, hb_no _ rfl⟩
      else if h1 : M₁.edgeRev x = M₁.facePerm a₀ then
        Sum.inr ⟨M₂.edgeRev (M₂.facePerm (M₂.facePerm b₀)),
          hb_no _ (by simp [M₂.faceOf_facePerm])⟩
      else if h2 : M₁.edgeRev x = M₁.facePerm (M₁.facePerm a₀) then
        Sum.inr ⟨M₂.edgeRev (M₂.facePerm b₀), hb_no _ (by simp [M₂.faceOf_facePerm])⟩
      else Sum.inl ⟨M₁.edgeRev x, fun hm ↦ by
        rcases hmemA _ hm with h | h | h; exacts [h0 h, h1 h, h2 h]⟩
    | Sum.inr ⟨y, _⟩ =>
      if h0 : M₂.edgeRev y = b₀ then Sum.inl ⟨M₁.edgeRev a₀, ha_no _ rfl⟩
      else if h1 : M₂.edgeRev y = M₂.facePerm b₀ then
        Sum.inl ⟨M₁.edgeRev (M₁.facePerm (M₁.facePerm a₀)),
          ha_no _ (by simp [M₁.faceOf_facePerm])⟩
      else if h2 : M₂.edgeRev y = M₂.facePerm (M₂.facePerm b₀) then
        Sum.inl ⟨M₁.edgeRev (M₁.facePerm a₀), ha_no _ (by simp [M₁.faceOf_facePerm])⟩
      else Sum.inr ⟨M₂.edgeRev y, fun hm ↦ by
        rcases hmemB _ hm with h | h | h; exacts [h0 h, h1 h, h2 h]⟩
  have hinv : Function.Involutive revFun := by
    rintro (⟨x, hx⟩ | ⟨y, hy⟩) <;> dsimp only [revFun] <;> split_ifs with c0 c1 c2
    · simp [M₂.edgeRev_apply_apply, ← c0, M₁.edgeRev_apply_apply]
    · simp [M₂.edgeRev_apply_apply, hb02, hb12, ← c1, M₁.edgeRev_apply_apply]
    · simp [M₂.edgeRev_apply_apply, hb01, ← c2, M₁.edgeRev_apply_apply]
    · simp only [M₁.edgeRev_apply_apply]; split_ifs with d0 d1 d2
      · exact absurd d0 (fun h ↦ hx (by simp [h]))
      · exact absurd d1 (fun h ↦ hx (by simp [h, M₁.faceOf_facePerm]))
      · exact absurd d2 (fun h ↦ hx (by simp [h, M₁.faceOf_facePerm]))
      · rfl
    · simp [M₁.edgeRev_apply_apply, ← c0, M₂.edgeRev_apply_apply]
    · simp [M₁.edgeRev_apply_apply, ha02, ha12, ← c1, M₂.edgeRev_apply_apply]
    · simp [M₁.edgeRev_apply_apply, ha01, ← c2, M₂.edgeRev_apply_apply]
    · simp only [M₂.edgeRev_apply_apply]; split_ifs with d0 d1 d2
      · exact absurd d0 (fun h ↦ hy (by simp [h]))
      · exact absurd d1 (fun h ↦ hy (by simp [h, M₂.faceOf_facePerm]))
      · exact absurd d2 (fun h ↦ hy (by simp [h, M₂.faceOf_facePerm]))
      · rfl
  have hpm : IsPerfectMatching ⟨revFun, revFun, fun d ↦ hinv d, fun d ↦ hinv d⟩ := by
    refine isPerfectMatching_iff.mpr ⟨hinv, ?_⟩
    rintro (⟨x, hx⟩ | ⟨y, hy⟩) h
    · have h' : revFun (Sum.inl ⟨x, hx⟩) = Sum.inl ⟨x, hx⟩ := h
      dsimp only [revFun] at h'; split_ifs at h'
      exact M₁.edgeRev_ne x (congrArg Subtype.val (Sum.inl.inj h'))
    · have h' : revFun (Sum.inr ⟨y, hy⟩) = Sum.inr ⟨y, hy⟩ := h
      dsimp only [revFun] at h'; split_ifs at h'
      exact M₂.edgeRev_ne y (congrArg Subtype.val (Sum.inr.inj h'))
  ofFaceEdgeRev _ fp ⟨revFun, revFun, fun d ↦ hinv d, fun d ↦ hinv d⟩ hpm

section FaceSumAPI

variable {a₀ : M₁.D} {b₀ : M₂.D}
  {ha : M₁.faceDegree (M₁.faceOf a₀) = 3} {hb : M₂.faceDegree (M₂.faceOf b₀) = 3}
  {ha_no : ∀ x : M₁.D, M₁.faceOf x = M₁.faceOf a₀ → M₁.faceOf (M₁.edgeRev x) ≠ M₁.faceOf a₀}
  {hb_no : ∀ y : M₂.D, M₂.faceOf y = M₂.faceOf b₀ → M₂.faceOf (M₂.edgeRev y) ≠ M₂.faceOf b₀}

/-- Face permutation of `faceSum` on darts from `M₁`. -/
@[simp] theorem facePerm_faceSum_inl (x : {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀}) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).facePerm (Sum.inl x) =
      Sum.inl ⟨M₁.facePerm x.1, by rw [M₁.faceOf_facePerm]; exact x.2⟩ := by
  dsimp only [faceSum]; rw [facePerm_ofFaceEdgeRev]; rfl

/-- Face permutation of `faceSum` on darts from `M₂`. -/
@[simp] theorem facePerm_faceSum_inr (y : {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀}) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).facePerm (Sum.inr y) =
      Sum.inr ⟨M₂.facePerm y.1, by rw [M₂.faceOf_facePerm]; exact y.2⟩ := by
  dsimp only [faceSum]; rw [facePerm_ofFaceEdgeRev]; rfl

private theorem facePerm_pow_faceSum_inl (k : ℕ)
    (x : {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀}) :
    ((M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).facePerm ^ k) (Sum.inl x) =
      Sum.inl ⟨(M₁.facePerm ^ k) x.1, by rw [M₁.faceOf_pow_facePerm]; exact x.2⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).facePerm
      (((M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).facePerm ^ k) (Sum.inl x)) = _
    rw [ih, facePerm_faceSum_inl]
    exact congrArg Sum.inl (Subtype.ext (by dsimp only; rw [pow_succ']; rfl))

private theorem facePerm_pow_faceSum_inr (k : ℕ)
    (y : {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀}) :
    ((M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).facePerm ^ k) (Sum.inr y) =
      Sum.inr ⟨(M₂.facePerm ^ k) y.1, by rw [M₂.faceOf_pow_facePerm]; exact y.2⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).facePerm
      (((M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).facePerm ^ k) (Sum.inr y)) = _
    rw [ih, facePerm_faceSum_inr]
    exact congrArg Sum.inr (Subtype.ext (by dsimp only; rw [pow_succ']; rfl))

private theorem edgeRev_faceSum_inl_cases (x : {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀}) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).edgeRev (Sum.inl x) =
      if h0 : M₁.edgeRev x.1 = a₀ then Sum.inr ⟨M₂.edgeRev b₀, hb_no _ rfl⟩
      else if h1 : M₁.edgeRev x.1 = M₁.facePerm a₀ then
        Sum.inr ⟨M₂.edgeRev (M₂.facePerm (M₂.facePerm b₀)),
          hb_no _ (by simp [M₂.faceOf_facePerm])⟩
      else if h2 : M₁.edgeRev x.1 = M₁.facePerm (M₁.facePerm a₀) then
        Sum.inr ⟨M₂.edgeRev (M₂.facePerm b₀), hb_no _ (by simp [M₂.faceOf_facePerm])⟩
      else Sum.inl ⟨M₁.edgeRev x.1, fun hm ↦ by
        rcases (M₁.mem_faceTri_iff ha _).mp hm with h | h | h; exacts [h0 h, h1 h, h2 h]⟩ := by
  dsimp only [faceSum]; rw [edgeRev_ofFaceEdgeRev]; rfl

/-- Edge reversal in `faceSum` of a dart from `M₁` incident to the removed face of `a₀`. -/
theorem edgeRev_faceSum_inl_eq {x : {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀}}
    {i : Fin 3} (h : M₁.edgeRev x.1 = (M₁.facePerm ^ i.1) a₀) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).edgeRev (Sum.inl x) =
      Sum.inr ⟨M₂.edgeRev ((M₂.facePerm ^ (-i).1) b₀),
        hb_no _ (M₂.faceOf_eq_faceOf_iff.mpr ⟨(-i).1, rfl⟩).symm⟩ := by
  have ⟨h01, h02, h12⟩ := M₁.faceTri_ne ha; rw [edgeRev_faceSum_inl_cases, h]
  match i with
  | 0 => simp; rfl
  | 1 => simp [h01.symm, pow_two, Equiv.Perm.mul_apply]; rfl
  | 2 => simp [h02.symm, h12.symm, pow_two, Equiv.Perm.mul_apply]; rfl

/-- Edge reversal in `faceSum` of an interior dart from `M₁`. -/
@[simp] theorem edgeRev_faceSum_inl_ne {x : {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀}}
    (h : M₁.faceOf (M₁.edgeRev x.1) ≠ M₁.faceOf a₀) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).edgeRev (Sum.inl x) =
      Sum.inl ⟨M₁.edgeRev x.1, h⟩ := by
  have hm := (M₁.mem_faceTri_iff ha (M₁.edgeRev x.1)).not.mp h; push Not at hm
  rw [edgeRev_faceSum_inl_cases]; split_ifs with c0 c1 c2
  exacts [absurd c0 hm.1, absurd c1 hm.2.1, absurd c2 hm.2.2, rfl]

private theorem edgeRev_faceSum_inr_cases (y : {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀}) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).edgeRev (Sum.inr y) =
      if h0 : M₂.edgeRev y.1 = b₀ then Sum.inl ⟨M₁.edgeRev a₀, ha_no _ rfl⟩
      else if h1 : M₂.edgeRev y.1 = M₂.facePerm b₀ then
        Sum.inl ⟨M₁.edgeRev (M₁.facePerm (M₁.facePerm a₀)),
          ha_no _ (by simp [M₁.faceOf_facePerm])⟩
      else if h2 : M₂.edgeRev y.1 = M₂.facePerm (M₂.facePerm b₀) then
        Sum.inl ⟨M₁.edgeRev (M₁.facePerm a₀), ha_no _ (by simp [M₁.faceOf_facePerm])⟩
      else Sum.inr ⟨M₂.edgeRev y.1, fun hm ↦ by
        rcases (M₂.mem_faceTri_iff hb _).mp hm with h | h | h; exacts [h0 h, h1 h, h2 h]⟩ := by
  dsimp only [faceSum]; rw [edgeRev_ofFaceEdgeRev]; rfl

/-- Edge reversal in `faceSum` of a dart from `M₂` incident to the removed face of `b₀`. -/
theorem edgeRev_faceSum_inr_eq {y : {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀}}
    {j : Fin 3} (h : M₂.edgeRev y.1 = (M₂.facePerm ^ j.1) b₀) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).edgeRev (Sum.inr y) =
      Sum.inl ⟨M₁.edgeRev ((M₁.facePerm ^ (-j).1) a₀),
        ha_no _ (M₁.faceOf_eq_faceOf_iff.mpr ⟨(-j).1, rfl⟩).symm⟩ := by
  have ⟨h01, h02, h12⟩ := M₂.faceTri_ne hb; rw [edgeRev_faceSum_inr_cases, h]
  match j with
  | 0 => simp; rfl
  | 1 => simp [h01.symm, pow_two, Equiv.Perm.mul_apply]; rfl
  | 2 => simp [h02.symm, h12.symm, pow_two, Equiv.Perm.mul_apply]; rfl

/-- Edge reversal in `faceSum` of an interior dart from `M₂`. -/
@[simp] theorem edgeRev_faceSum_inr_ne {y : {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀}}
    (h : M₂.faceOf (M₂.edgeRev y.1) ≠ M₂.faceOf b₀) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).edgeRev (Sum.inr y) =
      Sum.inr ⟨M₂.edgeRev y.1, h⟩ := by
  have hm := (M₂.mem_faceTri_iff hb (M₂.edgeRev y.1)).not.mp h; push Not at hm
  rw [edgeRev_faceSum_inr_cases]; split_ifs with c0 c1 c2
  exacts [absurd c0 hm.1, absurd c1 hm.2.1, absurd c2 hm.2.2, rfl]

private theorem rot_faceSum_eq_inl (x : {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀}) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).rot (Sum.inl x) =
      (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).edgeRev
        (Sum.inl ⟨M₁.facePerm⁻¹ x.1, by rw [M₁.faceOf_facePerm_inv]; exact x.2⟩) := by
  dsimp only [faceSum]; rw [rot_ofFaceEdgeRev, edgeRev_ofFaceEdgeRev]; rfl

private theorem rot_faceSum_eq_inr (y : {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀}) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).rot (Sum.inr y) =
      (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).edgeRev
        (Sum.inr ⟨M₂.facePerm⁻¹ y.1, by rw [M₂.faceOf_facePerm_inv]; exact y.2⟩) := by
  dsimp only [faceSum]; rw [rot_ofFaceEdgeRev, edgeRev_ofFaceEdgeRev]; rfl

/-- Rotation in `faceSum` of a dart from `M₁` stepping across the glued boundary. -/
theorem rot_faceSum_inl_eq {x : {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀}}
    {i : Fin 3} (h : M₁.rot x.1 = (M₁.facePerm ^ i.1) a₀) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).rot (Sum.inl x) =
      Sum.inr ⟨M₂.edgeRev ((M₂.facePerm ^ (-i).1) b₀),
        hb_no _ (M₂.faceOf_eq_faceOf_iff.mpr ⟨(-i).1, rfl⟩).symm⟩ := by
  rw [rot_faceSum_eq_inl]; exact edgeRev_faceSum_inl_eq M₁ M₂ (by
    change M₁.edgeRev (M₁.facePerm⁻¹ x.1) = _; rwa [← M₁.rot_apply_eq])

/-- Rotation in `faceSum` of a dart from `M₁` whose `M₁.rot` stays outside the removed face. -/
@[simp] theorem rot_faceSum_inl_ne {x : {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀}}
    (hx : M₁.faceOf (M₁.rot x.1) ≠ M₁.faceOf a₀) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).rot (Sum.inl x) = Sum.inl ⟨M₁.rot x.1, hx⟩ := by
  rw [rot_faceSum_eq_inl, edgeRev_faceSum_inl_ne M₁ M₂ (by rwa [← M₁.rot_apply_eq])]
  exact congrArg Sum.inl (Subtype.ext (M₁.rot_apply_eq x.1).symm)

/-- Rotation in `faceSum` of a dart from `M₂` stepping across the glued boundary. -/
theorem rot_faceSum_inr_eq {y : {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀}}
    {j : Fin 3} (h : M₂.rot y.1 = (M₂.facePerm ^ j.1) b₀) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).rot (Sum.inr y) =
      Sum.inl ⟨M₁.edgeRev ((M₁.facePerm ^ (-j).1) a₀),
        ha_no _ (M₁.faceOf_eq_faceOf_iff.mpr ⟨(-j).1, rfl⟩).symm⟩ := by
  rw [rot_faceSum_eq_inr]; exact edgeRev_faceSum_inr_eq M₁ M₂ (by
    change M₂.edgeRev (M₂.facePerm⁻¹ y.1) = _; rwa [← M₂.rot_apply_eq])

/-- Rotation in `faceSum` of a dart from `M₂` whose `M₂.rot` stays outside the removed face. -/
@[simp] theorem rot_faceSum_inr_ne {y : {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀}}
    (hy : M₂.faceOf (M₂.rot y.1) ≠ M₂.faceOf b₀) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).rot (Sum.inr y) = Sum.inr ⟨M₂.rot y.1, hy⟩ := by
  rw [rot_faceSum_eq_inr, edgeRev_faceSum_inr_ne M₁ M₂ (by rwa [← M₂.rot_apply_eq])]
  exact congrArg Sum.inr (Subtype.ext (M₂.rot_apply_eq y.1).symm)

end FaceSumAPI

/-- Connected face sum preserves triangulations. -/
theorem isTriangulation_faceSum {a₀ : M₁.D} {b₀ : M₂.D}
    (ha : M₁.faceDegree (M₁.faceOf a₀) = 3) (hb : M₂.faceDegree (M₂.faceOf b₀) = 3)
    (ha_no : ∀ x : M₁.D, M₁.faceOf x = M₁.faceOf a₀ → M₁.faceOf (M₁.edgeRev x) ≠ M₁.faceOf a₀)
    (hb_no : ∀ y : M₂.D, M₂.faceOf y = M₂.faceOf b₀ → M₂.faceOf (M₂.edgeRev y) ≠ M₂.faceOf b₀)
    (ht₁ : M₁.IsTriangulation) (ht₂ : M₂.IsTriangulation) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).IsTriangulation := by
  let N := M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no
  let inlN (x : {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀}) : N.D := Sum.inl x
  let inrN (y : {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀}) : N.D := Sum.inr y
  rw [N.isTriangulation_iff]; intro f; obtain ⟨x | y, rfl⟩ := N.faceOf_surjective f
  · exact (faceDegree_eq_of_pow_iff (inlN x) x.1 fun k ↦ by
      dsimp only [N, inlN]; rw [facePerm_pow_faceSum_inl]
      exact ⟨fun h ↦ congrArg Subtype.val (Sum.inl.inj h),
        fun h ↦ congrArg Sum.inl (Subtype.ext h)⟩).trans (M₁.isTriangulation_iff.mp ht₁ _)
  · exact (faceDegree_eq_of_pow_iff (inrN y) y.1 fun k ↦ by
      dsimp only [N, inrN]; rw [facePerm_pow_faceSum_inr]
      exact ⟨fun h ↦ congrArg Subtype.val (Sum.inr.inj h),
        fun h ↦ congrArg Sum.inr (Subtype.ext h)⟩).trans (M₂.isTriangulation_iff.mp ht₂ _)

/-- Connected face sum removes the two glued faces:
`faceCount(M₁ # M₂) + 2 = faceCount(M₁) + faceCount(M₂)`. -/
theorem faceCount_faceSum {a₀ : M₁.D} {b₀ : M₂.D}
    (ha : M₁.faceDegree (M₁.faceOf a₀) = 3) (hb : M₂.faceDegree (M₂.faceOf b₀) = 3)
    (ha_no : ∀ x : M₁.D, M₁.faceOf x = M₁.faceOf a₀ → M₁.faceOf (M₁.edgeRev x) ≠ M₁.faceOf a₀)
    (hb_no : ∀ y : M₂.D, M₂.faceOf y = M₂.faceOf b₀ → M₂.faceOf (M₂.edgeRev y) ≠ M₂.faceOf b₀) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).faceCount + 2 = M₁.faceCount + M₂.faceCount := by
  let N := M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no
  let toF : N.D → {f : M₁.Face // f ≠ M₁.faceOf a₀} ⊕ {f : M₂.Face // f ≠ M₂.faceOf b₀}
    | Sum.inl x => Sum.inl ⟨M₁.faceOf x.1, x.2⟩ | Sum.inr y => Sum.inr ⟨M₂.faceOf y.1, y.2⟩
  let eF := faceEquivOf N toF
    (by rintro (x | y) <;> dsimp only [N, toF]
        · rw [facePerm_faceSum_inl]; exact congrArg Sum.inl (Subtype.ext (M₁.faceOf_facePerm x.1))
        · rw [facePerm_faceSum_inr]
          exact congrArg Sum.inr (Subtype.ext (M₂.faceOf_facePerm y.1)))
    (fun d₁ d₂ hEq ↦ by
      rw [sameCycle_iff_exists_nat_pow]; rcases d₁ with x₁ | y₁ <;> rcases d₂ with x₂ | y₂
      · obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow M₁.facePerm x₁.1 x₂.1).mp
          (M₁.faceOf_eq_faceOf_iff.mp (congrArg Subtype.val (Sum.inl.inj hEq)))
        exact ⟨k, by
          dsimp only [N]; rw [facePerm_pow_faceSum_inl]; exact congrArg Sum.inl (Subtype.ext hk)⟩
      · cases hEq
      · cases hEq
      · obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow M₂.facePerm y₁.1 y₂.1).mp
          (M₂.faceOf_eq_faceOf_iff.mp (congrArg Subtype.val (Sum.inr.inj hEq)))
        exact ⟨k, by
          dsimp only [N]; rw [facePerm_pow_faceSum_inr]; exact congrArg Sum.inr (Subtype.ext hk)⟩)
    (by rintro (⟨f, hf⟩ | ⟨f, hf⟩)
        · obtain ⟨x, rfl⟩ := M₁.faceOf_surjective f; exact ⟨Sum.inl ⟨x, hf⟩, rfl⟩
        · obtain ⟨y, rfl⟩ := M₂.faceOf_surjective f; exact ⟨Sum.inr ⟨y, hf⟩, rfl⟩)
  have h1 : Fintype.card {f : M₁.Face // f ≠ M₁.faceOf a₀} + 1 = M₁.faceCount := by
    rw [M₁.faceCount_def, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have := Fintype.card_pos_iff.mpr ⟨M₁.faceOf a₀⟩; omega
  have h2 : Fintype.card {f : M₂.Face // f ≠ M₂.faceOf b₀} + 1 = M₂.faceCount := by
    rw [M₂.faceCount_def, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have := Fintype.card_pos_iff.mpr ⟨M₂.faceOf b₀⟩; omega
  have hcard : N.faceCount = Fintype.card {f : M₁.Face // f ≠ M₁.faceOf a₀} +
      Fintype.card {f : M₂.Face // f ≠ M₂.faceOf b₀} := by
    rw [N.faceCount_def, Fintype.card_congr eF, Fintype.card_sum]
  dsimp only [N] at hcard; omega

/-- Connected face sum identifies three pairs of boundary edges:
`edgeCount(M₁ # M₂) + 3 = edgeCount(M₁) + edgeCount(M₂)`. -/
theorem edgeCount_faceSum {a₀ : M₁.D} {b₀ : M₂.D}
    (ha : M₁.faceDegree (M₁.faceOf a₀) = 3) (hb : M₂.faceDegree (M₂.faceOf b₀) = 3)
    (ha_no : ∀ x : M₁.D, M₁.faceOf x = M₁.faceOf a₀ → M₁.faceOf (M₁.edgeRev x) ≠ M₁.faceOf a₀)
    (hb_no : ∀ y : M₂.D, M₂.faceOf y = M₂.faceOf b₀ → M₂.faceOf (M₂.edgeRev y) ≠ M₂.faceOf b₀) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).edgeCount + 3 = M₁.edgeCount + M₂.edgeCount := by
  let N := M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no
  have hN := N.two_mul_edgeCount; have h1 := M₁.two_mul_edgeCount; have h2 := M₂.two_mul_edgeCount
  have hD : @Fintype.card N.D N.fintypeD = Fintype.card {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀} +
      Fintype.card {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀} := by
    rw [show @Fintype.card N.D N.fintypeD =
      Fintype.card ({x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀} ⊕
        {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀}) from Fintype.card_congr (Equiv.refl _),
      Fintype.card_sum]
  have hc1 : Fintype.card {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀} + 3 = Fintype.card M₁.D := by
    rw [Fintype.card_subtype_compl (fun x : M₁.D ↦ M₁.faceOf x = M₁.faceOf a₀),
      show Fintype.card {x : M₁.D // M₁.faceOf x = M₁.faceOf a₀} = 3 by
        rw [Fintype.card_subtype, ← M₁.faceDegree_def, ha]]
    have := M₁.faceDegree_le_card_D (M₁.faceOf a₀); omega
  have hc2 : Fintype.card {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀} + 3 = Fintype.card M₂.D := by
    rw [Fintype.card_subtype_compl (fun y : M₂.D ↦ M₂.faceOf y = M₂.faceOf b₀),
      show Fintype.card {y : M₂.D // M₂.faceOf y = M₂.faceOf b₀} = 3 by
        rw [Fintype.card_subtype, ← M₂.faceDegree_def, hb]]
    have := M₂.faceDegree_le_card_D (M₂.faceOf b₀); omega
  dsimp only [N] at hN hD; omega

/-- Connected face sum of connected ribbon graphs is connected when the glued triangle `faceOf a₀`
has three distinct vertices. -/
theorem isConnected_faceSum {a₀ : M₁.D} {b₀ : M₂.D}
    (ha : M₁.faceDegree (M₁.faceOf a₀) = 3) (hb : M₂.faceDegree (M₂.faceOf b₀) = 3)
    (ha_no : ∀ x : M₁.D, M₁.faceOf x = M₁.faceOf a₀ → M₁.faceOf (M₁.edgeRev x) ≠ M₁.faceOf a₀)
    (hb_no : ∀ y : M₂.D, M₂.faceOf y = M₂.faceOf b₀ → M₂.faceOf (M₂.edgeRev y) ≠ M₂.faceOf b₀)
    (ha_v : Function.Injective fun i : Fin 3 ↦ M₁.vertexOf ((M₁.facePerm ^ i.1) a₀))
    (hc₁ : M₁.IsConnected) (hc₂ : M₂.IsConnected) :
    (M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no).IsConnected := by
  let N := M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no
  let inlN (x : {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀}) : N.D := Sum.inl x
  let d₀ : N.D := inlN ⟨M₁.edgeRev a₀, ha_no a₀ rfl⟩
  let InOrb (d : N.D) : Prop := ∃ g : N.monodromyGroup, g • d₀ = d
  have hstep {d : N.D} {σ : Equiv.Perm N.D} (hσ : σ ∈ N.monodromyGroup) (hd : InOrb d) :
      InOrb (σ d) := let ⟨g, hg⟩ := hd; ⟨⟨_, hσ⟩ * g, by rw [mul_smul, hg]; rfl⟩
  have hstep_bdy (i : Fin 3)
      (hi : InOrb (inlN ⟨M₁.edgeRev ((M₁.facePerm ^ (i - 1).1) a₀),
        ha_no _ (M₁.faceOf_pow_facePerm _ a₀)⟩)) :
      InOrb (inlN ⟨M₁.edgeRev ((M₁.facePerm ^ i.1) a₀),
        ha_no _ (M₁.faceOf_pow_facePerm _ a₀)⟩) := by
    have hpre : M₁.faceOf (M₁.facePerm (M₁.edgeRev ((M₁.facePerm ^ i.1) a₀))) ≠ M₁.faceOf a₀ := by
      rw [M₁.faceOf_facePerm]; exact ha_no _ (M₁.faceOf_pow_facePerm _ a₀)
    have hvpre : M₁.vertexOf (M₁.facePerm (M₁.edgeRev ((M₁.facePerm ^ i.1) a₀))) =
        M₁.vertexOf ((M₁.facePerm ^ i.1) a₀) := by
      rw [M₁.facePerm_edgeRev]; exact (M₁.vertexOf_eq_vertexOf_iff.mpr ⟨-1, by simp⟩).symm
    obtain ⟨k, hk⟩ := M₁.rot_chain_avoiding N.rot ha ha_no ha_v inlN
      (fun _ hx ↦ rot_faceSum_inl_ne M₁ M₂ hx) i ⟨_, hpre⟩ hvpre
    have heq : inlN ⟨M₁.rot ((M₁.facePerm ^ i.1) a₀), by
          rw [M₁.rot_apply_eq, M₁.facePerm_inv_faceTri ha]
          exact ha_no _ (M₁.faceOf_pow_facePerm _ a₀)⟩ =
        inlN ⟨M₁.edgeRev ((M₁.facePerm ^ (i - 1).1) a₀),
          ha_no _ (M₁.faceOf_pow_facePerm _ a₀)⟩ :=
      congrArg inlN (Subtype.ext ((M₁.rot_apply_eq _).trans
        (congrArg M₁.edgeRev (M₁.facePerm_inv_faceTri ha i))))
    have h1 : InOrb (inlN ⟨M₁.facePerm (M₁.edgeRev ((M₁.facePerm ^ i.1) a₀)), hpre⟩) := by
      rw [← hk]; exact hstep (zpow_mem N.rot_mem_monodromyGroup k) (heq.symm ▸ hi)
    have h2 := hstep (inv_mem N.facePerm_mem_monodromyGroup) h1
    have hfp : N.facePerm⁻¹ (inlN ⟨M₁.facePerm (M₁.edgeRev ((M₁.facePerm ^ i.1) a₀)), hpre⟩) =
        inlN ⟨M₁.edgeRev ((M₁.facePerm ^ i.1) a₀), ha_no _ (M₁.faceOf_pow_facePerm _ a₀)⟩ := by
      apply N.facePerm.injective; rw [perm_apply_inv]
      dsimp only [N, inlN]; rw [facePerm_faceSum_inl]
    rwa [hfp] at h2
  have ha0 : InOrb (inlN ⟨M₁.edgeRev ((M₁.facePerm ^ (0 : Fin 3).1) a₀),
      ha_no _ (M₁.faceOf_pow_facePerm _ a₀)⟩) := ⟨1, one_smul _ _⟩
  have ha1 := hstep_bdy 1 (by simpa using ha0)
  have ha2 := hstep_bdy 2 (by simpa using ha1)
  have hha : ∀ i : Fin 3, InOrb (inlN ⟨M₁.edgeRev ((M₁.facePerm ^ i.1) a₀),
      ha_no _ (M₁.faceOf_pow_facePerm _ a₀)⟩) := fun i ↦ by fin_cases i <;> assumption
  have hhb : ∀ j : Fin 3, InOrb (Sum.inr ⟨M₂.edgeRev ((M₂.facePerm ^ j.1) b₀),
      hb_no _ (M₂.faceOf_pow_facePerm _ b₀)⟩) := fun j ↦ by
    have h := hstep N.edgeRev_mem_monodromyGroup (hha (-j))
    have hev : N.edgeRev (inlN ⟨M₁.edgeRev ((M₁.facePerm ^ (-j).1) a₀),
        ha_no _ (M₁.faceOf_pow_facePerm _ a₀)⟩) =
        Sum.inr ⟨M₂.edgeRev ((M₂.facePerm ^ j.1) b₀), hb_no _ (M₂.faceOf_pow_facePerm _ b₀)⟩ := by
      dsimp only [N, inlN]; rw [edgeRev_faceSum_inl_eq M₁ M₂ (i := -j) (M₁.edgeRev_apply_apply _)]
      exact congrArg Sum.inr (Subtype.ext (congrArg M₂.edgeRev
        (congrArg (fun k : Fin 3 ↦ (M₂.facePerm ^ k.1) b₀) (neg_neg j))))
    rwa [hev] at h
  have hleft := M₁.monodromy_fill_avoiding ha ha_no hc₁ InOrb
    (fun _ h ↦ hstep N.facePerm_mem_monodromyGroup h)
    (fun _ h ↦ hstep N.edgeRev_mem_monodromyGroup h)
    inlN (fun _ ↦ facePerm_faceSum_inl M₁ M₂ _) (fun _ hx ↦ edgeRev_faceSum_inl_ne M₁ M₂ hx) hha
  have hright := M₂.monodromy_fill_avoiding hb hb_no hc₂ InOrb
    (fun _ h ↦ hstep N.facePerm_mem_monodromyGroup h)
    (fun _ h ↦ hstep N.edgeRev_mem_monodromyGroup h)
    Sum.inr (fun _ ↦ facePerm_faceSum_inr M₁ M₂ _)
    (fun _ hy ↦ edgeRev_faceSum_inr_ne M₁ M₂ hy) hhb
  exact isConnected_of_reach N d₀ fun u ↦ by rcases u with x | y; exacts [hleft x, hright y]

/-- Vertex count, genus additivity, and exact vertex degrees for the connected face sum
`M₁.faceSum M₂ a₀ b₀` when both glued triangles have three pairwise distinct vertices:
`M₁.vertexOf a₁` merges with `M₂.vertexOf b₀`, `M₁.vertexOf a₀` with `M₂.vertexOf b₁`,
`M₁.vertexOf a₂` with `M₂.vertexOf b₂` (each of degree `deg₁ + deg₂ - 2`), and every other vertex
retains its exact degree. -/
theorem vertexCount_and_degrees_faceSum {a₀ : M₁.D} {b₀ : M₂.D}
    (ha : M₁.faceDegree (M₁.faceOf a₀) = 3) (hb : M₂.faceDegree (M₂.faceOf b₀) = 3)
    (ha_no : ∀ x : M₁.D, M₁.faceOf x = M₁.faceOf a₀ → M₁.faceOf (M₁.edgeRev x) ≠ M₁.faceOf a₀)
    (hb_no : ∀ y : M₂.D, M₂.faceOf y = M₂.faceOf b₀ → M₂.faceOf (M₂.edgeRev y) ≠ M₂.faceOf b₀)
    (ha_v : Function.Injective fun i : Fin 3 ↦ M₁.vertexOf ((M₁.facePerm ^ i.1) a₀))
    (hb_v : Function.Injective fun j : Fin 3 ↦ M₂.vertexOf ((M₂.facePerm ^ j.1) b₀)) :
    let N := M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no
    let a₁ := M₁.facePerm a₀; let a₂ := M₁.facePerm a₁
    let b₁ := M₂.facePerm b₀; let b₂ := M₂.facePerm b₁
    N.vertexCount + 3 = M₁.vertexCount + M₂.vertexCount ∧
      (M₁.IsConnected → M₂.IsConnected → N.genus = M₁.genus + M₂.genus) ∧
      ∃ e : N.Vertex ≃ M₁.Vertex ⊕
        {w : M₂.Vertex // w ≠ M₂.vertexOf b₀ ∧ w ≠ M₂.vertexOf b₁ ∧ w ≠ M₂.vertexOf b₂},
        N.vertexDegree (e.symm (Sum.inl (M₁.vertexOf a₁))) =
          M₁.vertexDegree (M₁.vertexOf a₁) + M₂.vertexDegree (M₂.vertexOf b₀) - 2 ∧
        N.vertexDegree (e.symm (Sum.inl (M₁.vertexOf a₀))) =
          M₁.vertexDegree (M₁.vertexOf a₀) + M₂.vertexDegree (M₂.vertexOf b₁) - 2 ∧
        N.vertexDegree (e.symm (Sum.inl (M₁.vertexOf a₂))) =
          M₁.vertexDegree (M₁.vertexOf a₂) + M₂.vertexDegree (M₂.vertexOf b₂) - 2 ∧
        (∀ u : M₁.Vertex, u ≠ M₁.vertexOf a₀ → u ≠ M₁.vertexOf a₁ → u ≠ M₁.vertexOf a₂ →
          N.vertexDegree (e.symm (Sum.inl u)) = M₁.vertexDegree u) ∧
        (∀ w, N.vertexDegree (e.symm (Sum.inr w)) = M₂.vertexDegree w.1) := by
  dsimp only; let N := M₁.faceSum M₂ a₀ b₀ ha hb ha_no hb_no
  let aV : Fin 3 → M₁.Vertex := fun i ↦ M₁.vertexOf ((M₁.facePerm ^ i.1) a₀)
  let bV : Fin 3 → M₂.Vertex := fun j ↦ M₂.vertexOf ((M₂.facePerm ^ j.1) b₀)
  let partner : Fin 3 → Fin 3 := ![1, 0, 2]
  have hp_inv (i : Fin 3) : partner (partner i) = i := by fin_cases i <;> rfl
  let V₂' := {w : M₂.Vertex // w ≠ M₂.vertexOf b₀ ∧ w ≠ M₂.vertexOf (M₂.facePerm b₀) ∧
    w ≠ M₂.vertexOf (M₂.facePerm (M₂.facePerm b₀))}
  let swapV (w : M₂.Vertex) : M₁.Vertex ⊕ V₂' :=
    if h0 : w = bV 0 then Sum.inl (aV 1) else if h1 : w = bV 1 then Sum.inl (aV 0)
    else if h2 : w = bV 2 then Sum.inl (aV 2) else Sum.inr ⟨w, h0, by simpa [bV] using h1,
      by simpa [bV, pow_succ', Equiv.Perm.mul_apply] using h2⟩
  let toV : N.D → M₁.Vertex ⊕ V₂'
    | Sum.inl x => Sum.inl (M₁.vertexOf x.1) | Sum.inr y => swapV (M₂.vertexOf y.1)
  have hswap_b (j : Fin 3) : swapV (bV j) = Sum.inl (aV (partner j)) := by
    have hne01 : bV 1 ≠ bV 0 := fun h ↦ absurd (hb_v h) (by decide)
    have hne02 : bV 2 ≠ bV 0 := fun h ↦ absurd (hb_v h) (by decide)
    have hne12 : bV 2 ≠ bV 1 := fun h ↦ absurd (hb_v h) (by decide)
    match j with
    | 0 => simp [swapV, partner]
    | 1 => simp [swapV, partner, hne01]
    | 2 => simp [swapV, partner, hne02, hne12]
  have hswap_inl (w : M₂.Vertex) (u : M₁.Vertex) :
      swapV w = Sum.inl u ↔ ∃ j : Fin 3, w = bV j ∧ u = aV (partner j) := by
    refine ⟨fun h ↦ ?_, fun ⟨j, hj, hu⟩ ↦ hj ▸ hu ▸ hswap_b j⟩
    dsimp only [swapV] at h; split_ifs at h with c0 c1 c2
    exacts [⟨0, c0, (Sum.inl.inj h).symm⟩, ⟨1, c1, (Sum.inl.inj h).symm⟩,
      ⟨2, c2, (Sum.inl.inj h).symm⟩]
  have hswap_inj : Function.Injective swapV := fun w₁ w₂ h ↦ by
    by_cases hs : ∃ u, swapV w₁ = Sum.inl u
    · obtain ⟨u, hu⟩ := hs; obtain ⟨j₁, hj₁, hu₁⟩ := (hswap_inl w₁ u).mp hu
      obtain ⟨j₂, hj₂, hu₂⟩ := (hswap_inl w₂ u).mp (h.symm.trans hu)
      have hj : j₁ = j₂ := by simpa [hp_inv] using congrArg partner (ha_v (hu₁.symm.trans hu₂))
      rw [hj₁, hj₂, hj]
    · have hw1 : w₁ ≠ bV 0 ∧ w₁ ≠ bV 1 ∧ w₁ ≠ bV 2 :=
        ⟨fun e ↦ hs ⟨_, e ▸ hswap_b 0⟩, fun e ↦ hs ⟨_, e ▸ hswap_b 1⟩,
          fun e ↦ hs ⟨_, e ▸ hswap_b 2⟩⟩
      have hw2 : w₂ ≠ bV 0 ∧ w₂ ≠ bV 1 ∧ w₂ ≠ bV 2 :=
        ⟨fun e ↦ hs ⟨_, h.trans (e ▸ hswap_b 0)⟩, fun e ↦ hs ⟨_, h.trans (e ▸ hswap_b 1)⟩,
          fun e ↦ hs ⟨_, h.trans (e ▸ hswap_b 2)⟩⟩
      simp only [swapV, hw1.1, hw1.2.1, hw1.2.2, hw2.1, hw2.2.1, hw2.2.2, ↓reduceDIte] at h
      exact congrArg Subtype.val (Sum.inr.inj h)
  have hrot_a (i : Fin 3) :
      M₁.edgeRev ((M₁.facePerm ^ i.1) a₀) = M₁.rot ((M₁.facePerm ^ (i + 1).1) a₀) := by
    rw [← M₁.facePerm_faceTri ha i, M₁.rot_facePerm]
  have hrot_b (j : Fin 3) :
      M₂.edgeRev ((M₂.facePerm ^ j.1) b₀) = M₂.rot ((M₂.facePerm ^ (j + 1).1) b₀) := by
    rw [← M₂.facePerm_faceTri hb j, M₂.rot_facePerm]
  have htoV_rot : ∀ d : N.D, toV (N.rot d) = toV d := by
    rintro (x | y) <;> dsimp only [N]
    · by_cases hm : M₁.faceOf (M₁.rot x.1) = M₁.faceOf a₀
      · obtain ⟨i, hi⟩ := (M₁.mem_faceTri_iff_exists ha _).mp hm
        rw [rot_faceSum_inl_eq M₁ M₂ hi]
        have hx : M₁.vertexOf x.1 = aV i := by rw [← M₁.vertexOf_rot x.1, hi]
        have hb' : M₂.vertexOf (M₂.edgeRev ((M₂.facePerm ^ (-i).1) b₀)) = bV (-i + 1) := by
          rw [hrot_b (-i), M₂.vertexOf_rot]
        change swapV _ = Sum.inl (M₁.vertexOf x.1)
        rw [hb', hx, hswap_b, show partner (-i + 1) = i from by fin_cases i <;> rfl]
      · rw [rot_faceSum_inl_ne M₁ M₂ hm]; exact congrArg Sum.inl (M₁.vertexOf_rot x.1)
    · by_cases hm : M₂.faceOf (M₂.rot y.1) = M₂.faceOf b₀
      · obtain ⟨j, hj⟩ := (M₂.mem_faceTri_iff_exists hb _).mp hm
        rw [rot_faceSum_inr_eq M₁ M₂ hj]
        have hy : M₂.vertexOf y.1 = bV j := by rw [← M₂.vertexOf_rot y.1, hj]
        have ha' : M₁.vertexOf (M₁.edgeRev ((M₁.facePerm ^ (-j).1) a₀)) = aV (-j + 1) := by
          rw [hrot_a (-j), M₁.vertexOf_rot]
        change Sum.inl _ = swapV (M₂.vertexOf y.1)
        rw [ha', hy, hswap_b, show (-j + 1 : Fin 3) = partner j from by fin_cases j <;> rfl]
      · rw [rot_faceSum_inr_ne M₁ M₂ hm]; exact congrArg swapV (M₂.vertexOf_rot y.1)
  have hbridge (i : Fin 3) : N.rot.SameCycle
      (Sum.inl ⟨M₁.rot ((M₁.facePerm ^ i.1) a₀), by
        rw [M₁.rot_apply_eq, M₁.facePerm_inv_faceTri ha]
        exact ha_no _ (M₁.faceOf_pow_facePerm _ a₀)⟩)
      (Sum.inr ⟨M₂.rot ((M₂.facePerm ^ (partner i).1) b₀), by
        rw [M₂.rot_apply_eq, M₂.facePerm_inv_faceTri hb]
        exact hb_no _ (M₂.faceOf_pow_facePerm _ b₀)⟩) := by
    have hpre : M₁.faceOf (M₁.rot⁻¹ ((M₁.facePerm ^ i.1) a₀)) ≠ M₁.faceOf a₀ := by
      rw [← M₁.facePerm_edgeRev, M₁.faceOf_facePerm]; exact ha_no _ (M₁.faceOf_pow_facePerm _ a₀)
    refine (M₁.rot_chain_avoiding N.rot ha ha_no ha_v Sum.inl
      (fun _ hx ↦ rot_faceSum_inl_ne M₁ M₂ hx) i ⟨_, hpre⟩
      (M₁.vertexOf_eq_vertexOf_iff.mpr ⟨-1, by simp⟩).symm).trans ⟨1, ?_⟩
    have hrot_i : M₁.rot (M₁.rot⁻¹ ((M₁.facePerm ^ i.1) a₀)) = (M₁.facePerm ^ i.1) a₀ := by simp
    rw [zpow_one]; dsimp only [N]; rw [rot_faceSum_inl_eq M₁ M₂ hrot_i]
    refine congrArg Sum.inr (Subtype.ext ?_); dsimp only; rw [hrot_b (-i)]
    congr 2; fin_cases i <;> rfl
  have hcanon (i : Fin 3) (d : N.D) (hd : toV d = Sum.inl (aV i)) :
      N.rot.SameCycle (Sum.inl ⟨M₁.rot ((M₁.facePerm ^ i.1) a₀), by
        rw [M₁.rot_apply_eq, M₁.facePerm_inv_faceTri ha]
        exact ha_no _ (M₁.faceOf_pow_facePerm _ a₀)⟩) d := by
    rcases d with x | y
    · exact M₁.rot_chain_avoiding N.rot ha ha_no ha_v Sum.inl
        (fun _ hx ↦ rot_faceSum_inl_ne M₁ M₂ hx) i x (Sum.inl.inj hd)
    · obtain ⟨j, hj, hu⟩ := (hswap_inl _ _).mp hd
      have hji : j = partner i := by simpa [hp_inv] using congrArg partner (ha_v hu.symm)
      exact (hbridge i).trans (M₂.rot_chain_avoiding N.rot hb hb_no hb_v Sum.inr
        (fun _ hy ↦ rot_faceSum_inr_ne M₁ M₂ hy) (partner i) y (hji ▸ hj))
  let e : N.Vertex ≃ M₁.Vertex ⊕ V₂' := vertexEquivOf N toV htoV_rot (fun d₁ d₂ hEq ↦ by
    by_cases hc : ∃ i : Fin 3, toV d₁ = Sum.inl (aV i)
    · obtain ⟨i, hi⟩ := hc; exact (hcanon i d₁ hi).symm.trans (hcanon i d₂ (hEq ▸ hi))
    · have hnot : ∀ i : Fin 3, toV d₁ ≠ Sum.inl (aV i) := fun i h ↦ hc ⟨i, h⟩
      rcases d₁ with x₁ | y₁ <;> rcases d₂ with x₂ | y₂
      · exact M₁.rot_untouched_sameCycle N.rot ha Sum.inl
          (fun _ hx ↦ rot_faceSum_inl_ne M₁ M₂ hx) x₁ x₂ (Sum.inl.inj hEq)
          (fun i h ↦ hnot i (by simpa [toV, aV] using h))
      · obtain ⟨j, _, hu⟩ := (hswap_inl _ _).mp hEq.symm
        exact absurd (congrArg Sum.inl hu) (hnot (partner j))
      · obtain ⟨j, _, hu⟩ := (hswap_inl _ _).mp hEq
        exact absurd (hEq.trans (congrArg Sum.inl hu)) (hnot (partner j))
      · exact M₂.rot_untouched_sameCycle N.rot hb Sum.inr
          (fun _ hy ↦ rot_faceSum_inr_ne M₁ M₂ hy) y₁ y₂ (hswap_inj hEq)
          (fun j h ↦ hnot (partner j) (by dsimp only [toV]; rw [h, hswap_b])))
    (by
      rintro (u | ⟨w, hw0, hw1, hw2⟩)
      · by_cases hu : ∃ i : Fin 3, u = aV i
        · obtain ⟨i, rfl⟩ := hu
          refine ⟨Sum.inl ⟨M₁.rot ((M₁.facePerm ^ i.1) a₀), ?_⟩,
            by simp [toV, aV, M₁.vertexOf_rot]⟩
          rw [M₁.rot_apply_eq, M₁.facePerm_inv_faceTri ha]
          exact ha_no _ (M₁.faceOf_pow_facePerm _ a₀)
        · obtain ⟨x, rfl⟩ := M₁.vertexOf_surjective u
          have hx : M₁.faceOf x ≠ M₁.faceOf a₀ := fun hm ↦ by
            obtain ⟨i, hi⟩ := (M₁.mem_faceTri_iff_exists ha x).mp hm; exact hu ⟨i, by rw [hi]⟩
          exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
      · obtain ⟨y, rfl⟩ := M₂.vertexOf_surjective w
        have hy : M₂.faceOf y ≠ M₂.faceOf b₀ := fun hm ↦ by
          rcases (M₂.mem_faceTri_iff hb y).mp hm with rfl | rfl | rfl
          exacts [hw0 rfl, hw1 rfl, hw2 rfl]
        have hw1' : M₂.vertexOf y ≠ bV 1 := by simpa [bV] using hw1
        have hw2' : M₂.vertexOf y ≠ bV 2 := by
          simpa [bV, pow_succ', Equiv.Perm.mul_apply] using hw2
        exact ⟨Sum.inr ⟨y, hy⟩, by
          simp [toV, swapV, show M₂.vertexOf y ≠ bV 0 from hw0, hw1', hw2']⟩)
  have hcardV₂' : Fintype.card V₂' + 3 = M₂.vertexCount := by
    rw [M₂.vertexCount_def]
    let S : Finset M₂.Vertex := {bV 0, bV 1, bV 2}
    have hS : S.card = 3 := by
      rw [Finset.card_insert_of_notMem (by
          intro h; rcases Finset.mem_insert.mp h with h | h
          exacts [absurd h (hb_v.ne (by decide)),
            absurd (Finset.mem_singleton.mp h) (hb_v.ne (by decide))]),
        Finset.card_pair (hb_v.ne (by decide : (1 : Fin 3) ≠ 2))]
    have hV₂' : Fintype.card V₂' = (Finset.univ \ S).card := by
      rw [Fintype.card_subtype]; congr 1; ext w
      simp [S, bV, pow_succ', Equiv.Perm.mul_apply]
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, hS, ← hV₂'] at hadd; exact hadd
  have hV : N.vertexCount + 3 = M₁.vertexCount + M₂.vertexCount := by
    have : N.vertexCount = M₁.vertexCount + Fintype.card V₂' := by
      rw [N.vertexCount_def, M₁.vertexCount_def, Fintype.card_congr e, Fintype.card_sum]
    omega
  have hgenus : M₁.IsConnected → M₂.IsConnected → N.genus = M₁.genus + M₂.genus :=
      fun hc₁ hc₂ ↦ by
    have hχN := (M₁.isConnected_faceSum M₂ ha hb ha_no hb_no ha_v hc₁ hc₂).two_sub_two_mul_genus
    have hχ1 := hc₁.two_sub_two_mul_genus; have hχ2 := hc₂.two_sub_two_mul_genus
    have hF := M₁.faceCount_faceSum M₂ ha hb ha_no hb_no
    have hE := M₁.edgeCount_faceSum M₂ ha hb ha_no hb_no
    dsimp only [N] at hV ⊢; rw [eulerChar_def] at hχN hχ1 hχ2; omega
  have hdeg_split (t : M₁.Vertex ⊕ V₂') : N.vertexDegree (e.symm t) =
      (Finset.univ.filter fun x : {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀} ↦
        toV (Sum.inl x) = t).card +
      (Finset.univ.filter fun y : {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀} ↦
        toV (Sum.inr y) = t).card := by
    rw [N.vertexDegree_def, show (Finset.univ.filter fun d : N.D ↦ N.vertexOf d = e.symm t) =
      Finset.univ.filter fun d : N.D ↦ toV d = t from by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact e.eq_symm_apply]
    exact card_filter_sum toV t
  have hmerge (i : Fin 3) : N.vertexDegree (e.symm (Sum.inl (aV i))) =
      M₁.vertexDegree (aV i) + M₂.vertexDegree (bV (partner i)) - 2 := by
    rw [hdeg_split]
    have hL := M₁.card_filter_vertex_sub ha ha_v i
    have hR := M₂.card_filter_vertex_sub hb hb_v (partner i)
    have heqL : (Finset.univ.filter fun x : {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀} ↦
        toV (Sum.inl x) = Sum.inl (aV i)) =
        Finset.univ.filter fun x ↦ M₁.vertexOf x.1 = aV i := by ext x; simp [toV]
    have heqR : (Finset.univ.filter fun y : {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀} ↦
        toV (Sum.inr y) = Sum.inl (aV i)) =
        Finset.univ.filter fun y ↦ M₂.vertexOf y.1 = bV (partner i) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, toV, hswap_inl]
      refine ⟨fun ⟨j, hj, hu⟩ ↦ ?_, fun hy ↦ ⟨partner i, hy, by rw [hp_inv]⟩⟩
      have hji : j = partner i := by simpa [hp_inv] using congrArg partner (ha_v hu.symm)
      exact hji ▸ hj
    have hp1 := M₁.vertexDegree_pos (aV i); have hp2 := M₂.vertexDegree_pos (bV (partner i))
    rw [heqL, heqR]; dsimp only [aV, bV] at *; omega
  refine ⟨hV, hgenus, e, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [aV, bV, partner] using hmerge 1
  · simpa [aV, bV, partner] using hmerge 0
  · simpa [aV, bV, partner, pow_succ', Equiv.Perm.mul_apply] using hmerge 2
  · intro u hu0 hu1 hu2; rw [hdeg_split]
    have hR : (Finset.univ.filter fun y : {y : M₂.D // M₂.faceOf y ≠ M₂.faceOf b₀} ↦
        toV (Sum.inr y) = Sum.inl u).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro y _
      change swapV (M₂.vertexOf y.1) ≠ Sum.inl u; rw [ne_eq, hswap_inl]
      rintro ⟨j, _, rfl⟩; fin_cases j
      exacts [hu1 (by simp [aV, partner]), hu0 (by simp [aV, partner]),
        hu2 (by simp [aV, partner, pow_succ', Equiv.Perm.mul_apply])]
    rw [hR, add_zero, M₁.vertexDegree_def]
    refine Finset.card_nbij (fun x ↦ x.1)
      (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Sum.inl.inj (Finset.mem_filter.mp hx).2⟩))
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    have hnot : M₁.faceOf x ≠ M₁.faceOf a₀ := fun hm ↦ by
      rcases (M₁.mem_faceTri_iff ha x).mp hm with rfl | rfl | rfl
      exacts [hu0 hx.2.symm, hu1 hx.2.symm, hu2 hx.2.symm]
    exact ⟨⟨x, hnot⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, congrArg Sum.inl hx.2⟩), rfl⟩
  · intro w; rw [hdeg_split]
    have hL : (Finset.univ.filter fun x : {x : M₁.D // M₁.faceOf x ≠ M₁.faceOf a₀} ↦
        toV (Sum.inl x) = Sum.inr w).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x _; simp [toV]
    have hw1 : w.1 ≠ bV 1 := by simpa [bV] using w.2.2.1
    have hw2 : w.1 ≠ bV 2 := by simpa [bV, pow_succ', Equiv.Perm.mul_apply] using w.2.2.2
    rw [hL, zero_add, M₂.vertexDegree_def]
    refine Finset.card_nbij (fun y ↦ y.1) (fun y hy ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hy
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hswap_inj (by
        dsimp only [toV] at hy; rw [hy.2]
        simp [swapV, show w.1 ≠ bV 0 from w.2.1, hw1, hw2])⟩)
    · rw [Finset.mem_coe, Finset.mem_filter] at hy
      have hnot : M₂.faceOf y ≠ M₂.faceOf b₀ := fun hm ↦ by
        rcases (M₂.mem_faceTri_iff hb y).mp hm with rfl | rfl | rfl
        exacts [w.2.1 hy.2.symm, w.2.2.1 hy.2.symm, w.2.2.2 hy.2.symm]
      exact ⟨⟨y, hnot⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change swapV (M₂.vertexOf y) = Sum.inr w
        simp [swapV, hy.2, show w.1 ≠ bV 0 from w.2.1, hw1, hw2]⟩), rfl⟩

end FaceSum

end PaperLib.RibbonGraph
