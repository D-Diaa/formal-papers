module

public import PaperLib.Geometry.CirclePacking.Basic

import PaperLib.Combinatorics.RibbonGraph.Contraction
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap

/-!
# Combinatorial Euler Face-Counting Bound for Triangulations with Boundary

Proves the combinatorial Euler face-counting lower bound required by Thurston's hyperbolic circle
packing theorem: in any finite combinatorial triangulation with boundary `(M, d_out)`, every
nonempty set $A$ of interior vertices touches at least $2|A| + 1$ inner triangular faces.

The proof operates directly on the dart set `G.Dart` via edge-deletion invariance of the genus-zero
dart Euler characteristic (`TauCeti.dartEulerChar`) from
`PaperLib.Combinatorics.RibbonGraph.Contraction`.

## Main results

* `PaperLib.CirclePacking.innerFaceCount_touching_ge`: for any nonempty finset `A` of interior
  vertices in a finite triangulation with boundary `(M, d_out)`, the number of inner faces touching
  `A` is at least `2 * A.card + 1`.

## References

* W. P. Thurston (1978--1980), *The Geometry and Topology of Three-Manifolds*, Chapter 13
  (Theorem 13.6.2).
* K. Stephenson (2005), *Introduction to Circle Packing: The Theory of Discrete Analytic
  Functions*, Cambridge University Press, Chapter 6 (ISBN `978-0-521-82356-2`).
-/

public section

namespace PaperLib.CirclePacking

open SimpleGraph Equiv Equiv.Perm

section CombinatorialEuler

private lemma mem_orbit_iff_deleteInvolution {X : Type*} [DecidableEq X]
    {ρ α : Perm X} (hα : Function.Involutive α) (x y : X) :
    let H := Subgroup.closure ({ρ, α} : Set (Perm X))
    let H' := Subgroup.closure ({ρ, TauCeti.deleteInvolution α x} : Set (Perm X))
    ∀ g ∈ H', ∀ w : X, w ∈ MulAction.orbit H y ↔ (g : Perm X) w ∈ MulAction.orbit H y := by
  intro H H' g hg
  induction hg using Subgroup.closure_induction with
  | mem k hk =>
    intro w
    rcases hk with hk | hk
    · rw [hk]
      constructor
      · rintro ⟨h, hh⟩
        refine ⟨⟨ρ, Subgroup.subset_closure (by simp)⟩ * h, ?_⟩
        change ρ ((h : Perm X) y) = ρ w
        have h' : (h : Perm X) y = w := hh
        rw [h']
      · rintro ⟨h, hh⟩
        refine ⟨⟨ρ⁻¹, inv_mem (Subgroup.subset_closure (by simp))⟩ * h, ?_⟩
        change ρ⁻¹ ((h : Perm X) y) = w
        have h' : (h : Perm X) y = ρ w := hh
        rw [h']; simp
    · rw [hk]
      have hact : ∀ z : X, TauCeti.deleteInvolution α x z ∈ MulAction.orbit H y ↔
          z ∈ MulAction.orbit H y := by
        intro z
        by_cases hzx : z = x
        · rw [hzx, TauCeti.deleteInvolution_apply_self]
        · by_cases hzax : z = α x
          · rw [hzax, TauCeti.deleteInvolution_apply_partner hα]
          · rw [TauCeti.deleteInvolution_apply_of_ne hα hzx hzax]
            constructor
            · rintro ⟨h, hh⟩
              refine ⟨⟨α, Subgroup.subset_closure (by simp)⟩ * h, ?_⟩
              change α ((h : Perm X) y) = z
              have h' : (h : Perm X) y = α z := hh
              rw [h', hα z]
            · rintro ⟨h, hh⟩
              refine ⟨⟨α, Subgroup.subset_closure (by simp)⟩ * h, ?_⟩
              change α ((h : Perm X) y) = α z
              have h' : (h : Perm X) y = z := hh
              rw [h']
      exact (hact w).symm
  | one => intro w; rfl
  | mul a b _ _ iha ihb => intro w; exact (ihb w).trans (iha (b w))
  | inv a _ iha =>
    intro w
    have h := iha (a⁻¹ w)
    have hinv : a (a⁻¹ w) = w := Equiv.apply_symm_apply a w
    rw [hinv] at h
    exact h.symm

private lemma mem_orbit_iff_of_not_mem_endpoints {X : Type*} [DecidableEq X]
    {ρ α : Perm X} (hα : Function.Involutive α) (x y : X) :
    let H := Subgroup.closure ({ρ, α} : Set (Perm X))
    let H' := Subgroup.closure ({ρ, TauCeti.deleteInvolution α x} : Set (Perm X))
    x ∉ MulAction.orbit H' y → α x ∉ MulAction.orbit H' y →
    ∀ g ∈ H, ∀ w : X, w ∈ MulAction.orbit H' y ↔ (g : Perm X) w ∈ MulAction.orbit H' y := by
  intro H H' hnx hnax g hg
  induction hg using Subgroup.closure_induction with
  | mem k hk =>
    intro w
    rcases hk with hk | hk
    · rw [hk]
      constructor
      · rintro ⟨h, hh⟩
        refine ⟨⟨ρ, Subgroup.subset_closure (by simp)⟩ * h, ?_⟩
        change ρ ((h : Perm X) y) = ρ w
        have h' : (h : Perm X) y = w := hh
        rw [h']
      · rintro ⟨h, hh⟩
        refine ⟨⟨ρ⁻¹, inv_mem (Subgroup.subset_closure (by simp))⟩ * h, ?_⟩
        change ρ⁻¹ ((h : Perm X) y) = w
        have h' : (h : Perm X) y = ρ w := hh
        rw [h']; simp
    · rw [hk]
      constructor
      · intro hw
        have hwx : w ≠ x := fun h ↦ hnx (h ▸ hw)
        have hwax : w ≠ α x := fun h ↦ hnax (h ▸ hw)
        obtain ⟨h, hh⟩ := hw
        have h' : (h : Perm X) y = w := hh
        rw [← TauCeti.deleteInvolution_apply_of_ne hα hwx hwax]
        refine ⟨⟨TauCeti.deleteInvolution α x, Subgroup.subset_closure (by simp)⟩ * h, ?_⟩
        change TauCeti.deleteInvolution α x ((h : Perm X) y) = _
        rw [h']
      · intro haw
        have hawx : α w ≠ x := fun h ↦ hnx (h ▸ haw)
        have hawax : α w ≠ α x := fun h ↦ hnax (h ▸ haw)
        obtain ⟨h, hh⟩ := haw
        have h' : (h : Perm X) y = α w := hh
        have hEq : w = TauCeti.deleteInvolution α x (α w) := by
          rw [TauCeti.deleteInvolution_apply_of_ne hα hawx hawax, hα w]
        rw [hEq]
        refine ⟨⟨TauCeti.deleteInvolution α x, Subgroup.subset_closure (by simp)⟩ * h, ?_⟩
        change TauCeti.deleteInvolution α x ((h : Perm X) y) = _
        rw [h']
  | one => intro w; rfl
  | mul a b _ _ iha ihb => intro w; exact (ihb w).trans (iha (b w))
  | inv a _ iha =>
    intro w
    have h := iha (a⁻¹ w)
    have hinv : a (a⁻¹ w) = w := Equiv.apply_symm_apply a w
    rw [hinv] at h
    exact h.symm

private lemma orbitCount_closure_deleteInvolution_le_add_one
    {X : Type*} [Finite X] [DecidableEq X] {ρ α : Perm X} (hα : Function.Involutive α) (x : X) :
    let H := Subgroup.closure ({ρ, α} : Set (Perm X))
    let H' := Subgroup.closure ({ρ, TauCeti.deleteInvolution α x} : Set (Perm X))
    Nat.card (MulAction.orbitRel.Quotient H' X) ≤
      Nat.card (MulAction.orbitRel.Quotient H X) + 1 := by
  let _ := Fintype.ofFinite X
  intro H H'
  let φ : MulAction.orbitRel.Quotient H' X → MulAction.orbitRel.Quotient H X :=
    Quotient.lift (fun y ↦ Quotient.mk (MulAction.orbitRel H X) y) fun a b hab ↦ by
      apply Quotient.sound
      obtain ⟨g, rfl⟩ := hab
      exact (mem_orbit_iff_deleteInvolution hα x b g.1 g.2 b).mp (MulAction.mem_orbit_self b)
  let qax : MulAction.orbitRel.Quotient H' X := Quotient.mk (MulAction.orbitRel H' X) (α x)
  have hinj : ∀ q₁ q₂ : {q : MulAction.orbitRel.Quotient H' X // q ≠ qax},
      φ q₁.1 = φ q₂.1 → q₁ = q₂ := by
    rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hφ
    apply Subtype.ext
    induction q₁ using Quotient.inductionOn with | _ y₁ =>
    induction q₂ using Quotient.inductionOn with | _ y₂ =>
    by_contra hne
    have hnax1 : α x ∉ MulAction.orbit H' y₁ := fun h ↦ hq₁ (Quotient.sound h).symm
    have hnax2 : α x ∉ MulAction.orbit H' y₂ := fun h ↦ hq₂ (Quotient.sound h).symm
    obtain ⟨g, hg⟩ := Quotient.exact hφ
    have hg' : (g : Perm X) y₂ = y₁ := hg
    by_cases hx1 : x ∈ MulAction.orbit H' y₁
    · have hnx2 : x ∉ MulAction.orbit H' y₂ := fun hx2 ↦
        hne ((Quotient.sound hx1).symm.trans (Quotient.sound hx2))
      have hmem : y₁ ∈ MulAction.orbit H' y₂ := by
        rw [← hg']
        exact (mem_orbit_iff_of_not_mem_endpoints hα x y₂ hnx2 hnax2 g.1 g.2 y₂).mp
          (MulAction.mem_orbit_self y₂)
      exact hne (Quotient.sound hmem)
    · have hmem : y₂ ∈ MulAction.orbit H' y₁ := by
        have hg_inv : (g⁻¹ : Perm X) y₁ = y₂ := by rw [← hg']; simp
        rw [← hg_inv]
        exact (mem_orbit_iff_of_not_mem_endpoints hα x y₁ hx1 hnax1 (g⁻¹).1 (g⁻¹).2 y₁).mp
          (MulAction.mem_orbit_self y₁)
      exact hne (Quotient.sound hmem).symm
  have hle : Nat.card {q : MulAction.orbitRel.Quotient H' X // q ≠ qax} ≤
      Nat.card (MulAction.orbitRel.Quotient H X) :=
    Nat.card_le_card_of_injective (fun q ↦ φ q.1) hinj
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient H' X)
  let _ := Classical.decEq (MulAction.orbitRel.Quotient H' X)
  have hcard : Nat.card {q : MulAction.orbitRel.Quotient H' X // q ≠ qax} + 1 =
      Nat.card (MulAction.orbitRel.Quotient H' X) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (Finset.univ.erase qax) (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 0 < Fintype.card (MulAction.orbitRel.Quotient H' X) :=
      Fintype.card_pos_iff.mpr ⟨qax⟩
    omega
  omega

private lemma orbitCount_closure_deleteInvolution_eq_of_mem_orbit
    {X : Type*} [DecidableEq X] {ρ α : Perm X} (hα : Function.Involutive α) {x : X}
    (hmem_ax : α x ∈ MulAction.orbit
      (Subgroup.closure ({ρ, TauCeti.deleteInvolution α x} : Set (Perm X))) x) :
    let H := Subgroup.closure ({ρ, α} : Set (Perm X))
    let H' := Subgroup.closure ({ρ, TauCeti.deleteInvolution α x} : Set (Perm X))
    Nat.card (MulAction.orbitRel.Quotient H' X) =
      Nat.card (MulAction.orbitRel.Quotient H X) := by
  intro H H'
  let φ : MulAction.orbitRel.Quotient H' X → MulAction.orbitRel.Quotient H X :=
    Quotient.lift (fun y ↦ Quotient.mk (MulAction.orbitRel H X) y) fun a b hab ↦ by
      apply Quotient.sound
      obtain ⟨g, rfl⟩ := hab
      exact (mem_orbit_iff_deleteInvolution hα x b g.1 g.2 b).mp (MulAction.mem_orbit_self b)
  have hsurj : Function.Surjective φ := fun q ↦ by
    induction q using Quotient.inductionOn with | _ y =>
    exact ⟨Quotient.mk _ y, rfl⟩
  have hinj : Function.Injective φ := fun q₁ q₂ hφ ↦ by
    induction q₁ using Quotient.inductionOn with | _ y₁ =>
    induction q₂ using Quotient.inductionOn with | _ y₂ =>
    by_contra hne
    obtain ⟨g, hg⟩ := Quotient.exact hφ
    have hg' : (g : Perm X) y₂ = y₁ := hg
    have hax_iff : ∀ y : X, α x ∈ MulAction.orbit H' y ↔ x ∈ MulAction.orbit H' y := by
      intro y
      obtain ⟨h, hh⟩ := hmem_ax
      have hh' : (h : Perm X) x = α x := hh
      constructor
      · rintro ⟨k, hk⟩
        have hk' : (k : Perm X) y = α x := hk
        refine ⟨h⁻¹ * k, ?_⟩
        change (h : Perm X)⁻¹ ((k : Perm X) y) = x
        rw [hk', ← hh']; simp
      · rintro ⟨k, hk⟩
        have hk' : (k : Perm X) y = x := hk
        refine ⟨h * k, ?_⟩
        change (h : Perm X) ((k : Perm X) y) = α x
        rw [hk', hh']
    by_cases hx1 : x ∈ MulAction.orbit H' y₁
    · have hnx2 : x ∉ MulAction.orbit H' y₂ := fun hx2 ↦
        hne ((Quotient.sound hx1).symm.trans (Quotient.sound hx2))
      have hnax2 : α x ∉ MulAction.orbit H' y₂ := fun h ↦ hnx2 ((hax_iff y₂).mp h)
      have hmem : y₁ ∈ MulAction.orbit H' y₂ := by
        rw [← hg']
        exact (mem_orbit_iff_of_not_mem_endpoints hα x y₂ hnx2 hnax2 g.1 g.2 y₂).mp
          (MulAction.mem_orbit_self y₂)
      exact hne (Quotient.sound hmem)
    · have hnax1 : α x ∉ MulAction.orbit H' y₁ := fun h ↦ hx1 ((hax_iff y₁).mp h)
      have hmem : y₂ ∈ MulAction.orbit H' y₁ := by
        have hg_inv : (g⁻¹ : Perm X) y₁ = y₂ := by rw [← hg']; simp
        rw [← hg_inv]
        exact (mem_orbit_iff_of_not_mem_endpoints hα x y₁ hx1 hnax1 (g⁻¹).1 (g⁻¹).2 y₁).mp
          (MulAction.mem_orbit_self y₁)
      exact hne (Quotient.sound hmem).symm
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)

private lemma mem_orbit_deleteInvolution_of_not_sameCycle_face
    {X : Type*} [Finite X] [DecidableEq X] {ρ α : Perm X} (hα : Function.Involutive α) {x : X}
    (hnot : ¬ (α * ρ).SameCycle x (α x)) :
    α x ∈ MulAction.orbit
      (Subgroup.closure ({ρ, TauCeti.deleteInvolution α x} : Set (Perm X))) x := by
  let H' := Subgroup.closure ({ρ, TauCeti.deleteInvolution α x} : Set (Perm X))
  let φ := α * ρ
  let k := Function.minimalPeriod φ x
  have hper_pt : x ∈ Function.periodicPts φ := φ.injective.mem_periodicPts x
  have hk_pos : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts hper_pt
  have hφ_k : (φ ^ k) x = x := by
    rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hstep : ∀ j : ℕ, j ≤ k - 1 → (φ ^ j) x ∈ MulAction.orbit H' x := by
    intro j hj
    induction j with
    | zero => simp [MulAction.mem_orbit_self]
    | succ j ih =>
      have hj_mem : (φ ^ j) x ∈ MulAction.orbit H' x := ih (by omega)
      set w := (φ ^ j) x
      have hρw_mem : ρ w ∈ MulAction.orbit H' x := by
        obtain ⟨g, hg⟩ := hj_mem
        have hg' : (g : Perm X) x = w := hg
        refine ⟨⟨ρ, Subgroup.subset_closure (by simp)⟩ * g, ?_⟩
        change ρ ((g : Perm X) x) = ρ w
        rw [hg']
      have hρw_ne_x : ρ w ≠ x := by
        intro heq
        have hsc : φ.SameCycle x (α x) := by
          refine ⟨((j + 1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, pow_succ', Perm.mul_apply]
          change α (ρ w) = α x
          rw [heq]
        exact hnot hsc
      have hρw_ne_ax : ρ w ≠ α x := by
        intro heq
        have hfix : (φ ^ (j + 1)) x = x := by
          rw [pow_succ', Perm.mul_apply]
          change α (ρ w) = x
          rw [heq, hα x]
        have hper : Function.IsPeriodicPt φ (j + 1) x := by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hfix
        have hle : k ≤ j + 1 := hper.minimalPeriod_le (by omega)
        omega
      obtain ⟨g, hg⟩ := hρw_mem
      have hg' : (g : Perm X) x = ρ w := hg
      rw [pow_succ', Perm.mul_apply]
      change α (ρ w) ∈ MulAction.orbit H' x
      rw [← TauCeti.deleteInvolution_apply_of_ne hα hρw_ne_x hρw_ne_ax]
      refine ⟨⟨TauCeti.deleteInvolution α x, Subgroup.subset_closure (by simp)⟩ * g, ?_⟩
      change TauCeti.deleteInvolution α x ((g : Perm X) x) = _
      rw [hg']
  have hlast : (φ ^ (k - 1)) x ∈ MulAction.orbit H' x := hstep (k - 1) le_rfl
  have heq_last : ρ ((φ ^ (k - 1)) x) = α x := by
    have h1 : α (ρ ((φ ^ (k - 1)) x)) = x := by
      change φ ((φ ^ (k - 1)) x) = x
      rw [← Perm.mul_apply, ← pow_succ', show k - 1 + 1 = k by omega]
      exact hφ_k
    calc ρ ((φ ^ (k - 1)) x) = α (α (ρ ((φ ^ (k - 1)) x))) := (hα _).symm
      _ = α x := congrArg α h1
  obtain ⟨g, hg⟩ := hlast
  have hg' : (g : Perm X) x = (φ ^ (k - 1)) x := hg
  rw [← heq_last]
  refine ⟨⟨ρ, Subgroup.subset_closure (by simp)⟩ * g, ?_⟩
  change ρ ((g : Perm X) x) = _
  rw [hg']

private lemma dartEulerChar_eq_two_mul_orbits_delete
    {X : Type*} [Fintype X] (ρ α α' : Perm X)
    (hα : Function.Involutive α) (hα' : Function.Involutive α')
    (hsub : ∀ d : X, α' d = α d ∨ α' d = d)
    (hchi : TauCeti.dartEulerChar ρ α =
      2 * (Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({ρ, α} : Set (Perm X))) X) : ℤ)) :
    TauCeti.dartEulerChar ρ α' =
      2 * (Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({ρ, α'} : Set (Perm X))) X) : ℤ) := by
  classical
  suffices h : ∀ (n : ℕ) (α : Perm X),
      TauCeti.involutionEdgeCount α = n →
      Function.Involutive α →
      (∀ d : X, α' d = α d ∨ α' d = d) →
      TauCeti.dartEulerChar ρ α =
        2 * (Nat.card (MulAction.orbitRel.Quotient
          (Subgroup.closure ({ρ, α} : Set (Perm X))) X) : ℤ) →
      TauCeti.dartEulerChar ρ α' =
        2 * (Nat.card (MulAction.orbitRel.Quotient
          (Subgroup.closure ({ρ, α'} : Set (Perm X))) X) : ℤ) from
    h (TauCeti.involutionEdgeCount α) α rfl hα hsub hchi
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α hn hα hsub hchi
    by_cases heq : α' = α
    · rwa [heq]
    · have hex : ∃ x : X, α' x ≠ α x := by
        by_contra hall; push Not at hall
        exact heq (Equiv.ext hall)
      obtain ⟨x, hx_ne⟩ := hex
      have hx_fix : α' x = x := (hsub x).resolve_left hx_ne
      have hαx_ne : α x ≠ x := fun h ↦ hx_ne (hx_fix.trans h.symm)
      have hαx_fix : α' (α x) = α x := by
        rcases hsub (α x) with h1 | h2
        · rw [hα x] at h1
          have h2 : α' (α' (α x)) = α' x := congrArg α' h1
          rw [hα' (α x), hx_fix] at h2
          exact (hαx_ne h2).elim
        · exact h2
      set α₁ := TauCeti.deleteInvolution α x
      have hα₁_inv : Function.Involutive α₁ := TauCeti.involutive_deleteInvolution hα x
      have hsub₁ : ∀ d : X, α' d = α₁ d ∨ α' d = d := by
        intro d
        by_cases hdx : d = x
        · right; rw [hdx]; exact hx_fix
        · by_cases hdax : d = α x
          · right; rw [hdax]; exact hαx_fix
          · rw [show α₁ d = α d from TauCeti.deleteInvolution_apply_of_ne hα hdx hdax]
            exact hsub d
      have hedge₁ : TauCeti.involutionEdgeCount α₁ < n := by
        have hstep : TauCeti.involutionEdgeCount α₁ + 1 = TauCeti.involutionEdgeCount α :=
          TauCeti.involutionEdgeCount_deleteInvolution (α := α) hαx_ne
        omega
      have hchi₁ : TauCeti.dartEulerChar ρ α₁ =
          2 * (Nat.card (MulAction.orbitRel.Quotient
            (Subgroup.closure ({ρ, α₁} : Set (Perm X))) X) : ℤ) := by
        by_cases hsc : (α * ρ).SameCycle x (α x)
        · have hde : TauCeti.dartEulerChar ρ α₁ = TauCeti.dartEulerChar ρ α + 2 :=
            TauCeti.dartEulerChar_delete_of_sameCycle_face (ρ := ρ) hαx_ne hsc
          have horb_le :
              Nat.card (MulAction.orbitRel.Quotient
                (Subgroup.closure ({ρ, α₁} : Set (Perm X))) X) ≤
              Nat.card (MulAction.orbitRel.Quotient
                (Subgroup.closure ({ρ, α} : Set (Perm X))) X) + 1 :=
            orbitCount_closure_deleteInvolution_le_add_one (ρ := ρ) hα x
          have hle_ub : TauCeti.dartEulerChar ρ α₁ ≤
              2 * (Nat.card (MulAction.orbitRel.Quotient
                (Subgroup.closure ({ρ, α₁} : Set (Perm X))) X) : ℤ) :=
            TauCeti.dartEulerChar_le_two_mul_orbits ρ α₁
          omega
        · have hde : TauCeti.dartEulerChar ρ α₁ = TauCeti.dartEulerChar ρ α :=
            TauCeti.dartEulerChar_delete_of_not_sameCycle_face (ρ := ρ) hsc
          have hmem := mem_orbit_deleteInvolution_of_not_sameCycle_face hα hsc
          have horb_eq :
              Nat.card (MulAction.orbitRel.Quotient
                (Subgroup.closure ({ρ, α₁} : Set (Perm X))) X) =
              Nat.card (MulAction.orbitRel.Quotient
                (Subgroup.closure ({ρ, α} : Set (Perm X))) X) :=
            orbitCount_closure_deleteInvolution_eq_of_mem_orbit hα hmem
          omega
      exact ih (TauCeti.involutionEdgeCount α₁) hedge₁ α₁ rfl hα₁_inv hsub₁ hchi₁

private lemma isPretransitive_planarMap_dart {V : Type*} {G : SimpleGraph V}
    (M : PlanarMap G) (hconn : G.Connected) :
    let H := Subgroup.closure ({M.rot, G.dartSymmPerm} : Set (Perm G.Dart))
    MulAction.IsPretransitive H G.Dart := by
  intro H
  refine ⟨fun d₁ d₂ ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected d₁.fst d₂.fst
  have hreach : ∀ {u v : V} (q : G.Walk u v) (e₁ e₂ : G.Dart),
      e₁.fst = u → e₂.fst = v → ∃ g : H, g • e₁ = e₂ := by
    intro u v q
    induction q with
    | nil =>
      intro e₁ e₂ h1 h2
      have hsc := M.sameCycle_of_fst_eq e₁ e₂ (h1.trans h2.symm)
      obtain ⟨k, hk⟩ := hsc
      exact ⟨⟨M.rot ^ k, zpow_mem (Subgroup.subset_closure (by simp)) k⟩, hk⟩
    | @cons u w v huw q ih =>
      intro e₁ e₂ h1 h2
      let e_step : G.Dart := ⟨(u, w), huw⟩
      obtain ⟨g₁, hg₁⟩ : ∃ g : H, g • e₁ = e_step := by
        have hsc := M.sameCycle_of_fst_eq e₁ e_step h1
        obtain ⟨k, hk⟩ := hsc
        exact ⟨⟨M.rot ^ k, zpow_mem (Subgroup.subset_closure (by simp)) k⟩, hk⟩
      have hg₁' : (g₁ : Perm G.Dart) e₁ = e_step := hg₁
      obtain ⟨g₂, hg₂⟩ := ih e_step.symm e₂ rfl h2
      have hg₂' : (g₂ : Perm G.Dart) e_step.symm = e₂ := hg₂
      refine ⟨g₂ * ⟨G.dartSymmPerm, Subgroup.subset_closure (by simp)⟩ * g₁, ?_⟩
      change (g₂ : Perm G.Dart) (G.dartSymmPerm ((g₁ : Perm G.Dart) e₁)) = e₂
      rw [hg₁']
      exact hg₂'
  exact hreach p d₁ d₂ rfl rfl

/-- **Combinatorial Euler face-counting lower bound**: in any finite triangulation with boundary
`(M, d_out)`, every nonempty set `A` of interior vertices touches at least `2 * |A| + 1` inner
triangular faces. -/
theorem innerFaceCount_touching_ge {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (d_out : G.Dart) (hT : PlanarPacking.IsTriangulationWithBoundary M d_out)
    (A : Finset V) (hAne : A.Nonempty) (hAint : ∀ v ∈ A, ¬ onOuter M d_out v) :
    2 * A.card + 1 ≤
      Nat.card {q : Quotient (SameCycle.setoid M.facePerm) //
        ∃ d : G.Dart, Quotient.mk (SameCycle.setoid M.facePerm) d = q ∧ d.fst ∈ A} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let _ : Fintype (Quotient (SameCycle.setoid M.facePerm)) :=
    Fintype.ofFinite (Quotient (SameCycle.setoid M.facePerm))
  set Q_A : Finset (Quotient (SameCycle.setoid M.facePerm)) :=
    Finset.univ.filter fun q ↦
      ∃ d : G.Dart, Quotient.mk (SameCycle.setoid M.facePerm) d = q ∧ d.fst ∈ A
  suffices hQA : 2 * A.card + 1 ≤ Q_A.card by
    have hcard : Nat.card {q : Quotient (SameCycle.setoid M.facePerm) //
        ∃ d : G.Dart, Quotient.mk (SameCycle.setoid M.facePerm) d = q ∧ d.fst ∈ A} = Q_A.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype Q_A (by simp [Q_A])]
    omega
  set D_A : Finset G.Dart :=
    Finset.univ.filter fun d ↦ ∃ d' : G.Dart, M.SameFace d d' ∧ d'.fst ∈ A
  have hD_A_face : ∀ d : G.Dart,
      d ∈ D_A ↔ Quotient.mk (SameCycle.setoid M.facePerm) d ∈ Q_A := by
    intro d
    simp only [D_A, Q_A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d', hsf, hmem⟩
      exact ⟨d', Quotient.sound hsf.symm, hmem⟩
    · rintro ⟨d', hq, hmem⟩
      exact ⟨d', (Quotient.exact hq).symm, hmem⟩
  have hD_A_not_outer : ∀ d ∈ D_A, ¬ M.SameFace d d_out := by
    intro d hd hsf
    simp only [D_A, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨d', hdd', hd'A⟩ := hd
    exact hAint d'.fst hd'A ⟨d', hsf.symm.trans hdd', rfl⟩
  have hD_A_card : D_A.card = 3 * Q_A.card := by
    have hbij : D_A.card = ∑ q ∈ Q_A, (Finset.univ.filter fun d : G.Dart ↦
        Quotient.mk (SameCycle.setoid M.facePerm) d = q).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext d; simp [hD_A_face]
      · intro q₁ _ q₂ _ hne
        change _root_.Disjoint _ _
        rw [Finset.disjoint_left]
        intro d h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [hbij]
    have h3 : ∀ q ∈ Q_A, (Finset.univ.filter fun d : G.Dart ↦
        Quotient.mk (SameCycle.setoid M.facePerm) d = q).card = 3 := by
      intro q hq
      obtain ⟨d₀, rfl, _⟩ := (Finset.mem_filter.mp hq).2
      have hnot : ¬ M.SameFace d₀ d_out := hD_A_not_outer d₀ ((hD_A_face d₀).mpr hq)
      have hper3 : (M.facePerm ^ 3) d₀ = d₀ := hT.inner_face_triangle hnot
      let d₁ := M.facePerm d₀
      let d₂ := (M.facePerm ^ 2) d₀
      have hne01 : d₀ ≠ d₁ := fun h ↦ by
        have hfst : d₀.fst = d₀.snd := by
          calc d₀.fst = d₁.fst := congrArg (fun d : G.Dart ↦ d.fst) h
            _ = d₀.snd := M.facePerm_fst d₀
        exact d₀.adj.ne hfst
      have hne12 : d₁ ≠ d₂ := fun h ↦ by
        have h' : M.facePerm d₀ = M.facePerm d₁ := by simpa [d₁, d₂, pow_two] using h
        exact hne01 (M.facePerm.injective h')
      have hne02 : d₀ ≠ d₂ := fun h ↦ by
        have h' : M.facePerm d₀ = M.facePerm d₂ := congrArg M.facePerm h
        have hd₂3 : M.facePerm d₂ = d₀ := by
          dsimp only [d₂]
          rw [← Perm.mul_apply, ← pow_succ']
          exact hper3
        rw [hd₂3] at h'
        exact hne01 h'.symm
      have hset : Finset.univ.filter (fun d : G.Dart ↦
          Quotient.mk (SameCycle.setoid M.facePerm) d =
            Quotient.mk (SameCycle.setoid M.facePerm) d₀) = {d₀, d₁, d₂} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hq'
          have hsf : M.SameFace d₀ d := (Quotient.exact hq').symm
          obtain ⟨k, rfl⟩ := hsf.exists_nat_pow_eq
          have hmod : ∀ q r : ℕ, (M.facePerm ^ (3 * q + r)) d₀ = (M.facePerm ^ r) d₀ := by
            intro q r
            induction q with
            | zero => simp
            | succ q ih =>
              rw [show 3 * (q + 1) + r = 3 + (3 * q + r) by ring, pow_add, Perm.mul_apply, ih,
                ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hper3]
          have hdiv : (M.facePerm ^ k) d₀ = (M.facePerm ^ (k % 3)) d₀ := by
            have h := hmod (k / 3) (k % 3)
            rwa [Nat.div_add_mod] at h
          rw [hdiv]
          have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hr with hr | hr | hr
          · left; simp [hr]
          · right; left; simp [hr, d₁]
          · right; right; simp [hr, d₂]
        · rintro (rfl | rfl | rfl)
          · rfl
          · exact Quotient.sound (M.sameFace_symm ⟨1, by simp [d₁]⟩)
          · exact Quotient.sound (M.sameFace_symm ⟨2, by simp [d₂]⟩)
      rw [hset, Finset.card_insert_of_notMem (by simp [hne01, hne02]),
        Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Partition darts in D_A into Type-2 (both d, d.symm in D_A) and Type-1 (d in D_A, d.symm ∉ D_A)
  set D₂ : Finset G.Dart := D_A.filter fun d ↦ d.symm ∈ D_A
  set D₁ : Finset G.Dart := D_A.filter fun d ↦ d.symm ∉ D_A
  have hD_split : D₂.card + D₁.card = D_A.card :=
    Finset.card_filter_add_card_filter_not (s := D_A) (p := fun d : G.Dart ↦ d.symm ∈ D_A)
  have hD₂_symm : ∀ d : G.Dart, d.symm ∈ D₂ ↔ d ∈ D₂ := fun d ↦ by
    simp only [D₂, Finset.mem_filter, Dart.symm_symm, and_comm]
  let α' : Perm G.Dart :=
    { toFun := fun d ↦ if d ∈ D₂ then d else d.symm
      invFun := fun d ↦ if d ∈ D₂ then d else d.symm
      left_inv := fun d ↦ by
        by_cases hd : d ∈ D₂
        · simp [hd]
        · have hds : d.symm ∉ D₂ := by rwa [hD₂_symm]
          simp [hd, hds]
      right_inv := fun d ↦ by
        by_cases hd : d ∈ D₂
        · simp [hd]
        · have hds : d.symm ∉ D₂ := by rwa [hD₂_symm]
          simp [hd, hds] }
  have hα'_inv : Function.Involutive α' := fun d ↦ α'.left_inv d
  have hsub : ∀ d : G.Dart, α' d = G.dartSymmPerm d ∨ α' d = d := fun d ↦ by
    dsimp only [α']
    by_cases hd : d ∈ D₂
    · right; simp [hd]
    · left; simp [hd]
  let H := Subgroup.closure ({M.rot, G.dartSymmPerm} : Set (Perm G.Dart))
  let H' := Subgroup.closure ({M.rot, α'} : Set (Perm G.Dart))
  have hH_card : Nat.card (MulAction.orbitRel.Quotient H G.Dart) = 1 := by
    have hpre := isPretransitive_planarMap_dart M (hT.isVertexConnected_two.connected (by decide))
    let _ : Nonempty (MulAction.orbitRel.Quotient H G.Dart) := ⟨Quotient.mk _ d_out⟩
    let _ : Subsingleton (MulAction.orbitRel.Quotient H G.Dart) :=
      ⟨fun q₁ q₂ ↦ by
        induction q₁ using Quotient.inductionOn with | _ a =>
        induction q₂ using Quotient.inductionOn with | _ b =>
        exact Quotient.sound (hpre.exists_smul_eq b a)⟩
    exact Nat.card_unique
  have hchi' : TauCeti.dartEulerChar M.rot α' =
      2 * (Nat.card (MulAction.orbitRel.Quotient H' G.Dart) : ℤ) := by
    apply dartEulerChar_eq_two_mul_orbits_delete M.rot G.dartSymmPerm α'
      G.involutive_dartSymmPerm hα'_inv hsub
    rw [hH_card, M.dartEulerChar_eq_two]; norm_num
  -- Surrounded vertices A_sur: vertices whose outgoing darts all lie in D₂
  set A_sur : Finset V := Finset.univ.filter fun v ↦ ∀ d : G.Dart, d.fst = v → d ∈ D₂
  have hA_sub : A ⊆ A_sur := by
    intro v hv
    simp only [A_sur, Finset.mem_filter, Finset.mem_univ, true_and]
    intro d hfst
    have hd_in : d ∈ D_A := by
      simp only [D_A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨d, M.sameFace_refl d, hfst ▸ hv⟩
    have hds_in : d.symm ∈ D_A := by
      simp only [D_A, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨M.facePerm d.symm, ⟨1, by simp⟩, ?_⟩
      rw [M.facePerm_fst]
      change d.fst ∈ A
      rw [hfst]; exact hv
    exact Finset.mem_filter.mpr ⟨hd_in, hds_in⟩
  have hA_le_sur : A.card ≤ A_sur.card := Finset.card_le_card hA_sub
  have hex_dart : ∀ v : V, ∃ d : G.Dart, d.fst = v := by
    intro v
    have hconn := hT.isVertexConnected_two.connected (by decide)
    have hcard : 3 ≤ Fintype.card V :=
      ((isVertexConnected_two_iff_card G).mp hT.isVertexConnected_two).1
    obtain ⟨u, huv⟩ : ∃ u : V, u ≠ v := by
      by_contra hall; push Not at hall
      have : Fintype.card V ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
      omega
    obtain ⟨p⟩ := hconn.preconnected v u
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hvw _ => exact ⟨⟨(v, w), hvw⟩, rfl⟩
  have hH'_sur : ∀ v ∈ A_sur, ∀ d : G.Dart, d.fst = v →
      ∀ g ∈ H', ((g : Perm G.Dart) d).fst = v := by
    intro v hv d hfst g hg
    have hinv : ∀ k ∈ H', ∀ e : G.Dart, e.fst = v ↔ ((k : Perm G.Dart) e).fst = v := by
      intro k hk
      induction hk using Subgroup.closure_induction with
      | mem m hm =>
        intro e
        rcases hm with hm | hm
        · rw [hm, M.rot_fst]
        · rw [hm]
          constructor
          · intro he
            have heD₂ : e ∈ D₂ := (Finset.mem_filter.mp hv).2 e he
            have hαe : α' e = e := by simp [α', heD₂]
            rw [hαe]; exact he
          · intro hαe
            by_cases heD₂ : e ∈ D₂
            · have hαe' : α' e = e := by simp [α', heD₂]
              rwa [hαe'] at hαe
            · have hαeD₂ : α' e ∈ D₂ := (Finset.mem_filter.mp hv).2 (α' e) hαe
              have hfix : α' (α' e) = α' e := by
                change (if α' e ∈ D₂ then α' e else (α' e).symm) = α' e
                simp [hαeD₂]
              rw [hα'_inv e] at hfix
              exact (heD₂ (hfix ▸ hαeD₂)).elim
      | one => intro e; rfl
      | mul a b _ _ iha ihb => intro e; exact (ihb e).trans (iha (b e))
      | inv a _ iha =>
        intro e
        have h := iha (a⁻¹ e)
        have hinv_a : a (a⁻¹ e) = e := Equiv.apply_symm_apply a e
        rw [hinv_a] at h
        exact h.symm
    exact (hinv g hg d).mp hfst
  have hcomp_ge : A_sur.card + 1 ≤ Nat.card (MulAction.orbitRel.Quotient H' G.Dart) := by
    let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient H' G.Dart)
    let f : Option {v // v ∈ A_sur} → MulAction.orbitRel.Quotient H' G.Dart := fun o ↦
      match o with
      | none => Quotient.mk _ d_out
      | some v => Quotient.mk _ (Classical.choose (hex_dart v.1))
    have hinj : Function.Injective f := by
      rintro (⟨⟩ | ⟨v₁, hv₁⟩) (⟨⟩ | ⟨v₂, hv₂⟩) hEq
      · rfl
      · exfalso
        obtain ⟨g, hg⟩ := Quotient.exact hEq
        have hg' : (g : Perm G.Dart) (Classical.choose (hex_dart v₂)) = d_out := hg
        have hfst₂ : (Classical.choose (hex_dart v₂)).fst = v₂ :=
          Classical.choose_spec (hex_dart v₂)
        have hdout_fst : d_out.fst = v₂ := by
          rw [← hg']; exact hH'_sur v₂ hv₂ _ hfst₂ g.1 g.2
        have hdout_D₂ : d_out ∈ D₂ := (Finset.mem_filter.mp hv₂).2 d_out hdout_fst
        exact hD_A_not_outer d_out (Finset.mem_filter.mp hdout_D₂).1 (M.sameFace_refl d_out)
      · exfalso
        obtain ⟨g, hg⟩ := Quotient.exact hEq.symm
        have hg' : (g : Perm G.Dart) (Classical.choose (hex_dart v₁)) = d_out := hg
        have hfst₁ : (Classical.choose (hex_dart v₁)).fst = v₁ :=
          Classical.choose_spec (hex_dart v₁)
        have hdout_fst : d_out.fst = v₁ := by
          rw [← hg']; exact hH'_sur v₁ hv₁ _ hfst₁ g.1 g.2
        have hdout_D₂ : d_out ∈ D₂ := (Finset.mem_filter.mp hv₁).2 d_out hdout_fst
        exact hD_A_not_outer d_out (Finset.mem_filter.mp hdout_D₂).1 (M.sameFace_refl d_out)
      · congr 1; apply Subtype.ext
        obtain ⟨g, hg⟩ := Quotient.exact hEq
        have hg' : (g : Perm G.Dart) (Classical.choose (hex_dart v₂)) =
            Classical.choose (hex_dart v₁) := hg
        have hfst₁ : (Classical.choose (hex_dart v₁)).fst = v₁ :=
          Classical.choose_spec (hex_dart v₁)
        have hfst₂ : (Classical.choose (hex_dart v₂)).fst = v₂ :=
          Classical.choose_spec (hex_dart v₂)
        change v₁ = v₂
        rw [← hfst₁, ← hg']
        exact hH'_sur v₂ hv₂ _ hfst₂ g.1 g.2
    have hcard := Nat.card_le_card_of_injective f hinj
    rw [Nat.card_eq_fintype_card (α := Option {v // v ∈ A_sur}), Fintype.card_option,
      Fintype.card_coe] at hcard
    exact hcard
  have hedge_eq : 2 * TauCeti.involutionEdgeCount α' + D₂.card = Fintype.card G.Dart := by
    have h1 : 2 * TauCeti.involutionEdgeCount α' =
        (Finset.univ.filter fun d : G.Dart ↦ α' d ≠ d).card := by
      rw [TauCeti.two_mul_involutionEdgeCount (α := α') hα'_inv,
        Fintype.card_of_subtype (Finset.univ.filter fun d : G.Dart ↦ α' d ≠ d) (by simp)]
    have hmoved : (Finset.univ.filter fun d : G.Dart ↦ α' d ≠ d).card + D₂.card =
        Fintype.card G.Dart := by
      have hcompl : (Finset.univ.filter fun d : G.Dart ↦ α' d ≠ d) = D₂ᶜ := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
        constructor
        · intro hne hd; exact hne (by simp [α', hd])
        · intro hnd
          change (if d ∈ D₂ then d else d.symm) ≠ d
          simp only [hnd, ite_false]
          exact G.dartSymmPerm_ne_self d
      rw [hcompl, Finset.card_compl]
      have hle : D₂.card ≤ Fintype.card G.Dart := Finset.card_le_univ _
      omega
    omega
  have hedge_orig : 2 * TauCeti.involutionEdgeCount G.dartSymmPerm = Fintype.card G.Dart :=
    TauCeti.two_mul_involutionEdgeCount_of_isPerfectMatching G.isPerfectMatching_dartSymmPerm
  set φ' : Perm G.Dart := M.rot * α'
  let _ : Fintype (Quotient (SameCycle.setoid φ')) :=
    Fintype.ofFinite (Quotient (SameCycle.setoid φ'))
  have hφ'_not_DA : ∀ d : G.Dart, d ∉ D_A → φ' d = M.facePerm d := by
    intro d hd
    have hnd2 : d ∉ D₂ := fun h ↦ hd (Finset.mem_filter.mp h).1
    change M.rot (if d ∈ D₂ then d else d.symm) = M.rot d.symm
    simp [hnd2]
  have hφ'_DA_closed : ∀ d : G.Dart, d ∈ D_A ↔ φ' d ∈ D_A := by
    intro d
    constructor
    · intro hd
      by_cases hd2 : d ∈ D₂
      · have hαd : α' d = d := by simp [α', hd2]
        have hstep : φ' d = M.facePerm d.symm := by
          change M.rot (α' d) = M.rot d.symm.symm
          rw [hαd, Dart.symm_symm]
        rw [hstep]
        have hds : d.symm ∈ D_A := (Finset.mem_filter.mp hd2).2
        rw [hD_A_face] at hds ⊢
        have : Quotient.mk (SameCycle.setoid M.facePerm) (M.facePerm d.symm) =
            Quotient.mk (SameCycle.setoid M.facePerm) d.symm :=
          Quotient.sound (M.sameFace_symm ⟨1, by simp⟩)
        rwa [this]
      · have hstep : φ' d = M.facePerm d := by
          change M.rot (if d ∈ D₂ then d else d.symm) = M.rot d.symm
          simp [hd2]
        rw [hstep, hD_A_face]
        rw [hD_A_face] at hd
        have : Quotient.mk (SameCycle.setoid M.facePerm) (M.facePerm d) =
            Quotient.mk (SameCycle.setoid M.facePerm) d :=
          Quotient.sound (M.sameFace_symm ⟨1, by simp⟩)
        rwa [this]
    · intro hφd
      by_contra hnd
      rw [hφ'_not_DA d hnd] at hφd
      rw [hD_A_face] at hφd hnd
      have : Quotient.mk (SameCycle.setoid M.facePerm) (M.facePerm d) =
          Quotient.mk (SameCycle.setoid M.facePerm) d :=
        Quotient.sound (M.sameFace_symm ⟨1, by simp⟩)
      exact hnd (this ▸ hφd)
  set Q'_out : Finset (Quotient (SameCycle.setoid φ')) :=
    Finset.univ.filter fun q ↦ ∃ d : G.Dart, Quotient.mk (SameCycle.setoid φ') d = q ∧ d ∉ D_A
  set Q'_sur : Finset (Quotient (SameCycle.setoid φ')) :=
    Finset.univ.filter fun q ↦
      (∀ d : G.Dart, Quotient.mk (SameCycle.setoid φ') d = q → d ∈ D₂)
  set Q'_new : Finset (Quotient (SameCycle.setoid φ')) :=
    Finset.univ.filter fun q ↦ ∃ d : G.Dart, Quotient.mk (SameCycle.setoid φ') d = q ∧ d ∈ D₁
  have hφ'_pow_DA : ∀ (n : ℤ) (d : G.Dart), ((φ' ^ n) d ∈ D_A) ↔ d ∈ D_A := by
    intro n d
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, ← hφ'_DA_closed, ih]
    | pred n ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]
      have h1 := hφ'_DA_closed (φ'⁻¹ ((φ' ^ (-(n : ℤ))) d))
      have hinv : φ' (φ'⁻¹ ((φ' ^ (-(n : ℤ))) d)) = (φ' ^ (-(n : ℤ))) d :=
        Equiv.apply_symm_apply φ' _
      rw [hinv] at h1
      exact h1.trans ih
  have hQ'_partition : Q'_out.card + Q'_sur.card + Q'_new.card = TauCeti.orbitCount φ' := by
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    have hdisj1 : Disjoint Q'_out Q'_sur := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      obtain ⟨d, hd, hnd⟩ := (Finset.mem_filter.mp h1).2
      have hd2 := (Finset.mem_filter.mp h2).2 d hd
      exact hnd (Finset.mem_filter.mp hd2).1
    have hdisj2 : Disjoint (Q'_out ∪ Q'_sur) Q'_new := by
      rw [Finset.disjoint_left]
      intro q h12 h3
      obtain ⟨d₁, hd₁, hd₁D1⟩ := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨d₀, hd₀, hnd₀⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨n, hn⟩ := Quotient.exact (hd₀.trans hd₁.symm)
        have : d₁ ∈ D_A := (Finset.mem_filter.mp hd₁D1).1
        rw [← hn, hφ'_pow_DA] at this
        exact hnd₀ this
      · have hd₁D2 := (Finset.mem_filter.mp h2).2 d₁ hd₁
        exact (Finset.mem_filter.mp hd₁D1).2 (Finset.mem_filter.mp hd₁D2).2
    have hunion : (Q'_out ∪ Q'_sur) ∪ Q'_new = Finset.univ := by
      ext q
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      induction q using Quotient.inductionOn with | _ d =>
      by_cases hd : d ∈ D_A
      · by_cases hall : ∀ e : G.Dart, Quotient.mk (SameCycle.setoid φ') e =
            Quotient.mk (SameCycle.setoid φ') d → e ∈ D₂
        · left; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩
        · push Not at hall
          obtain ⟨e, heq, he_nd2⟩ := hall
          obtain ⟨n, hn⟩ := Quotient.exact heq
          have he_DA : e ∈ D_A := (hφ'_pow_DA n e).mp (hn ▸ hd)
          right
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨e, heq, Finset.mem_filter.mpr
              ⟨he_DA, fun hds ↦ he_nd2 (Finset.mem_filter.mpr ⟨he_DA, hds⟩)⟩⟩⟩
      · left; left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, rfl, hd⟩⟩
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1]
  have hQ'_out_card : Q'_out.card + Q_A.card = TauCeti.orbitCount M.facePerm := by
    have hpow_out : ∀ (d : G.Dart), d ∉ D_A → ∀ n : ℕ, (φ' ^ n) d = (M.facePerm ^ n) d := by
      intro d hnd n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
        have hnd_n : (M.facePerm ^ n) d ∉ D_A := by
          rw [← ih, ← zpow_natCast, hφ'_pow_DA (n : ℤ) d]; exact hnd
        exact hφ'_not_DA _ hnd_n
    have hsc_out : ∀ {d₁ d₂ : G.Dart}, d₁ ∉ D_A → (φ'.SameCycle d₁ d₂ ↔ M.SameFace d₁ d₂) := by
      intro d₁ d₂ hnd₁
      constructor
      · intro h
        obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
        refine ⟨(n : ℤ), ?_⟩
        rw [zpow_natCast, ← hpow_out d₁ hnd₁ n]; exact hn
      · intro h
        obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
        refine ⟨(n : ℤ), ?_⟩
        rw [zpow_natCast, hpow_out d₁ hnd₁ n]; exact hn
    have hbij : Q'_out.card =
        (Q_Aᶜ : Finset (Quotient (SameCycle.setoid M.facePerm))).card := by
      apply Finset.card_bij (fun q hq ↦
        Quotient.mk (SameCycle.setoid M.facePerm) (Classical.choose (Finset.mem_filter.mp hq).2))
      · intro q hq
        have hspec := Classical.choose_spec (Finset.mem_filter.mp hq).2
        rw [Finset.mem_compl, ← hD_A_face]
        exact hspec.2
      · intro q₁ hq₁ q₂ hq₂ hEq
        have hs1 := Classical.choose_spec (Finset.mem_filter.mp hq₁).2
        have hs2 := Classical.choose_spec (Finset.mem_filter.mp hq₂).2
        rw [← hs1.1, ← hs2.1]
        exact Quotient.sound ((hsc_out hs1.2).mpr (Quotient.exact hEq))
      · intro q hq
        induction q using Quotient.inductionOn with | _ d =>
        have hnd : d ∉ D_A := by
          rw [Finset.mem_compl, ← hD_A_face] at hq; exact hq
        refine ⟨Quotient.mk (SameCycle.setoid φ') d,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, rfl, hnd⟩⟩, ?_⟩
        have hq' : Quotient.mk (SameCycle.setoid φ') d ∈ Q'_out :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, rfl, hnd⟩⟩
        have hs := Classical.choose_spec (Finset.mem_filter.mp hq').2
        exact Quotient.sound ((hsc_out hs.2).mp (Quotient.exact hs.1))
    rw [hbij, Finset.card_compl, TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    have hle : Q_A.card ≤ Fintype.card (Quotient (SameCycle.setoid M.facePerm)) :=
      Finset.card_le_univ _
    omega
  have hQ'_sur_card : Q'_sur.card = A_sur.card := by
    apply Finset.card_bij (fun q _ ↦ (Quotient.out q).fst)
    · intro q hq
      have hall := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d hfst ↦ ?_⟩
      set d₀ := Quotient.out q
      have hd₀_q : Quotient.mk (SameCycle.setoid φ') d₀ = q := Quotient.out_eq q
      have hsc_rot : M.rot.SameCycle d₀ d := M.sameCycle_of_fst_eq d₀ d hfst.symm
      obtain ⟨n, hn⟩ := hsc_rot.exists_nat_pow_eq
      have hpow_rot : ∀ k : ℕ, (φ' ^ k) d₀ = (M.rot ^ k) d₀ ∧
          Quotient.mk (SameCycle.setoid φ') ((M.rot ^ k) d₀) = q := by
        intro k
        induction k with
        | zero => exact ⟨rfl, hd₀_q⟩
        | succ k ih =>
          have hmem_k : (M.rot ^ k) d₀ ∈ D₂ := hall _ ih.2
          have hstep : φ' ((M.rot ^ k) d₀) = M.rot ((M.rot ^ k) d₀) := by
            change M.rot (if (M.rot ^ k) d₀ ∈ D₂ then (M.rot ^ k) d₀ else ((M.rot ^ k) d₀).symm) = _
            simp [hmem_k]
          have heq_k1 : (φ' ^ (k + 1)) d₀ = (M.rot ^ (k + 1)) d₀ := by
            rw [pow_succ', Perm.mul_apply, ih.1, hstep, pow_succ', Perm.mul_apply]
          refine ⟨heq_k1, ?_⟩
          rw [← heq_k1]
          have hsc : φ'.SameCycle ((φ' ^ (k + 1)) d₀) d₀ :=
            SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
          exact (Quotient.sound hsc).trans hd₀_q
      have hd_q : Quotient.mk (SameCycle.setoid φ') d = q := by
        rw [← hn]; exact (hpow_rot n).2
      exact hall d hd_q
    · intro q₁ hq₁ q₂ hq₂ hEq
      have hall₁ := (Finset.mem_filter.mp hq₁).2
      have hsc_rot : M.rot.SameCycle (Quotient.out q₁) (Quotient.out q₂) :=
        M.sameCycle_of_fst_eq _ _ hEq
      obtain ⟨n, hn⟩ := hsc_rot.exists_nat_pow_eq
      have hpow_rot : ∀ k : ℕ, (φ' ^ k) (Quotient.out q₁) = (M.rot ^ k) (Quotient.out q₁) ∧
          Quotient.mk (SameCycle.setoid φ') ((M.rot ^ k) (Quotient.out q₁)) = q₁ := by
        intro k
        induction k with
        | zero => exact ⟨rfl, Quotient.out_eq q₁⟩
        | succ k ih =>
          have hmem_k : (M.rot ^ k) (Quotient.out q₁) ∈ D₂ := hall₁ _ ih.2
          have hstep : φ' ((M.rot ^ k) (Quotient.out q₁)) =
              M.rot ((M.rot ^ k) (Quotient.out q₁)) := by
            change M.rot (if _ ∈ D₂ then _ else _) = _; simp [hmem_k]
          have heq_k1 : (φ' ^ (k + 1)) (Quotient.out q₁) = (M.rot ^ (k + 1)) (Quotient.out q₁) := by
            rw [pow_succ', Perm.mul_apply, ih.1, hstep, pow_succ', Perm.mul_apply]
          refine ⟨heq_k1, ?_⟩
          rw [← heq_k1]
          have hsc : φ'.SameCycle ((φ' ^ (k + 1)) (Quotient.out q₁)) (Quotient.out q₁) :=
            SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
          exact (Quotient.sound hsc).trans (Quotient.out_eq q₁)
      have h2 := (hpow_rot n).2
      rw [hn, Quotient.out_eq q₂] at h2
      exact h2.symm
    · intro v hv
      obtain ⟨d₀, hd₀⟩ := hex_dart v
      have hmem_H' : φ' ∈ H' :=
        mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
      have hmem_sur : Quotient.mk (SameCycle.setoid φ') d₀ ∈ Q'_sur := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d hd ↦ ?_⟩
        obtain ⟨n, hn⟩ := Quotient.exact hd
        have hEq : d = (φ' ^ (-n)) d₀ := by
          calc d = (φ' ^ (-n)) ((φ' ^ n) d) := by
                rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
            _ = (φ' ^ (-n)) d₀ := by rw [hn]
        have hfst_d : d.fst = v := by
          rw [hEq]; exact hH'_sur v hv d₀ hd₀ (φ' ^ (-n)) (zpow_mem hmem_H' (-n))
        exact (Finset.mem_filter.mp hv).2 d hfst_d
      refine ⟨Quotient.mk (SameCycle.setoid φ') d₀, hmem_sur, ?_⟩
      obtain ⟨n, hn⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (SameCycle.setoid φ') d₀))
      have hEq : Quotient.out (Quotient.mk (SameCycle.setoid φ') d₀) = (φ' ^ (-n)) d₀ := by
        calc Quotient.out (Quotient.mk (SameCycle.setoid φ') d₀)
            = (φ' ^ (-n)) ((φ' ^ n) (Quotient.out (Quotient.mk (SameCycle.setoid φ') d₀))) := by
              rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
          _ = (φ' ^ (-n)) d₀ := by rw [hn]
      rw [hEq]
      exact hH'_sur v hv d₀ hd₀ (φ' ^ (-n)) (zpow_mem hmem_H' (-n))
  have hD₁_ne : D₁.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hD_A_closed_symm : ∀ d : G.Dart, d ∈ D_A ↔ d.symm ∈ D_A := by
      intro d
      constructor
      · intro hd
        by_contra hds
        have : d ∈ D₁ := Finset.mem_filter.mpr ⟨hd, hds⟩
        rw [hemp] at this; exact Finset.notMem_empty d this
      · intro hds
        by_contra hd
        have : d.symm ∈ D₁ := Finset.mem_filter.mpr ⟨hds, by simpa using hd⟩
        rw [hemp] at this; exact Finset.notMem_empty d.symm this
    have hD_A_closed_rot : ∀ d : G.Dart, d ∈ D_A ↔ M.rot d ∈ D_A := by
      intro d
      have h1 : M.rot d = M.facePerm d.symm := by
        rw [PlanarMap.facePerm_apply, Dart.symm_symm]
      rw [h1, hD_A_closed_symm d, hD_A_face, hD_A_face]
      have : Quotient.mk (SameCycle.setoid M.facePerm) (M.facePerm d.symm) =
          Quotient.mk (SameCycle.setoid M.facePerm) d.symm :=
        Quotient.sound (M.sameFace_symm ⟨1, by simp⟩)
      rw [this]
    have hD_A_inv : ∀ g ∈ H, ∀ d : G.Dart, d ∈ D_A ↔ (g : Perm G.Dart) d ∈ D_A := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem m hm =>
        intro d; rcases hm with hm | hm
        · rw [hm]; exact hD_A_closed_rot d
        · rw [hm]; exact hD_A_closed_symm d
      | one => intro d; rfl
      | mul a b _ _ iha ihb => intro d; exact (ihb d).trans (iha (b d))
      | inv a _ iha =>
        intro d; have h := iha (a⁻¹ d)
        have hinv : a (a⁻¹ d) = d := Equiv.apply_symm_apply a d
        rw [hinv] at h; exact h.symm
    obtain ⟨v₀, hv₀⟩ := hAne
    obtain ⟨d₀, hd₀⟩ := hex_dart v₀
    have hd₀_DA : d₀ ∈ D_A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d₀, M.sameFace_refl d₀, hd₀ ▸ hv₀⟩⟩
    have hpre := isPretransitive_planarMap_dart M (hT.isVertexConnected_two.connected (by decide))
    obtain ⟨g, hg⟩ := hpre.exists_smul_eq d₀ d_out
    have hg' : (g : Perm G.Dart) d₀ = d_out := hg
    have hdout_DA : d_out ∈ D_A := by
      rw [← hg']; exact (hD_A_inv g.1 g.2 d₀).mp hd₀_DA
    exact hD_A_not_outer d_out hdout_DA (M.sameFace_refl d_out)
  have hQ'_new_pos : 1 ≤ Q'_new.card := by
    obtain ⟨d, hd⟩ := hD₁_ne
    exact Finset.card_pos.mpr ⟨Quotient.mk (SameCycle.setoid φ') d,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, rfl, hd⟩⟩⟩
  have hD₁_ge : 3 * Q'_new.card ≤ D₁.card := by
    have hsum : D₁.card = ∑ q ∈ Q'_new, (D₁.filter fun d ↦
        Quotient.mk (SameCycle.setoid φ') d = q).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext d
        simp only [Finset.mem_biUnion, Finset.mem_filter, Q'_new, Finset.mem_univ, true_and]
        constructor
        · intro hd; exact ⟨Quotient.mk _ d, ⟨d, rfl, hd⟩, hd, rfl⟩
        · rintro ⟨_, _, hd, _⟩; exact hd
      · intro q₁ _ q₂ _ hne
        change _root_.Disjoint _ _
        rw [Finset.disjoint_left]
        intro d h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsum]
    have h3 : ∀ q ∈ Q'_new, 3 ≤ (D₁.filter fun d ↦
        Quotient.mk (SameCycle.setoid φ') d = q).card := by
      intro q hq
      obtain ⟨d₀, rfl, hd₀⟩ := (Finset.mem_filter.mp hq).2
      have hnext : ∀ d ∈ D₁, ∃ d' ∈ D₁,
          Quotient.mk (SameCycle.setoid φ') d' = Quotient.mk (SameCycle.setoid φ') d ∧
          d'.fst = d.snd := by
        intro d hd
        have hex_k : ∃ k : ℕ, 1 ≤ k ∧ (φ' ^ k) d ∈ D₁ := by
          have hper : d ∈ Function.periodicPts φ' := φ'.injective.mem_periodicPts d
          refine ⟨Function.minimalPeriod φ' d,
            Function.minimalPeriod_pos_of_mem_periodicPts hper, ?_⟩
          rw [Perm.coe_pow, Function.iterate_minimalPeriod]; exact hd
        let k := Nat.find hex_k
        have hk_spec := Nat.find_spec hex_k
        have hfst_step : ∀ j : ℕ, 1 ≤ j → j ≤ k → ((φ' ^ j) d).fst = d.snd := by
          intro j hj1 hjk
          induction j with
          | zero => omega
          | succ j ih =>
            by_cases hj0 : j = 0
            · subst hj0
              have hnd2 : d ∉ D₂ := fun h ↦
                (Finset.mem_filter.mp hd).2 (Finset.mem_filter.mp h).2
              change (M.rot (if d ∈ D₂ then d else d.symm)).fst = d.snd
              simp only [hnd2, ite_false, M.rot_fst]; rfl
            · have hj_lt : j < k := by omega
              have hj_not_D1 : (φ' ^ j) d ∉ D₁ := fun h ↦ Nat.find_min hex_k hj_lt ⟨by omega, h⟩
              have hj_DA : (φ' ^ j) d ∈ D_A := by
                rw [← zpow_natCast]; exact (hφ'_pow_DA (j : ℤ) d).mpr (Finset.mem_filter.mp hd).1
              have hj_D2 : (φ' ^ j) d ∈ D₂ := by
                by_contra hnd2
                exact hj_not_D1 (Finset.mem_filter.mpr ⟨hj_DA,
                  fun hds ↦ hnd2 (Finset.mem_filter.mpr ⟨hj_DA, hds⟩)⟩)
              rw [pow_succ', Perm.mul_apply]
              change (M.rot (if (φ' ^ j) d ∈ D₂ then (φ' ^ j) d
                else ((φ' ^ j) d).symm)).fst = d.snd
              simp only [hj_D2, ite_true, M.rot_fst]
              exact ih (by omega) (by omega)
        refine ⟨(φ' ^ k) d, hk_spec.2, ?_, hfst_step k hk_spec.1 le_rfl⟩
        have hsc : φ'.SameCycle ((φ' ^ k) d) d := ⟨-(k : ℤ), by simp⟩
        exact Quotient.sound hsc
      obtain ⟨d₁, hd₁, hq₁, hfst₁⟩ := hnext d₀ hd₀
      obtain ⟨d₂, hd₂, hq₂, hfst₂⟩ := hnext d₁ hd₁
      have hne01 : d₀ ≠ d₁ := fun h ↦ d₀.adj.ne (by rw [← hfst₁, ← h])
      have hne12 : d₁ ≠ d₂ := fun h ↦ d₁.adj.ne (by rw [← hfst₂, ← h])
      have hne02 : d₀ ≠ d₂ := by
        intro h
        have hd₁_eq : d₁ = d₀.symm := by
          apply Dart.ext; apply Prod.ext
          · exact hfst₁
          · rw [← hfst₂, ← h]; rfl
        rw [hd₁_eq] at hd₁
        exact (Finset.mem_filter.mp hd₀).2 (Finset.mem_filter.mp hd₁).1
      have hsub3 : ({d₀, d₁, d₂} : Finset G.Dart) ⊆
          D₁.filter fun d ↦ Quotient.mk (SameCycle.setoid φ') d =
            Quotient.mk (SameCycle.setoid φ') d₀ := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hd₀, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hd₁, hq₁⟩
        · exact Finset.mem_filter.mpr ⟨hd₂, hq₂.trans hq₁⟩
      have hcard3 := Finset.card_le_card hsub3
      rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
        Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton] at hcard3
      exact hcard3
    calc 3 * Q'_new.card = ∑ _q ∈ Q'_new, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ Q'_new, (D₁.filter fun d ↦ Quotient.mk (SameCycle.setoid φ') d = q).card :=
          Finset.sum_le_sum h3
  have heuler_orig := M.dartEulerChar_eq_two
  rw [dartEulerChar_eq_mul_right] at heuler_orig hchi'
  have h1 : (TauCeti.orbitCount M.rot : ℤ) - (TauCeti.involutionEdgeCount G.dartSymmPerm : ℤ) +
      (TauCeti.orbitCount M.facePerm : ℤ) = 2 := heuler_orig
  have h2 : (TauCeti.orbitCount M.rot : ℤ) - (TauCeti.involutionEdgeCount α' : ℤ) +
      (TauCeti.orbitCount φ' : ℤ) =
      2 * (Nat.card (MulAction.orbitRel.Quotient H' G.Dart) : ℤ) := hchi'
  omega

end CombinatorialEuler

end PaperLib.CirclePacking
