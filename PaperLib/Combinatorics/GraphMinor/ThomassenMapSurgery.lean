module

public import PaperLib.Combinatorics.GraphMinor.ThomassenPlanarMap
public import PaperLib.Combinatorics.GraphMinor.ThomassenPlanarMinor

import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Local Combinatorial Surgeries on Sphere Maps

This module implements local surgery primitives on `SimpleGraph.Q4CMap`:

* `SimpleGraph.Q4CMap.reflect`: orientation reversal `(ρ⁻¹, α)` reversing face cycles while
  preserving the underlying simple graph and face vertex sets.
* `SimpleGraph.Q4CMap.exists_doubleEdge`: unconditionally double an active edge into a fresh
  digon while semiconjugating every original face intact.
* `SimpleGraph.Q4CMap.exists_splitVertex`: split a vertex along two distinct incident darts
  `(p, q)` by inserting a new connecting edge, conserving face permutation structure.
* `SimpleGraph.Q4CMap.exists_addStarInFace`: insert a fresh vertex inside a chosen face and
  join it to every vertex incident to that face without modifying any other face of the map.
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

/-! ### 1. Orbit-Count & Subtype-Permutation Helpers -/

section SurgeryPermHelpers

variable {X : Type*}

/-- Additivity of `orbitCount` over an invariant predicate `P` and its complement. -/
theorem orbitCount_subtype_add [Finite X] (σ : Perm X) (P : X → Prop)
    (hP : ∀ x, P (σ x) ↔ P x) :
    orbitCount (σ.subtypePerm hP) +
      orbitCount (σ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hP x)) =
      orbitCount σ := by
  classical
  let e : {x // P x} ⊕ {x // ¬ P x} ≃ X := Equiv.sumCompl P
  have hσe : e.permCongr (Perm.sumCongr (σ.subtypePerm hP)
      (σ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hP x))) = σ := by
    ext x
    by_cases hx : P x <;> simp [e, Equiv.permCongr_apply, hx]
  rw [← Perm.orbitCount_sumCongr, ← orbitCount_permCongr e, hσe]

/-- Inverting a permutation preserves its `orbitCount`. -/
theorem orbitCount_inv (σ : Perm X) : orbitCount σ⁻¹ = orbitCount σ := by
  rw [orbitCount_def, orbitCount_def]
  congr 1
  congr 1
  ext x y
  exact Perm.sameCycle_inv

/-- If two permutations `σ, τ` preserve `P` and agree on `¬ P`, the difference of their orbit
counts equals the difference of their orbit counts restricted to `P`. -/
theorem orbitCount_eq_of_eq_on_compl [Finite X] {σ τ : Perm X} (P : X → Prop)
    (hσP : ∀ x, P (σ x) ↔ P x) (hτP : ∀ x, P (τ x) ↔ P x)
    (heq : ∀ x, ¬ P x → σ x = τ x) :
    orbitCount σ + orbitCount (τ.subtypePerm hτP) =
      orbitCount τ + orbitCount (σ.subtypePerm hσP) := by
  have hsub : σ.subtypePerm (p := fun x ↦ ¬ P x) (fun x ↦ not_congr (hσP x)) =
      τ.subtypePerm (p := fun x ↦ ¬ P x) (fun x ↦ not_congr (hτP x)) := by
    ext ⟨x, hx⟩
    exact heq x hx
  have h1 := orbitCount_subtype_add σ P hσP
  have h2 := orbitCount_subtype_add τ P hτP
  rw [hsub] at h1
  omega

/-- Transporting `SameCycle` to a `subtypePerm` on an invariant predicate. -/
theorem subtypePerm_sameCycle_iff {σ : Perm X} {P : X → Prop} (hP : ∀ x, P (σ x) ↔ P x)
    (a b : {x // P x}) :
    (σ.subtypePerm hP).SameCycle a b ↔ σ.SameCycle a.1 b.1 := by
  have hinv : ∀ y : {x // P x}, ((σ.subtypePerm hP)⁻¹ y).1 = σ⁻¹ y.1 := fun y ↦ by
    apply σ.injective
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    have h1 : ((σ.subtypePerm hP) ((σ.subtypePerm hP)⁻¹ y)).1 = y.1 := by
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    exact h1
  have hpow : ∀ (k : ℤ) (x : {x // P x}), ((σ.subtypePerm hP ^ k) x).1 = (σ ^ k) x.1 := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [add_comm (k : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply]
      exact congrArg σ (ih x)
    | pred k ih =>
      intro x
      rw [show (-↑k - 1 : ℤ) = -1 + (-↑k) by ring, zpow_add, zpow_add,
        Perm.mul_apply, Perm.mul_apply, zpow_neg_one, zpow_neg_one, hinv, ih]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← hpow k, hk]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext (by rw [hpow k, hk])⟩

/-- An involutive permutation satisfies `α⁻¹ = α`. -/
theorem inv_eq_self_of_involutive {α : Perm X} (hα : Function.Involutive α) : α⁻¹ = α := by
  apply inv_eq_of_mul_eq_one_right
  ext x
  exact hα x

end SurgeryPermHelpers

namespace Q4CMap

variable {W : Type*}

/-- The vertex of `M.α d` equals the vertex of `M.facePerm⁻¹ d`. -/
theorem vtx_alpha_eq_vtx_facePerm_inv (M : Q4CMap W) (d : Fin M.n) :
    M.vtx (M.α d) = M.vtx (M.facePerm⁻¹ d) := by
  set x := M.facePerm⁻¹ d
  have hfx : M.facePerm x = d := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have hαd : M.α d = M.ρ x := by
    rw [← hfx, facePerm_def, Perm.mul_apply, M.hα]
  rw [hαd, M.vtx_rot]

/-- A `Q4CMap.FaceCycle` implies `M.faceVerts (fc.dart ⟨0, hm⟩) = Set.range C`. -/
theorem FaceCycle.faceVerts_eq_range {M : Q4CMap W} {m : ℕ} {C : Fin m → W}
    (fc : M.FaceCycle C) (hm : 0 < m) :
    M.faceVerts (fc.dart ⟨0, hm⟩) = Set.range C := by
  ext w
  constructor
  · rintro ⟨d, hsc, rfl⟩
    obtain ⟨i, rfl⟩ := (fc.sameCycle_iff hm d).mp hsc
    exact ⟨i, (fc.hvtx i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨fc.dart i, (fc.sameCycle_iff hm (fc.dart i)).mpr ⟨i, rfl⟩, fc.hvtx i⟩

/-! ### 2. Orientation Reversal (`Q4CMap.reflect`) -/

/-- Reverse the orientation of a combinatorial sphere map by inverting the vertex rotation `ρ`. -/
def reflect (M : Q4CMap W) : Q4CMap W where
  n := M.n
  ρ := M.ρ⁻¹
  α := M.α
  vtx := M.vtx
  hα := M.hα
  hconn := by
    have hcl : Subgroup.closure ({M.ρ⁻¹, M.α} : Set (Perm (Fin M.n))) =
        Subgroup.closure ({M.ρ, M.α} : Set (Perm (Fin M.n))) := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro g (rfl | rfl)
        · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
        · exact Subgroup.subset_closure (by simp)
      · rw [Subgroup.closure_le]
        rintro g (rfl | rfl)
        · have h := Subgroup.inv_mem (Subgroup.closure ({M.ρ⁻¹, M.α} : Set (Perm (Fin M.n))))
            (Subgroup.subset_closure (by simp : M.ρ⁻¹ ∈ ({M.ρ⁻¹, M.α} : Set (Perm (Fin M.n)))))
          simpa using h
        · exact Subgroup.subset_closure (by simp)
    rw [hcl]
    exact M.hconn
  hn := M.hn
  hvtx_surj := M.hvtx_surj
  hvtx_sameCycle := fun d₁ d₂ ↦ by
    rw [Perm.sameCycle_inv, M.hvtx_sameCycle]
  heuler := by
    have hαinv : M.α⁻¹ = M.α := inv_eq_self_of_involutive M.hα
    have hF : orbitCount (M.α * M.ρ⁻¹) = orbitCount (M.α * M.ρ) := by
      rw [← orbitCount_inv (M.α * M.ρ⁻¹), mul_inv_rev, inv_inv, hαinv, orbitCount_mul_comm]
    have hm := M.heuler
    rw [dartEulerChar_def] at hm ⊢
    rw [orbitCount_inv, hF]
    exact hm

@[simp]
theorem reflect_toSimpleGraph (M : Q4CMap W) : M.reflect.toSimpleGraph = M.toSimpleGraph := rfl

/-- `M.α` conjugates `M.facePerm⁻¹` to `M.reflect.facePerm`. -/
theorem reflect_facePerm_alpha (M : Q4CMap W) (d : Fin M.n) :
    M.reflect.facePerm (M.α d) = M.α (M.facePerm⁻¹ d) := by
  have hαinv : M.α⁻¹ = M.α := inv_eq_self_of_involutive M.hα
  change M.α (M.ρ⁻¹ (M.α d)) = M.α ((M.α * M.ρ)⁻¹ d)
  rw [mul_inv_rev, hαinv, Perm.mul_apply]

/-- `M.α` transports `SameCycle` between `M.facePerm` and `M.reflect.facePerm`. -/
theorem reflect_facePerm_sameCycle_iff (M : Q4CMap W) (d₁ d₂ : Fin M.n) :
    M.reflect.facePerm.SameCycle (M.α d₁) (M.α d₂) ↔ M.facePerm.SameCycle d₁ d₂ := by
  have hinv : ∀ x, M.reflect.facePerm⁻¹ (M.α x) = M.α (M.facePerm x) := fun x ↦ by
    apply M.reflect.facePerm.injective
    have h1 : M.reflect.facePerm (M.reflect.facePerm⁻¹ (M.α x)) = M.α x :=
      M.reflect.facePerm.apply_symm_apply (M.α x)
    rw [h1, reflect_facePerm_alpha]
    congr 1
    exact (M.facePerm.symm_apply_apply x).symm
  have hpow : ∀ (k : ℤ) (d : Fin M.n),
      (M.reflect.facePerm ^ k) (M.α d) = M.α ((M.facePerm ^ (-k)) d) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro d; rfl
    | succ k ih =>
      intro d
      rw [add_comm (k : ℤ) 1, zpow_one_add]
      change M.reflect.facePerm ((M.reflect.facePerm ^ (k : ℤ)) (M.α d)) = _
      rw [ih, reflect_facePerm_alpha]
      congr 1
      rw [show -(1 + (k : ℤ)) = -1 + (-k) by ring, zpow_add, Perm.mul_apply, zpow_neg_one]
    | pred k ih =>
      intro d
      rw [show (-↑k - 1 : ℤ) = -1 + (-↑k) by ring, zpow_add]
      change (M.reflect.facePerm ^ (-1 : ℤ)) ((M.reflect.facePerm ^ (-↑k : ℤ)) (M.α d)) = _
      rw [zpow_neg_one, ih, hinv]
      congr 1
      rw [show -(-1 + (-↑k : ℤ)) = 1 + (↑k : ℤ) by ring, zpow_one_add, Perm.mul_apply, neg_neg]
  constructor
  · rintro ⟨k, hk⟩
    rw [hpow k] at hk
    exact ⟨-k, M.α.injective hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by rw [hpow (-k), neg_neg, hk]⟩

/-- Orientation reversal preserves the vertex set of every face (matching `d₀` with `M.α d₀`). -/
theorem reflect_faceVerts_alpha (M : Q4CMap W) (d₀ : Fin M.n) :
    M.reflect.faceVerts (M.α d₀) = M.faceVerts d₀ := by
  ext w
  constructor
  · rintro ⟨d, hsc, rfl⟩
    have hsc' : M.facePerm.SameCycle d₀ (M.α d) := by
      rw [← reflect_facePerm_sameCycle_iff, M.hα d]
      exact hsc
    refine ⟨M.facePerm⁻¹ (M.α d), hsc'.trans ⟨-1, by rw [zpow_neg_one]⟩, ?_⟩
    rw [← M.vtx_alpha_eq_vtx_facePerm_inv, M.hα d]
    rfl
  · rintro ⟨d, hsc, rfl⟩
    have hsc1 : M.facePerm.SameCycle d₀ (M.facePerm d) := hsc.trans ⟨1, by rw [zpow_one]⟩
    refine ⟨M.α (M.facePerm d), (reflect_facePerm_sameCycle_iff M _ _).mpr hsc1, ?_⟩
    change M.vtx (M.α (M.facePerm d)) = M.vtx d
    rw [M.vtx_alpha_eq_vtx_facePerm_inv]
    congr 1
    rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]

/-- Reversing a `FaceCycle` along `Fin.rev` in `M.reflect`. -/
def FaceCycle.reflectRev {M : Q4CMap W} {m : ℕ} {C : Fin m → W}
    (fc : M.FaceCycle C) : M.reflect.FaceCycle (C ∘ Fin.rev) where
  dart i := M.α (fc.dart (finRotate m (Fin.rev i)))
  hstep i := by
    rw [reflect_facePerm_alpha]
    have hfin : finRotate m (Fin.rev (finRotate m i)) = Fin.rev i := by
      ext
      rcases m with _ | m
      · exact i.elim0
      · rw [finRotate_val_eq, Fin.val_rev, finRotate_val_eq, Fin.val_rev]
        by_cases h : i.1 = m
        · have hm0 : (m + 1) % (m + 1) = 0 := Nat.mod_self _
          rw [h, hm0]
          simp only [Nat.add_sub_cancel, Nat.mod_self, Nat.sub_self]
        · have hlt : i.1 < m := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) h
          rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m + 1)]
          have hsub : m + 1 - (i.1 + 1 + 1) + 1 = m + 1 - (i.1 + 1) := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)]
    have hprev : M.facePerm⁻¹ (fc.dart (finRotate m (Fin.rev i))) = fc.dart (Fin.rev i) := by
      apply M.facePerm.injective
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, fc.hstep]
    rw [hprev, hfin]
  hvtx i := by
    change M.vtx (M.α (fc.dart (finRotate m (Fin.rev i)))) = C (Fin.rev i)
    rw [fc.vtx_alpha_dart]
    congr 1
    exact (finRotate m).symm_apply_apply (Fin.rev i)
  hinj i j h := Fin.rev_injective ((finRotate m).injective (fc.hinj (M.α.injective h)))

/-! ### 3. Edge Doubling (`exists_doubleEdge`) -/

/-- Unconditionally double an active edge `{a, M.α a}` (`M.α a ≠ a`) by creating a parallel edge
`{p, q}` forming a fresh digon `{p, ι (M.α a)}` and semiconjugating every original face intact via
`tr`. -/
theorem exists_doubleEdge (M : Q4CMap W) (a : Fin M.n) (_ha : M.α a ≠ a) :
    ∃ (M' : Q4CMap W) (ι : Fin M.n ↪ Fin M'.n) (p q : Fin M'.n)
      (tr : Fin M.n ↪ Fin M'.n),
      p ∉ Set.range ι ∧ q ∉ Set.range ι ∧ p ≠ q ∧
      (∀ d', d' = p ∨ d' = q ∨ d' ∈ Set.range ι) ∧
      (∀ d, M'.vtx (ι d) = M.vtx d) ∧ M'.vtx p = M.vtx a ∧ M'.vtx q = M.vtx (M.α a) ∧
      M'.α p = q ∧ M'.α q = p ∧ (∀ d, M'.α (ι d) = ι (M.α d)) ∧
      M'.ρ p = ι a ∧ M'.ρ (ι (M.α a)) = q ∧
      (∀ d, d ≠ M.ρ⁻¹ a → d ≠ M.α a → M'.ρ (ι d) = ι (M.ρ d)) ∧
      M'.facePerm p = ι (M.α a) ∧ M'.facePerm (ι (M.α a)) = p ∧
      (∀ d, tr d = if d = M.α a then q else ι d) ∧
      (∀ d, M'.vtx (tr d) = M.vtx d) ∧
      (∀ d, M'.facePerm (tr d) = tr (M.facePerm d)) ∧
      (∀ d, tr d ≠ p ∧ tr d ≠ ι (M.α a)) ∧
      M'.toSimpleGraph = M.toSimpleGraph := by
  let b := M.α a
  let x := M.ρ⁻¹ a
  have hρx : M.ρ x = a := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have hfx : M.facePerm x = b := by rw [facePerm_def, Perm.mul_apply, hρx]
  obtain ⟨M₁, ι₁, p₀, hp₀_out, hcov₁, hv₁, hvp₀, hαp₀, hα₁, hρ₁_x, hρ₁_p₀, hρ₁_ne,
    hf₁_x, hf₁_p₀, hf₁_ne⟩ := M.exists_insertDart x
  obtain ⟨M₂, ι₂, q, hq_out, hcov₂, hv₂, hvq, hαq, hα₂, hρ₂_b, hρ₂_q, hρ₂_ne,
    hf₂_b, hf₂_q, hf₂_ne⟩ := M₁.exists_insertDart (ι₁ b)
  let ι : Fin M.n ↪ Fin M₂.n := ι₁.trans ι₂
  have hι : ∀ d, ι d = ι₂ (ι₁ d) := fun _ ↦ rfl
  let p : Fin M₂.n := ι₂ p₀
  have hp_out : p ∉ Set.range ι := by
    rintro ⟨d, hd⟩
    exact hp₀_out ⟨d, ι₂.injective hd⟩
  have hq_out' : q ∉ Set.range ι := by
    rintro ⟨d, hd⟩
    exact hq_out ⟨ι₁ d, hd⟩
  have hpq : p ≠ q := fun h ↦ hq_out ⟨p₀, h⟩
  have hp₀_ne_b : p₀ ≠ ι₁ b := fun h ↦ hp₀_out ⟨b, h.symm⟩
  have hfp₂ : M₂.facePerm p = ι b := by
    rw [hf₂_ne p₀ hp₀_ne_b, hf₁_p₀, hfx, hι]
  have hfb₂ : M₂.facePerm (ι b) = q := hf₂_b
  have hsc_pq : M₂.facePerm.SameCycle p q :=
    ⟨2, by rw [zpow_two, Perm.mul_apply, hfp₂, hfb₂]⟩
  have hαp₂ : M₂.α p = p := by rw [hα₂, hαp₀]
  let M' : Q4CMap W := M₂.addChord p q hpq hαp₂ hαq hsc_pq
  have hι_ne_p : ∀ d, ι d ≠ p := fun d h ↦ hp_out ⟨d, h⟩
  have hι_ne_q : ∀ d, ι d ≠ q := fun d h ↦ hq_out' ⟨d, h⟩
  let trFun : Fin M.n → Fin M'.n := fun d ↦ if d = b then q else ι d
  have htr_inj : Function.Injective trFun := by
    intro d₁ d₂ h
    dsimp only [trFun] at h
    by_cases h1 : d₁ = b
    · by_cases h2 : d₂ = b
      · exact h1.trans h2.symm
      · simp only [h1, h2, ↓reduceIte] at h
        exact (hι_ne_q d₂ h.symm).elim
    · by_cases h2 : d₂ = b
      · simp only [h1, h2, ↓reduceIte] at h
        exact (hι_ne_q d₁ h).elim
      · simp only [h1, h2, ↓reduceIte] at h
        exact ι.injective h
  let tr : Fin M.n ↪ Fin M'.n := ⟨trFun, htr_inj⟩
  have htr_def : ∀ d, tr d = if d = b then q else ι d := fun _ ↦ rfl
  have hα'_p : M'.α p = q := by
    change (Equiv.swap p q * M₂.α) p = q
    rw [Perm.mul_apply, hαp₂, Equiv.swap_apply_left]
  have hα'_q : M'.α q = p := by
    change (Equiv.swap p q * M₂.α) q = p
    rw [Perm.mul_apply, hαq, Equiv.swap_apply_right]
  have hα'_ι : ∀ d, M'.α (ι d) = ι (M.α d) := fun d ↦ by
    change (Equiv.swap p q * M₂.α) (ι₂ (ι₁ d)) = ι₂ (ι₁ (M.α d))
    rw [Perm.mul_apply, hα₂, hα₁]
    exact Equiv.swap_apply_of_ne_of_ne (hι_ne_p (M.α d)) (hι_ne_q (M.α d))
  have hf'_eq : ∀ d' : Fin M₂.n, M'.facePerm d' = Equiv.swap p q (M₂.facePerm d') := fun d' ↦ by
    change (Equiv.swap p q * M₂.α * M₂.ρ) d' = Equiv.swap p q (M₂.facePerm d')
    rw [mul_assoc]; rfl
  refine ⟨M', ι, p, q, tr, hp_out, hq_out', hpq, ?_, ?_, ?_, ?_, hα'_p, hα'_q, hα'_ι,
    ?_, ?_, ?_, ?_, ?_, htr_def, ?_, ?_, ?_, ?_⟩
  · intro d'
    rcases hcov₂ d' with h | ⟨d₁, h⟩
    · exact Or.inr (Or.inl h)
    · rcases hcov₁ d₁ with rfl | ⟨d, rfl⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨d, h⟩)
  · intro d; change M₂.vtx (ι₂ (ι₁ d)) = M.vtx d; rw [hv₂, hv₁]
  · change M₂.vtx (ι₂ p₀) = M.vtx a; rw [hv₂, hvp₀, ← M.vtx_rot x, hρx]
  · change M₂.vtx q = M.vtx b; rw [hvq, hv₁]
  · change M₂.ρ (ι₂ p₀) = ι₂ (ι₁ a); rw [hρ₂_ne p₀ hp₀_ne_b, hρ₁_p₀, hρx]
  · exact hρ₂_b
  · intro d hdx hdb
    change M₂.ρ (ι₂ (ι₁ d)) = ι₂ (ι₁ (M.ρ d))
    rw [hρ₂_ne (ι₁ d) (fun h ↦ hdb (ι₁.injective h)), hρ₁_ne d hdx]
  · rw [hf'_eq p, hfp₂]
    exact Equiv.swap_apply_of_ne_of_ne (hι_ne_p b) (hι_ne_q b)
  · exact (hf'_eq (ι b)).trans (by rw [hfb₂, Equiv.swap_apply_right])
  · intro d
    rw [htr_def]
    by_cases h : d = b
    · subst h; simp only [↓reduceIte]; change M₂.vtx q = M.vtx b; rw [hvq, hv₁]
    · simp only [h, ↓reduceIte]; change M₂.vtx (ι₂ (ι₁ d)) = M.vtx d; rw [hv₂, hv₁]
  · intro d
    rw [htr_def, htr_def]
    by_cases hdb : d = b
    · subst hdb
      simp only [↓reduceIte]
      by_cases hbx : b = x
      · have hfb_eq : M.facePerm b = b := (congrArg M.facePerm hbx).trans hfx
        simp only [hfb_eq, ↓reduceIte]
        rw [hf'_eq q, hf₂_q, hbx, hf₁_x, Equiv.swap_apply_left]
      · have hfb_ne : M.facePerm b ≠ b := by
          intro h
          apply hbx
          apply M.ρ.injective
          rw [hρx]
          exact M.α.injective h
        simp only [hfb_ne, ↓reduceIte]
        rw [hf'_eq q, hf₂_q, hf₁_ne b hbx]
        exact Equiv.swap_apply_of_ne_of_ne (hι_ne_p _) (hι_ne_q _)
    · simp only [hdb, ↓reduceIte]
      by_cases hdx : d = x
      · subst hdx
        simp only [hfx, ↓reduceIte]
        rw [hf'_eq (ι x), hι, hf₂_ne (ι₁ x) (fun h ↦ hdb (ι₁.injective h)), hf₁_x,
          Equiv.swap_apply_left]
      · have hfd_ne : M.facePerm d ≠ b := by
          intro h
          apply hdx
          apply M.ρ.injective
          rw [hρx]
          exact M.α.injective h
        simp only [hfd_ne, ↓reduceIte]
        rw [hf'_eq (ι d), hι, hf₂_ne (ι₁ d) (fun h ↦ hdb (ι₁.injective h)), hf₁_ne d hdx]
        exact Equiv.swap_apply_of_ne_of_ne (hι_ne_p _) (hι_ne_q _)
  · intro d
    rw [htr_def]
    by_cases h : d = b
    · simp only [h, ↓reduceIte]; exact ⟨hpq.symm, (hι_ne_q b).symm⟩
    · simp only [h, ↓reduceIte]; exact ⟨hι_ne_p d, fun heq ↦ h (ι.injective heq)⟩
  · ext u v
    simp only [toSimpleGraph_adj]
    constructor
    · rintro ⟨hne, d', h1, h2⟩
      have hcov : (d' : Fin M₂.n) = q ∨ (d' : Fin M₂.n) = p ∨ ∃ d, (d' : Fin M₂.n) = ι d := by
        rcases hcov₂ d' with h | ⟨d₁, h⟩
        · exact Or.inl h
        · rcases hcov₁ d₁ with rfl | ⟨d, rfl⟩
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr ⟨d, h.symm⟩)
      rcases hcov with h | h | ⟨d, h⟩
      · change M₂.vtx d' = u at h1
        change M'.vtx (M'.α d') = v at h2
        rw [h] at h1 h2
        refine ⟨hne, b, ?_, ?_⟩
        · rw [← h1, hvq, hv₁]
        · rw [← h2, hα'_q]; change M.vtx (M.α b) = M₂.vtx (ι₂ p₀)
          rw [hv₂, hvp₀, ← M.vtx_rot x, hρx, M.hα]
      · change M₂.vtx d' = u at h1
        change M'.vtx (M'.α d') = v at h2
        rw [h] at h1 h2
        refine ⟨hne, a, ?_, ?_⟩
        · rw [← h1]; change M.vtx a = M₂.vtx (ι₂ p₀); rw [hv₂, hvp₀, ← M.vtx_rot x, hρx]
        · rw [← h2, hα'_p]; change M.vtx b = M₂.vtx q; rw [hvq, hv₁]
      · change M₂.vtx d' = u at h1
        change M'.vtx (M'.α d') = v at h2
        rw [h] at h1 h2
        refine ⟨hne, d, ?_, ?_⟩
        · rw [← h1]; change M.vtx d = M₂.vtx (ι₂ (ι₁ d)); rw [hv₂, hv₁]
        · rw [← h2, hα'_ι]; change M.vtx (M.α d) = M₂.vtx (ι₂ (ι₁ (M.α d))); rw [hv₂, hv₁]
    · rintro ⟨hne, d, h1, h2⟩
      refine ⟨hne, ι d, ?_, ?_⟩
      · change M₂.vtx (ι₂ (ι₁ d)) = u; rw [hv₂, hv₁]; exact h1
      · rw [hα'_ι]; change M₂.vtx (ι₂ (ι₁ (M.α d))) = v; rw [hv₂, hv₁]; exact h2

/-! ### 4. Vertex Splitting (`exists_splitVertex`) -/

/-- Split the vertex `x₀ := M.vtx p = M.vtx q` along two distinct darts `p ≠ q` at `x₀` into two
adjacent vertices `some x₀` and `none` in `Option W`:
- `e₁` (at `some x₀`) is inserted right after `p` in `M.facePerm`,
- `e₂` (at `none`) is inserted right after `q` in `M.facePerm`,
- darts strictly after `p` up to `q` stay at `some x₀`, while darts strictly after `q` up to `p`
  move to `none`. -/
theorem exists_splitVertex (M : Q4CMap W) (p q : Fin M.n)
    (hpq : p ≠ q) (hv : M.vtx p = M.vtx q) :
    ∃ (M' : Q4CMap (Option W)) (ι : Fin M.n ↪ Fin M'.n) (e₁ e₂ : Fin M'.n),
      e₁ ∉ Set.range ι ∧ e₂ ∉ Set.range ι ∧ e₁ ≠ e₂ ∧
      (∀ d', d' = e₁ ∨ d' = e₂ ∨ d' ∈ Set.range ι) ∧
      M'.vtx e₁ = some (M.vtx p) ∧ M'.vtx e₂ = none ∧
      M'.α e₁ = e₂ ∧ M'.α e₂ = e₁ ∧ (∀ d, M'.α (ι d) = ι (M.α d)) ∧
      M'.vtx (ι p) = none ∧ M'.vtx (ι q) = some (M.vtx p) ∧
      (∀ d, M.vtx d ≠ M.vtx p → M'.vtx (ι d) = some (M.vtx d)) ∧
      (∀ d, M'.vtx (ι d) = some (M.vtx d) ∨ (M.vtx d = M.vtx p ∧ M'.vtx (ι d) = none)) ∧
      M'.ρ e₁ = ι (M.ρ p) ∧ M'.ρ (ι q) = e₁ ∧
      M'.ρ e₂ = ι (M.ρ q) ∧ M'.ρ (ι p) = e₂ ∧
      (∀ d, d ≠ p → d ≠ q → M'.ρ (ι d) = ι (M.ρ d)) ∧
      M'.facePerm (ι p) = e₁ ∧ M'.facePerm e₁ = ι (M.facePerm p) ∧
      M'.facePerm (ι q) = e₂ ∧ M'.facePerm e₂ = ι (M.facePerm q) ∧
      (∀ d, d ≠ p → d ≠ q → M'.facePerm (ι d) = ι (M.facePerm d)) := by
  classical
  set x₀ := M.vtx p
  obtain ⟨M₁, ι₁, e₁₀, he₁₀_out, hcov₁, hv₁, hve₁₀, hαe₁₀, hα₁, hρ₁_p, hρ₁_e₁₀, hρ₁_ne,
    hf₁_p, hf₁_e₁₀, hf₁_ne⟩ := M.exists_insertDart p
  obtain ⟨M₂, ι₂, e₂, he₂_out, hcov₂, hv₂, hve₂, hαe₂, hα₂, hρ₂_q, hρ₂_e₂, hρ₂_ne,
    hf₂_q, hf₂_e₂, hf₂_ne⟩ := M₁.exists_insertDart (ι₁ q)
  let ι : Fin M.n ↪ Fin M₂.n := ι₁.trans ι₂
  have hι : ∀ d, ι d = ι₂ (ι₁ d) := fun _ ↦ rfl
  let e₁ : Fin M₂.n := ι₂ e₁₀
  have he₁_out : e₁ ∉ Set.range ι := fun ⟨d, hd⟩ ↦ he₁₀_out ⟨d, ι₂.injective hd⟩
  have he₂_out' : e₂ ∉ Set.range ι := fun ⟨d, hd⟩ ↦ he₂_out ⟨ι₁ d, hd⟩
  have he₁₂ : e₁ ≠ e₂ := fun h ↦ he₂_out ⟨e₁₀, h⟩
  have he₁₀_ne_q : e₁₀ ≠ ι₁ q := fun h ↦ he₁₀_out ⟨q, h.symm⟩
  have hι₁_pq : ι₁ p ≠ ι₁ q := fun h ↦ hpq (ι₁.injective h)
  have hι_ne_e₁ : ∀ d, ι d ≠ e₁ := fun d h ↦ he₁_out ⟨d, h⟩
  have hι_ne_e₂ : ∀ d, ι d ≠ e₂ := fun d h ↦ he₂_out' ⟨d, h⟩
  have hve₁ : M₂.vtx e₁ = x₀ := by rw [hv₂, hve₁₀]
  have hve₂' : M₂.vtx e₂ = x₀ := by rw [hve₂, hv₁, ← hv]
  have hαe₁ : M₂.α e₁ = e₁ := by rw [hα₂, hαe₁₀]
  have hsc_e₁₂ : M₂.ρ.SameCycle e₁ e₂ := (M₂.hvtx_sameCycle e₁ e₂).mpr (hve₁.trans hve₂'.symm)
  let ρ' : Perm (Fin M₂.n) := Equiv.swap e₁ e₂ * M₂.ρ
  let α' : Perm (Fin M₂.n) := Equiv.swap e₁ e₂ * M₂.α
  have hcomm_α : M₂.α * Equiv.swap e₁ e₂ = Equiv.swap e₁ e₂ * M₂.α := by
    ext d
    simp only [Perm.mul_apply]
    by_cases h1 : d = e₁
    · subst h1; simp [hαe₁, hαe₂]
    · by_cases h2 : d = e₂
      · subst h2; simp [hαe₁, hαe₂]
      · have hα1 : M₂.α d ≠ e₁ := fun h ↦ h1 (by rw [← M₂.hα d, h, hαe₁])
        have hα2 : M₂.α d ≠ e₂ := fun h ↦ h2 (by rw [← M₂.hα d, h, hαe₂])
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hα1 hα2]
  have hα'_inv : Function.Involutive α' := fun d ↦ by
    change (Equiv.swap e₁ e₂ * M₂.α * (Equiv.swap e₁ e₂ * M₂.α)) d = d
    rw [mul_assoc (Equiv.swap e₁ e₂), ← mul_assoc M₂.α, hcomm_α, mul_assoc (Equiv.swap e₁ e₂),
      Equiv.swap_mul_self_mul, Perm.mul_apply, M₂.hα]
  have hface_eq : α' * ρ' = M₂.α * M₂.ρ := by
    change Equiv.swap e₁ e₂ * M₂.α * (Equiv.swap e₁ e₂ * M₂.ρ) = M₂.α * M₂.ρ
    rw [mul_assoc (Equiv.swap e₁ e₂), ← mul_assoc M₂.α, hcomm_α, mul_assoc (Equiv.swap e₁ e₂),
      Equiv.swap_mul_self_mul]
  have hV' : orbitCount ρ' = orbitCount M₂.ρ + 1 :=
    orbitCount_swap_mul_of_sameCycle he₁₂ hsc_e₁₂
  have hα'_e₁ : α' e₁ = e₂ := by simp [α', hαe₁]
  have hE' : involutionEdgeCount M₂.α + 1 = involutionEdgeCount α' := by
    have hdel : deleteInvolution α' e₁ = M₂.α := by
      rw [deleteInvolution_def, hα'_e₁, Equiv.swap_mul_self_mul]
    have h := involutionEdgeCount_deleteInvolution (α := α') (x := e₁)
      (by rw [hα'_e₁]; exact he₁₂.symm)
    rwa [hdel] at h
  have heuler' : dartEulerChar ρ' α' = 2 := by
    have hm := M₂.heuler
    rw [dartEulerChar_def] at hm ⊢
    rw [hV', hface_eq]
    omega
  have hnot_sc : ¬ ρ'.SameCycle e₁ e₂ := by
    intro hsc
    have h1 := orbitCount_swap_mul_of_sameCycle he₁₂ hsc
    have h2 : Equiv.swap e₁ e₂ * ρ' = M₂.ρ := Equiv.swap_mul_self_mul e₁ e₂ M₂.ρ
    rw [h2, hV'] at h1
    omega
  have hnot_sc' : ¬ ρ'.SameCycle e₂ e₁ := fun h ↦ hnot_sc h.symm
  have hsplit_x₀ : ∀ d : Fin M₂.n, M₂.vtx d = x₀ → ρ'.SameCycle e₁ d ∨ ρ'.SameCycle e₂ d := by
    intro d hd
    set S : Set (Fin M₂.n) := {y | ρ'.SameCycle e₁ y ∨ ρ'.SameCycle e₂ y}
    have hinv_S : ∀ y, y ∈ S → M₂.ρ y ∈ S := by
      intro y hy
      have hM₂ : M₂.ρ y = Equiv.swap e₁ e₂ (ρ' y) := by
        change M₂.ρ y = (Equiv.swap e₁ e₂ * (Equiv.swap e₁ e₂ * M₂.ρ)) y
        rw [Equiv.swap_mul_self_mul]
      rw [hM₂]
      by_cases h1 : ρ' y = e₁
      · rw [h1, Equiv.swap_apply_left]; exact Or.inr Perm.SameCycle.rfl
      · by_cases h2 : ρ' y = e₂
        · rw [h2, Equiv.swap_apply_right]; exact Or.inl Perm.SameCycle.rfl
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          rcases hy with h | h
          · exact Or.inl (h.trans ⟨1, by rw [zpow_one]⟩)
          · exact Or.inr (h.trans ⟨1, by rw [zpow_one]⟩)
    have hsc : M₂.ρ.SameCycle e₁ d := (M₂.hvtx_sameCycle e₁ d).mpr (hve₁.trans hd.symm)
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    rw [← hk]
    clear hk hd hsc d
    induction k with
    | zero => exact Or.inl Perm.SameCycle.rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply]; exact hinv_S _ ih
  have hρ'_pres_vtx : ∀ d, M₂.vtx (ρ' d) = M₂.vtx d := fun d ↦ by
    change M₂.vtx (Equiv.swap e₁ e₂ (M₂.ρ d)) = M₂.vtx d
    by_cases h1 : M₂.ρ d = e₁
    · rw [h1, Equiv.swap_apply_left, hve₂', ← hve₁, ← h1, M₂.vtx_rot]
    · by_cases h2 : M₂.ρ d = e₂
      · rw [h2, Equiv.swap_apply_right, hve₁, ← hve₂', ← h2, M₂.vtx_rot]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, M₂.vtx_rot]
  have hρ'_same_vtx : ∀ d₁ d₂, ρ'.SameCycle d₁ d₂ → M₂.vtx d₁ = M₂.vtx d₂ := by
    have hinv_vtx : ∀ y, M₂.vtx (ρ'⁻¹ y) = M₂.vtx y := fun y ↦ by
      rw [← hρ'_pres_vtx (ρ'⁻¹ y)]
      congr 1
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    rintro d₁ d₂ ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_one_add, Perm.mul_apply, hρ'_pres_vtx, ih]
    | pred k ih =>
      rw [show (-↑k - 1 : ℤ) = -1 + (-↑k) by ring, zpow_add, Perm.mul_apply, zpow_neg_one,
        hinv_vtx, ih]
  have hρ'_eq_out : ∀ d, M₂.vtx d ≠ x₀ → ρ' d = M₂.ρ d := fun d hd ↦ by
    change Equiv.swap e₁ e₂ (M₂.ρ d) = M₂.ρ d
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; exact hd (by rw [← M₂.vtx_rot d, h, hve₁])
    · intro h; exact hd (by rw [← M₂.vtx_rot d, h, hve₂'])
  have hsc_out : ∀ d₁ d₂, M₂.vtx d₁ ≠ x₀ → (ρ'.SameCycle d₁ d₂ ↔ M₂.vtx d₁ = M₂.vtx d₂) := by
    intro d₁ d₂ hd₁
    constructor
    · exact hρ'_same_vtx d₁ d₂
    · intro hv12
      obtain ⟨k, hk⟩ := ((M₂.hvtx_sameCycle d₁ d₂).mpr hv12).exists_nat_pow_eq
      refine ⟨k, ?_⟩
      rw [zpow_natCast, ← hk]
      clear hk hv12 d₂
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
        apply hρ'_eq_out
        have : M₂.vtx ((M₂.ρ ^ k) d₁) = M₂.vtx d₁ :=
          ((M₂.hvtx_sameCycle d₁ _).mp ⟨k, by rw [zpow_natCast]⟩).symm
        rwa [this]
  let vtx' : Fin M₂.n → Option W := fun d ↦ if ρ'.SameCycle e₂ d then none else some (M₂.vtx d)
  have hconn' :
      IsPretransitive (Subgroup.closure ({ρ', α'} : Set (Perm (Fin M₂.n)))) (Fin M₂.n) := by
    set H := Subgroup.closure ({ρ', α'} : Set (Perm (Fin M₂.n)))
    have hρ'H : ρ' ∈ H := Subgroup.subset_closure (by simp)
    have hα'H : α' ∈ H := Subgroup.subset_closure (by simp)
    have hstep_ρ : ∀ d : Fin M₂.n, ∃ g : H, g • d = M₂.ρ d := fun d ↦ by
      have hM₂ : M₂.ρ d = Equiv.swap e₁ e₂ (ρ' d) := by
        change M₂.ρ d = (Equiv.swap e₁ e₂ * (Equiv.swap e₁ e₂ * M₂.ρ)) d
        rw [Equiv.swap_mul_self_mul]
      by_cases h1 : ρ' d = e₁
      · refine ⟨⟨α' * ρ', H.mul_mem hα'H hρ'H⟩, ?_⟩
        change α' (ρ' d) = M₂.ρ d
        rw [hM₂, h1, hα'_e₁, Equiv.swap_apply_left]
      · by_cases h2 : ρ' d = e₂
        · refine ⟨⟨α' * ρ', H.mul_mem hα'H hρ'H⟩, ?_⟩
          change α' (ρ' d) = M₂.ρ d
          rw [hM₂, h2, Equiv.swap_apply_right]
          simp [α', hαe₂]
        · refine ⟨⟨ρ', hρ'H⟩, ?_⟩
          change ρ' d = M₂.ρ d
          rw [hM₂, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hstep_α : ∀ d : Fin M₂.n, ∃ g : H, g • d = M₂.α d := fun d ↦ by
      by_cases h1 : d = e₁
      · subst h1; exact ⟨1, by simp [hαe₁]⟩
      · by_cases h2 : d = e₂
        · subst h2; exact ⟨1, by simp [hαe₂]⟩
        · have hα1 : M₂.α d ≠ e₁ := fun h ↦ h1 (by rw [← M₂.hα d, h, hαe₁])
          have hα2 : M₂.α d ≠ e₂ := fun h ↦ h2 (by rw [← M₂.hα d, h, hαe₂])
          refine ⟨⟨α', hα'H⟩, ?_⟩
          change Equiv.swap e₁ e₂ (M₂.α d) = M₂.α d
          exact Equiv.swap_apply_of_ne_of_ne hα1 hα2
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨⟨g, hg⟩, hgab⟩ := M₂.hconn.exists_smul_eq a b
    change g a = b at hgab
    subst hgab
    have hwalk : ∀ s ∈ Subgroup.closure ({M₂.ρ, M₂.α} : Set (Perm (Fin M₂.n))),
        ∀ d : Fin M₂.n, ∃ g' : H, g' • d = s d := by
      intro s hs
      induction hs using Subgroup.closure_induction with
      | mem t ht =>
        intro d
        rcases ht with rfl | rfl
        · exact hstep_ρ d
        · exact hstep_α d
      | one => intro d; exact ⟨1, rfl⟩
      | mul s₁ s₂ _ _ ih₁ ih₂ =>
        intro d
        obtain ⟨g₂, hg₂⟩ := ih₂ d
        obtain ⟨g₁, hg₁⟩ := ih₁ (s₂ d)
        exact ⟨g₁ * g₂, by rw [mul_smul, hg₂, hg₁]; rfl⟩
      | inv s _ ih =>
        intro d
        obtain ⟨g', hg'⟩ := ih (s⁻¹ d)
        refine ⟨g'⁻¹, ?_⟩
        have hs : s (s⁻¹ d) = d := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        rw [hs] at hg'
        exact (congrArg (g'⁻¹ • ·) hg'.symm).trans (inv_smul_smul g' (s⁻¹ d))
    exact hwalk g hg a
  have hsurj' : Function.Surjective vtx' := by
    rintro (_ | w)
    · exact ⟨e₂, by simp [vtx', Perm.SameCycle.rfl]⟩
    · by_cases hw : w = x₀
      · subst hw
        exact ⟨e₁, by simp [vtx', hnot_sc', hve₁]⟩
      · obtain ⟨d, rfl⟩ := M₂.hvtx_surj w
        refine ⟨d, ?_⟩
        have hnot : ¬ ρ'.SameCycle e₂ d := fun h ↦ hw ((hρ'_same_vtx e₂ d h).symm.trans hve₂')
        simp [vtx', hnot]
  have hsame' : ∀ d₁ d₂, ρ'.SameCycle d₁ d₂ ↔ vtx' d₁ = vtx' d₂ := by
    intro d₁ d₂
    dsimp only [vtx']
    by_cases h1 : ρ'.SameCycle e₂ d₁
    · by_cases h2 : ρ'.SameCycle e₂ d₂
      · simp only [h1, h2, ↓reduceIte, iff_true]
        exact h1.symm.trans h2
      · simp only [h1, h2, ↓reduceIte, reduceCtorEq, iff_false]
        intro h12; exact h2 (h1.trans h12)
    · by_cases h2 : ρ'.SameCycle e₂ d₂
      · simp only [h1, h2, ↓reduceIte, reduceCtorEq, iff_false]
        intro h12; exact h1 (h2.trans h12.symm)
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq]
        by_cases hv1 : M₂.vtx d₁ = x₀
        · have he1 : ρ'.SameCycle e₁ d₁ := (hsplit_x₀ d₁ hv1).resolve_right h1
          constructor
          · exact hρ'_same_vtx d₁ d₂
          · intro hv12
            have he2 : ρ'.SameCycle e₁ d₂ := (hsplit_x₀ d₂ (hv12.symm.trans hv1)).resolve_right h2
            exact he1.symm.trans he2
        · exact hsc_out d₁ d₂ hv1
  let M' : Q4CMap (Option W) :=
    { n := M₂.n
      ρ := ρ'
      α := α'
      vtx := vtx'
      hα := hα'_inv
      hconn := hconn'
      hn := M₂.hn
      hvtx_surj := hsurj'
      hvtx_sameCycle := hsame'
      heuler := heuler' }
  have hρ'_p : M'.ρ (ι p) = e₂ := by
    change Equiv.swap e₁ e₂ (M₂.ρ (ι₂ (ι₁ p))) = e₂
    rw [hρ₂_ne (ι₁ p) hι₁_pq, hρ₁_p, Equiv.swap_apply_left]
  have hρ'_q : M'.ρ (ι q) = e₁ := by
    change Equiv.swap e₁ e₂ (M₂.ρ (ι₂ (ι₁ q))) = e₁
    rw [hρ₂_q, Equiv.swap_apply_right]
  have hρ'_e₁ : M'.ρ e₁ = ι (M.ρ p) := by
    change Equiv.swap e₁ e₂ (M₂.ρ (ι₂ e₁₀)) = ι (M.ρ p)
    rw [hρ₂_ne e₁₀ he₁₀_ne_q, hρ₁_e₁₀]
    exact Equiv.swap_apply_of_ne_of_ne (hι_ne_e₁ _) (hι_ne_e₂ _)
  have hρ'_e₂ : M'.ρ e₂ = ι (M.ρ q) := by
    change Equiv.swap e₁ e₂ (M₂.ρ e₂) = ι (M.ρ q)
    rw [hρ₂_e₂, hρ₁_ne q hpq.symm]
    exact Equiv.swap_apply_of_ne_of_ne (hι_ne_e₁ _) (hι_ne_e₂ _)
  have hρ'_ne : ∀ d, d ≠ p → d ≠ q → M'.ρ (ι d) = ι (M.ρ d) := fun d hdp hdq ↦ by
    change Equiv.swap e₁ e₂ (M₂.ρ (ι₂ (ι₁ d))) = ι (M.ρ d)
    rw [hρ₂_ne (ι₁ d) (fun h ↦ hdq (ι₁.injective h)), hρ₁_ne d hdp]
    exact Equiv.swap_apply_of_ne_of_ne (hι_ne_e₁ _) (hι_ne_e₂ _)
  have hsc_p : ρ'.SameCycle e₂ (ι p) :=
    Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact hρ'_p⟩
  have hsc_q : ¬ ρ'.SameCycle e₂ (ι q) := fun h ↦
    hnot_sc' (h.trans ⟨1, by rw [zpow_one]; exact hρ'_q⟩)
  refine ⟨M', ι, e₁, e₂, he₁_out, he₂_out', he₁₂, ?_, ?_, ?_, hα'_e₁, ?_, ?_, ?_, ?_, ?_, ?_,
    hρ'_e₁, hρ'_q, hρ'_e₂, hρ'_p, hρ'_ne, ?_, ?_, ?_, ?_, ?_⟩
  · intro d'
    rcases hcov₂ d' with h | ⟨d₁, h⟩
    · exact Or.inr (Or.inl h)
    · rcases hcov₁ d₁ with rfl | ⟨d, rfl⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨d, h⟩)
  · simp [M', vtx', hnot_sc', hve₁]
  · simp [M', vtx', Perm.SameCycle.rfl]
  · change Equiv.swap e₁ e₂ (M₂.α e₂) = e₁; rw [hαe₂, Equiv.swap_apply_right]
  · intro d
    change Equiv.swap e₁ e₂ (M₂.α (ι₂ (ι₁ d))) = ι (M.α d)
    rw [hα₂, hα₁]
    exact Equiv.swap_apply_of_ne_of_ne (hι_ne_e₁ _) (hι_ne_e₂ _)
  · simp [M', vtx', hsc_p]
  · change (if ρ'.SameCycle e₂ (ι q) then none else some (M₂.vtx (ι₂ (ι₁ q)))) = some x₀
    simp only [hsc_q, ↓reduceIte, hv₂, hv₁, ← hv]
  · intro d hd
    have hnot : ¬ ρ'.SameCycle e₂ (ι d) := fun h ↦ by
      have heq := (hρ'_same_vtx e₂ (ι d) h).symm.trans hve₂'
      change M₂.vtx (ι₂ (ι₁ d)) = x₀ at heq
      rw [hv₂, hv₁] at heq
      exact hd heq
    change (if ρ'.SameCycle e₂ (ι d) then none else some (M₂.vtx (ι₂ (ι₁ d)))) = some (M.vtx d)
    simp only [hnot, ↓reduceIte, hv₂, hv₁]
  · intro d
    by_cases h : ρ'.SameCycle e₂ (ι d)
    · right
      have heq := (hρ'_same_vtx e₂ (ι d) h).symm.trans hve₂'
      change M₂.vtx (ι₂ (ι₁ d)) = x₀ at heq
      rw [hv₂, hv₁] at heq
      exact ⟨heq, by simp [M', vtx', h]⟩
    · left
      change (if ρ'.SameCycle e₂ (ι d) then none else some (M₂.vtx (ι₂ (ι₁ d)))) = some (M.vtx d)
      simp only [h, ↓reduceIte, hv₂, hv₁]
  · change (α' * ρ') (ι p) = e₁; rw [hface_eq]
    change M₂.facePerm (ι₂ (ι₁ p)) = ι₂ e₁₀
    rw [hf₂_ne (ι₁ p) hι₁_pq, hf₁_p]
  · change (α' * ρ') e₁ = ι (M.facePerm p); rw [hface_eq]
    change M₂.facePerm (ι₂ e₁₀) = ι₂ (ι₁ (M.facePerm p))
    rw [hf₂_ne e₁₀ he₁₀_ne_q, hf₁_e₁₀]
  · change (α' * ρ') (ι q) = e₂; rw [hface_eq]; exact hf₂_q
  · change (α' * ρ') e₂ = ι (M.facePerm q); rw [hface_eq]
    change M₂.facePerm e₂ = ι₂ (ι₁ (M.facePerm q))
    rw [hf₂_e₂, hf₁_ne q hpq.symm]
  · intro d hdp hdq
    change (α' * ρ') (ι d) = ι (M.facePerm d); rw [hface_eq]
    change M₂.facePerm (ι₂ (ι₁ d)) = ι₂ (ι₁ (M.facePerm d))
    rw [hf₂_ne (ι₁ d) (fun h ↦ hdq (ι₁.injective h)), hf₁_ne d hdp]

/-! ### 5. Adding a Star Vertex Inside a Face (`exists_addStarInFace`) -/

/-- Insert a fresh degree-1 vertex `none` inside the face of dart `x`, connected by a single edge
to `some (M.vtx x)`, leaving all other faces unchanged. -/
private theorem exists_addLeafInFace (M : Q4CMap W) (x : Fin M.n) :
    ∃ (M' : Q4CMap (Option W)) (ι : Fin M.n ↪ Fin M'.n) (p q : Fin M'.n),
      p ∉ Set.range ι ∧ q ∉ Set.range ι ∧ p ≠ q ∧
      (∀ d, M'.vtx (ι d) = some (M.vtx d)) ∧ M'.vtx p = some (M.vtx x) ∧ M'.vtx q = none ∧
      M'.α p = q ∧ M'.α q = p ∧ (∀ d, M'.α (ι d) = ι (M.α d)) ∧
      M'.facePerm (ι x) = q ∧ M'.facePerm q = p ∧ M'.facePerm p = ι (M.facePerm x) ∧
      (∀ d, d ≠ x → M'.facePerm (ι d) = ι (M.facePerm d)) := by
  classical
  let X := Fin M.n ⊕ Fin 2
  let ρ₀ : Perm X := Perm.sumCongr M.ρ 1
  let α' : Perm X := Perm.sumCongr M.α (Equiv.swap (0 : Fin 2) 1)
  let s : Perm X := Equiv.swap (Sum.inl x) (Sum.inr (0 : Fin 2))
  let ρ' : Perm X := ρ₀ * s
  have hα'_inl : ∀ d : Fin M.n, α' (Sum.inl d) = Sum.inl (M.α d) := fun _ ↦ rfl
  have hα'_0 : α' (Sum.inr (0 : Fin 2)) = Sum.inr 1 := by
    change Sum.inr (Equiv.swap (0 : Fin 2) 1 0) = Sum.inr 1; simp
  have hα'_1 : α' (Sum.inr (1 : Fin 2)) = Sum.inr 0 := by
    change Sum.inr (Equiv.swap (0 : Fin 2) 1 1) = Sum.inr 0; simp
  have hρ₀_inl : ∀ d : Fin M.n, ρ₀ (Sum.inl d) = Sum.inl (M.ρ d) := fun _ ↦ rfl
  have hρ₀_inr : ∀ i : Fin 2, ρ₀ (Sum.inr i) = Sum.inr i := fun _ ↦ rfl
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by omega
  have hα' : Function.Involutive α' := by
    rintro (d | i)
    · rw [hα'_inl, hα'_inl, M.hα]
    · rcases hfin2 i with rfl | rfl
      · rw [hα'_0, hα'_1]
      · rw [hα'_1, hα'_0]
  have hρ'_x : ρ' (Sum.inl x) = Sum.inr 0 := by
    change ρ₀ (s (Sum.inl x)) = Sum.inr 0; rw [Equiv.swap_apply_left, hρ₀_inr]
  have hρ'_0 : ρ' (Sum.inr 0) = Sum.inl (M.ρ x) := by
    change ρ₀ (s (Sum.inr 0)) = Sum.inl (M.ρ x); rw [Equiv.swap_apply_right, hρ₀_inl]
  have hρ'_1 : ρ' (Sum.inr 1) = Sum.inr 1 := by
    change ρ₀ (s (Sum.inr 1)) = Sum.inr 1
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simp), hρ₀_inr]
  have hρ'_ne : ∀ d : Fin M.n, d ≠ x → ρ' (Sum.inl d) = Sum.inl (M.ρ d) := fun d hdx ↦ by
    change ρ₀ (s (Sum.inl d)) = Sum.inl (M.ρ d)
    have hne : (Sum.inl d : X) ≠ Sum.inl x := fun h ↦ hdx (Sum.inl.inj h)
    rw [Equiv.swap_apply_of_ne_of_ne hne Sum.inl_ne_inr, hρ₀_inl]
  have hnot_sc_ρ : ¬ ρ₀.SameCycle (Sum.inl x) (Sum.inr (0 : Fin 2)) := by
    rintro ⟨k, hk⟩
    have hpow : ∀ (t : ℤ) (d : Fin M.n), (ρ₀ ^ t) (Sum.inl d) = Sum.inl ((M.ρ ^ t) d) := by
      intro t
      induction t using Int.induction_on with
      | zero => intro d; rfl
      | succ t ih =>
        intro d
        rw [add_comm (t : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply, ih,
          hρ₀_inl]
      | pred t ih =>
        intro d
        rw [show (-↑t - 1 : ℤ) = -1 + (-↑t) by ring, zpow_add, zpow_add,
          Perm.mul_apply, Perm.mul_apply, zpow_neg_one, zpow_neg_one, ih]
        rfl
    rw [hpow k x] at hk
    exact Sum.inl_ne_inr hk
  have hnot_sc_φ : ¬ (α' * ρ₀).SameCycle (Sum.inl x) (Sum.inr (0 : Fin 2)) := by
    rintro ⟨k, hk⟩
    have hmul : α' * ρ₀ = Perm.sumCongr M.facePerm (Equiv.swap (0 : Fin 2) 1) := by
      ext (d | i) <;> rfl
    have hpow : ∀ (t : ℤ) (d : Fin M.n),
        ((α' * ρ₀) ^ t) (Sum.inl d) = Sum.inl ((M.facePerm ^ t) d) := by
      intro t
      induction t using Int.induction_on with
      | zero => intro d; rfl
      | succ t ih =>
        intro d
        rw [add_comm (t : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply, ih]
        rw [Perm.mul_apply, hρ₀_inl, hα'_inl]; rfl
      | pred t ih =>
        intro d
        rw [show (-↑t - 1 : ℤ) = -1 + (-↑t) by ring, zpow_add, zpow_add,
          Perm.mul_apply, Perm.mul_apply, zpow_neg_one, zpow_neg_one, ih, hmul]
        rfl
    rw [hpow k x] at hk
    exact Sum.inl_ne_inr hk
  have hV' : orbitCount ρ' + 1 = orbitCount ρ₀ :=
    orbitCount_mul_swap_add_one_of_not_sameCycle hnot_sc_ρ
  have hF' : orbitCount (α' * ρ') + 1 = orbitCount (α' * ρ₀) := by
    rw [show α' * ρ' = (α' * ρ₀) * s by simp [ρ', mul_assoc]]
    exact orbitCount_mul_swap_add_one_of_not_sameCycle hnot_sc_φ
  have hχ₂ : dartEulerChar (1 : Perm (Fin 2)) (Equiv.swap (0 : Fin 2) 1) = 2 := by
    rw [dartEulerChar_def, orbitCount_one, Nat.card_fin,
      involutionEdgeCount_swap (by decide : (0 : Fin 2) ≠ 1), mul_one]
    have hsc01 : (Equiv.swap (0 : Fin 2) 1).SameCycle 0 1 := ⟨1, by simp⟩
    have ho : orbitCount (Equiv.swap (0 : Fin 2) 1) = 1 :=
      orbitCount_eq_one_of_forall_sameCycle fun a b ↦ by
        rcases hfin2 a with rfl | rfl <;>
          rcases hfin2 b with rfl | rfl
        · exact Perm.SameCycle.rfl
        · exact hsc01
        · exact hsc01.symm
        · exact Perm.SameCycle.rfl
    omega
  have heuler' : dartEulerChar ρ' α' = 2 := by
    have h0 : dartEulerChar ρ₀ α' = 4 := by
      rw [dartEuler_sumCongr, M.heuler, hχ₂]
      norm_num
    rw [dartEulerChar_def] at h0 ⊢
    omega
  let vtx' : X → Option W := fun z ↦ match z with
    | Sum.inl d => some (M.vtx d)
    | Sum.inr 0 => some (M.vtx x)
    | Sum.inr 1 => none
  have hsurj' : Function.Surjective vtx' := by
    rintro (_ | w)
    · exact ⟨Sum.inr 1, rfl⟩
    · obtain ⟨d, rfl⟩ := M.hvtx_surj w
      exact ⟨Sum.inl d, rfl⟩
  have hρ'_pres_vtx : ∀ z, vtx' (ρ' z) = vtx' z := by
    rintro (d | i)
    · by_cases hdx : d = x
      · subst hdx; rw [hρ'_x]
      · rw [hρ'_ne d hdx]; exact congrArg some (M.vtx_rot d)
    · rcases hfin2 i with rfl | rfl
      · rw [hρ'_0]; exact congrArg some (M.vtx_rot x)
      · rw [hρ'_1]
  have hsame' : ∀ z₁ z₂ : X, ρ'.SameCycle z₁ z₂ ↔ vtx' z₁ = vtx' z₂ := by
    have hto_inl : ∀ z : X, z ≠ Sum.inr 1 →
        ∃ d : Fin M.n, ρ'.SameCycle z (Sum.inl d) ∧ vtx' z = some (M.vtx d) := by
      rintro (d | i) hz
      · exact ⟨d, Perm.SameCycle.rfl, rfl⟩
      · rcases hfin2 i with rfl | rfl
        · exact ⟨M.ρ x, ⟨1, by rw [zpow_one, hρ'_0]⟩, congrArg some (M.vtx_rot x).symm⟩
        · exact (hz rfl).elim
    have hstep_inl : ∀ d : Fin M.n, ρ'.SameCycle (Sum.inl d) (Sum.inl (M.ρ d)) := fun d ↦ by
      by_cases hdx : d = x
      · subst hdx
        exact ⟨2, by rw [zpow_two, Perm.mul_apply, hρ'_x, hρ'_0]⟩
      · exact ⟨1, by rw [zpow_one, hρ'_ne d hdx]⟩
    have hsc_inl : ∀ d₁ d₂ : Fin M.n, M.ρ.SameCycle d₁ d₂ →
        ρ'.SameCycle (Sum.inl d₁) (Sum.inl d₂) := by
      intro d₁ d₂ hsc
      obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
      rw [← hk]
      clear hk hsc d₂
      induction k with
      | zero => exact Perm.SameCycle.rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (hstep_inl _)
    have hinv_v : ∀ y, vtx' (ρ'⁻¹ y) = vtx' y := fun y ↦ by
      rw [← hρ'_pres_vtx (ρ'⁻¹ y)]
      congr 1; rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    intro z₁ z₂
    constructor
    · rintro ⟨k, rfl⟩
      induction k using Int.induction_on with
      | zero => rfl
      | succ k ih =>
        rw [add_comm (k : ℤ) 1, zpow_one_add, Perm.mul_apply, hρ'_pres_vtx, ih]
      | pred k ih =>
        rw [show (-↑k - 1 : ℤ) = -1 + (-↑k) by ring, zpow_add, Perm.mul_apply, zpow_neg_one,
          hinv_v, ih]
    · intro hv12
      by_cases h1 : z₁ = Sum.inr 1
      · subst h1
        have h2 : z₂ = Sum.inr 1 := by
          rcases z₂ with d | i
          · exact absurd hv12 (by simp [vtx'])
          · fin_cases i
            · exact absurd hv12 (by simp [vtx'])
            · rfl
        subst h2; exact Perm.SameCycle.rfl
      · have h2 : z₂ ≠ Sum.inr 1 := by
          intro h; subst h
          obtain ⟨d, _, hd⟩ := hto_inl z₁ h1
          rw [hd] at hv12; exact absurd hv12 (by simp [vtx'])
        obtain ⟨d₁, hsc1, hv1⟩ := hto_inl z₁ h1
        obtain ⟨d₂, hsc2, hv2⟩ := hto_inl z₂ h2
        rw [hv1, hv2, Option.some.injEq] at hv12
        exact hsc1.trans ((hsc_inl d₁ d₂ ((M.hvtx_sameCycle d₁ d₂).mpr hv12)).trans hsc2.symm)
  have hconn' : IsPretransitive (Subgroup.closure ({ρ', α'} : Set (Perm X))) X := by
    let G' : SimpleGraph (Option W) :=
      SimpleGraph.fromRel fun u v ↦ ∃ z : X, vtx' z = u ∧ vtx' (α' z) = v
    have hG'conn : G'.Connected := by
      refine Connected.mk fun u v ↦ ?_
      have hto : ∀ w : Option W, G'.Reachable (some (M.vtx x)) w := by
        rintro (_ | w)
        · exact SimpleGraph.Adj.reachable ⟨by simp, Or.inl ⟨Sum.inr 0, rfl, by rw [hα'_0]⟩⟩
        · obtain ⟨p⟩ := M.connected_toSimpleGraph (M.vtx x) w
          have hlift : ∀ {a b : W}, M.toSimpleGraph.Walk a b → G'.Reachable (some a) (some b) := by
            intro a b q
            induction q with
            | nil => exact Reachable.refl _
            | @cons a b c hab _ ihq =>
              obtain ⟨hne, d, h1, h2⟩ := hab
              have hadj : G'.Adj (some a) (some b) :=
                ⟨fun h ↦ hne (Option.some.inj h), Or.inl ⟨Sum.inl d, by simp [vtx', h1],
                  by rw [hα'_inl]; simp [vtx', h2]⟩⟩
              exact hadj.reachable.trans ihq
          exact hlift p
      exact (hto u).symm.trans (hto v)
    exact isPretransitive_of_connected_covered hsame' hG'conn fun {u v} huv ↦ by
      rcases huv.2 with ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩
      · exact ⟨z, h1, h2⟩
      · exact ⟨α' z, h2, by rw [hα' z]; exact h1⟩
  let _ : Nonempty X := ⟨Sum.inr 0⟩
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let M' : Q4CMap (Option W) := ofPerm ρ' α' vtx' hα' hconn' hsurj' hsame' heuler'
  let ι : Fin M.n ↪ Fin M'.n := ⟨fun d ↦ e (Sum.inl d), fun a b h ↦ Sum.inl.inj (e.injective h)⟩
  let p : Fin M'.n := e (Sum.inr 0)
  let q : Fin M'.n := e (Sum.inr 1)
  refine ⟨M', ι, p, q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨d, hd⟩; exact Sum.inl_ne_inr (e.injective hd)
  · rintro ⟨d, hd⟩; exact Sum.inl_ne_inr (e.injective hd)
  · intro h; have := Sum.inr.inj (e.injective h); exact absurd this (by decide)
  · intro d; change vtx' (e.symm (e (Sum.inl d))) = some (M.vtx d); rw [e.symm_apply_apply]
  · change vtx' (e.symm (e (Sum.inr 0))) = some (M.vtx x); rw [e.symm_apply_apply]
  · change vtx' (e.symm (e (Sum.inr 1))) = none; rw [e.symm_apply_apply]
  · change e (α' (e.symm (e (Sum.inr 0)))) = e (Sum.inr 1); rw [e.symm_apply_apply, hα'_0]
  · change e (α' (e.symm (e (Sum.inr 1)))) = e (Sum.inr 0); rw [e.symm_apply_apply, hα'_1]
  · intro d; change e (α' (e.symm (e (Sum.inl d)))) = e (Sum.inl (M.α d))
    rw [e.symm_apply_apply, hα'_inl]
  · change e (α' (e.symm (e (ρ' (e.symm (e (Sum.inl x))))))) = e (Sum.inr 1)
    rw [e.symm_apply_apply, e.symm_apply_apply, hρ'_x, hα'_0]
  · change e (α' (e.symm (e (ρ' (e.symm (e (Sum.inr 1))))))) = e (Sum.inr 0)
    rw [e.symm_apply_apply, e.symm_apply_apply, hρ'_1, hα'_1]
  · change e (α' (e.symm (e (ρ' (e.symm (e (Sum.inr 0))))))) = e (Sum.inl (M.facePerm x))
    rw [e.symm_apply_apply, e.symm_apply_apply, hρ'_0, hα'_inl]; rfl
  · intro d hdx
    change e (α' (e.symm (e (ρ' (e.symm (e (Sum.inl d))))))) = e (Sum.inl (M.facePerm d))
    rw [e.symm_apply_apply, e.symm_apply_apply, hρ'_ne d hdx, hα'_inl]; rfl

/-- Add a single chord between `q` and `y` (`q ≠ y`, `M.facePerm.SameCycle q y`), leaving all
other faces untouched and keeping `ι q` in the same face cycle as `ι (M.facePerm y)`. -/
private theorem exists_addChordInFace (M : Q4CMap W) (q y : Fin M.n)
    (hqy : q ≠ y) (hsc : M.facePerm.SameCycle q y) :
    ∃ (M' : Q4CMap W) (ι : Fin M.n ↪ Fin M'.n),
      (∀ d, M'.vtx (ι d) = M.vtx d) ∧
      M.toSimpleGraph ≤ M'.toSimpleGraph ∧
      (M.vtx q ≠ M.vtx y → M'.toSimpleGraph.Adj (M.vtx q) (M.vtx y)) ∧
      M'.facePerm.SameCycle (ι q) (ι (M.facePerm y)) ∧
      (∀ d, d ≠ q → d ≠ y → M'.facePerm (ι d) = ι (M.facePerm d)) ∧
      (∀ d, ¬ M.facePerm.SameCycle q d → ¬ M'.facePerm.SameCycle (ι q) (ι d)) := by
  obtain ⟨M₁, ι₁, p₀, hp₀_out, _, hv₁, hvp₀, hαp₀, hα₁, _, _, _, hf₁_q, hf₁_p₀, hf₁_ne⟩ :=
    M.exists_insertDart q
  obtain ⟨M₂, ι₂, q_new, hqn_out, _, hv₂, hvqn, hαqn, hα₂, _, _, _, hf₂_y, hf₂_qn, hf₂_ne⟩ :=
    M₁.exists_insertDart (ι₁ y)
  let ι : Fin M.n ↪ Fin M₂.n := ι₁.trans ι₂
  have hι : ∀ d, ι d = ι₂ (ι₁ d) := fun _ ↦ rfl
  let p : Fin M₂.n := ι₂ p₀
  have hp_out : p ∉ Set.range ι := fun ⟨d, hd⟩ ↦ hp₀_out ⟨d, ι₂.injective hd⟩
  have hqn_out' : q_new ∉ Set.range ι := fun ⟨d, hd⟩ ↦ hqn_out ⟨ι₁ d, hd⟩
  have hpqn : p ≠ q_new := fun h ↦ hqn_out ⟨p₀, h⟩
  have hι_ne_p : ∀ d, ι d ≠ p := fun d h ↦ hp_out ⟨d, h⟩
  have hι_ne_qn : ∀ d, ι d ≠ q_new := fun d h ↦ hqn_out' ⟨d, h⟩
  have hι₁_qy : ι₁ q ≠ ι₁ y := fun h ↦ hqy (ι₁.injective h)
  have hsc₁ : M₁.facePerm.SameCycle p₀ (ι₁ y) := by
    have hstep : ∀ d : Fin M.n, M₁.facePerm.SameCycle (ι₁ d) (ι₁ (M.facePerm d)) := fun d ↦ by
      by_cases hdq : d = q
      · subst hdq
        exact ⟨2, by rw [zpow_two, Perm.mul_apply, hf₁_q, hf₁_p₀]⟩
      · exact ⟨1, by rw [zpow_one, hf₁_ne d hdq]⟩
    have hsc_lift : ∀ d : Fin M.n, M.facePerm.SameCycle q d →
        M₁.facePerm.SameCycle (ι₁ q) (ι₁ d) := by
      intro d hd
      obtain ⟨k, hk⟩ := hd.exists_nat_pow_eq
      rw [← hk]
      clear hk hd d
      induction k with
      | zero => exact Perm.SameCycle.rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (hstep _)
    exact (Perm.SameCycle.symm ⟨1, by rw [zpow_one, hf₁_q]⟩).trans (hsc_lift y hsc)
  have hsc₂ : M₂.facePerm.SameCycle p q_new := by
    have hstep : ∀ d : Fin M₁.n, M₂.facePerm.SameCycle (ι₂ d) (ι₂ (M₁.facePerm d)) := fun d ↦ by
      by_cases hdy : d = ι₁ y
      · subst hdy
        exact ⟨2, by rw [zpow_two, Perm.mul_apply, hf₂_y, hf₂_qn]⟩
      · exact ⟨1, by rw [zpow_one, hf₂_ne d hdy]⟩
    have hsc_lift : M₂.facePerm.SameCycle (ι₂ p₀) (ι₂ (ι₁ y)) := by
      obtain ⟨k, hk⟩ := hsc₁.exists_nat_pow_eq
      rw [← hk]
      clear hk hsc₁
      induction k with
      | zero => exact Perm.SameCycle.rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (hstep _)
    exact hsc_lift.trans ⟨1, by rw [zpow_one, hf₂_y]⟩
  have hαp₂ : M₂.α p = p := by rw [hα₂, hαp₀]
  let M' : Q4CMap W := M₂.addChord p q_new hpqn hαp₂ hαqn hsc₂
  have hf'_eq : ∀ d' : Fin M₂.n, M'.facePerm d' = Equiv.swap p q_new (M₂.facePerm d') := fun d' ↦ by
    change (Equiv.swap p q_new * M₂.α * M₂.ρ) d' = Equiv.swap p q_new (M₂.facePerm d')
    rw [mul_assoc]; rfl
  let ι' : Fin M.n ↪ Fin M'.n := ι
  let qn' : Fin M'.n := q_new
  have hf'_q : M'.facePerm (ι' q) = qn' := by
    exact (hf'_eq (ι q)).trans (by rw [hι, hf₂_ne (ι₁ q) hι₁_qy, hf₁_q, Equiv.swap_apply_left])
  have hf'_qn : M'.facePerm qn' = ι' (M.facePerm y) := by
    exact (hf'_eq q_new).trans (by
      rw [hf₂_qn, hf₁_ne y hqy.symm]
      exact Equiv.swap_apply_of_ne_of_ne (hι_ne_p _) (hι_ne_qn _))
  have hf'_ne : ∀ d, d ≠ q → d ≠ y → M'.facePerm (ι' d) = ι' (M.facePerm d) := fun d hdq hdy ↦
    (hf'_eq (ι d)).trans (by
      rw [hι, hf₂_ne (ι₁ d) (fun h ↦ hdy (ι₁.injective h)), hf₁_ne d hdq]
      exact Equiv.swap_apply_of_ne_of_ne (hι_ne_p _) (hι_ne_qn _))
  refine ⟨M', ι', fun d ↦ by change M₂.vtx (ι₂ (ι₁ d)) = M.vtx d; rw [hv₂, hv₁], ?_, ?_, ?_,
    hf'_ne, ?_⟩
  · intro u v ⟨hne, d, h1, h2⟩
    refine ⟨hne, ι' d, ?_, ?_⟩
    · change M₂.vtx (ι₂ (ι₁ d)) = u; rw [hv₂, hv₁]; exact h1
    · change M₂.vtx ((Equiv.swap p q_new * M₂.α) (ι₂ (ι₁ d))) = v
      rw [Perm.mul_apply, hα₂, hα₁, ← hι, Equiv.swap_apply_of_ne_of_ne (hι_ne_p _) (hι_ne_qn _),
        hι, hv₂, hv₁]
      exact h2
  · intro hne
    refine ⟨hne, p, ?_, ?_⟩
    · change M₂.vtx (ι₂ p₀) = M.vtx q; rw [hv₂, hvp₀]
    · change M₂.vtx ((Equiv.swap p q_new * M₂.α) p) = M.vtx y
      rw [Perm.mul_apply, hαp₂, Equiv.swap_apply_left, hvqn, hv₁]
  · exact ⟨2, by rw [zpow_two, Perm.mul_apply, hf'_q, hf'_qn]⟩
  · intro d hd_out hsc'
    have hinv_orbit : ∀ z : Fin M.n, ¬ M.facePerm.SameCycle q z →
        M'.facePerm (ι' z) = ι' (M.facePerm z) ∧ ¬ M.facePerm.SameCycle q (M.facePerm z) := by
      intro z hz
      have hzq : z ≠ q := fun h ↦ hz (h ▸ Perm.SameCycle.rfl)
      have hzy : z ≠ y := fun h ↦ hz (h ▸ hsc)
      exact ⟨hf'_ne z hzq hzy, fun h ↦ hz (h.trans ⟨-1, by rw [zpow_neg_one]; simp⟩)⟩
    obtain ⟨k, hk⟩ := hsc'.symm.exists_nat_pow_eq
    have hpow : ∀ t : ℕ, (M'.facePerm ^ t) (ι' d) = ι' ((M.facePerm ^ t) d) ∧
        ¬ M.facePerm.SameCycle q ((M.facePerm ^ t) d) := by
      intro t
      induction t with
      | zero => exact ⟨rfl, hd_out⟩
      | succ t ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih.1]
        exact hinv_orbit _ ih.2
    have heq := (hpow k).1.symm.trans hk
    have hq_eq : (M.facePerm ^ k) d = q := ι'.injective heq
    exact (hpow k).2 (hq_eq ▸ Perm.SameCycle.rfl)

/-- Insert a fresh vertex `none : Option W` inside the face of `x : Fin M.n`, adjacent to every
vertex of `M.faceVerts x`, leaving every other face cycle of `M` completely intact. -/
theorem exists_addStarInFace (M : Q4CMap W) (x : Fin M.n) :
    ∃ (M' : Q4CMap (Option W)) (ι : Fin M.n ↪ Fin M'.n),
      (∀ d, M'.vtx (ι d) = some (M.vtx d)) ∧
      (∀ u v, M.toSimpleGraph.Adj u v → M'.toSimpleGraph.Adj (some u) (some v)) ∧
      (∀ u ∈ M.faceVerts x, M'.toSimpleGraph.Adj none (some u)) ∧
      (∀ d, ¬ M.facePerm.SameCycle x d → M'.facePerm (ι d) = ι (M.facePerm d)) ∧
      (∀ d₁ d₂, ¬ M.facePerm.SameCycle x d₁ →
        (M'.facePerm.SameCycle (ι d₁) (ι d₂) ↔ M.facePerm.SameCycle d₁ d₂)) := by
  classical
  obtain ⟨M₀, ι₀, p₀, q₀, hp₀_out, hq₀_out, _, hv₀, hvp₀, hvq₀, _, hαq₀, hα₀,
    hf₀_x, hf₀_q₀, hf₀_p₀, hf₀_ne⟩ := M.exists_addLeafInFace x
  have hstep_chain : ∀ (L : List (Fin M.n)) (M_c : Q4CMap (Option W))
      (ι_c : Fin M.n ↪ Fin M_c.n) (q_c : Fin M_c.n),
      q_c ∉ Set.range ι_c →
      M_c.vtx q_c = none →
      (∀ d, M_c.vtx (ι_c d) = some (M.vtx d)) →
      (∀ u v, M.toSimpleGraph.Adj u v → M_c.toSimpleGraph.Adj (some u) (some v)) →
      (∀ d, ¬ M.facePerm.SameCycle x d → M_c.facePerm (ι_c d) = ι_c (M.facePerm d)) →
      (∀ d, ¬ M.facePerm.SameCycle x d → ¬ M_c.facePerm.SameCycle q_c (ι_c d)) →
      L.Nodup →
      (∀ d ∈ L, M.facePerm.SameCycle x d) →
      (∀ i (hi : i + 1 < L.length), M_c.facePerm (ι_c L[i]) = ι_c L[i + 1]) →
      (∀ hne : L ≠ [], M_c.facePerm.SameCycle q_c (ι_c (L.head hne))) →
      ∃ (M' : Q4CMap (Option W)) (ι' : Fin M.n ↪ Fin M'.n),
        (∀ d, M'.vtx (ι' d) = some (M.vtx d)) ∧
        (∀ u v, M.toSimpleGraph.Adj u v → M'.toSimpleGraph.Adj (some u) (some v)) ∧
        (∀ u, M_c.toSimpleGraph.Adj none u → M'.toSimpleGraph.Adj none u) ∧
        (∀ d ∈ L, M'.toSimpleGraph.Adj none (some (M.vtx d))) ∧
        (∀ d, ¬ M.facePerm.SameCycle x d → M'.facePerm (ι' d) = ι' (M.facePerm d)) := by
    intro L
    induction L with
    | nil =>
      intro M_c ι_c _ _ _ hv_c hadj_c hf_c _ _ _ _ _
      exact ⟨M_c, ι_c, hv_c, hadj_c, fun _ h ↦ h, fun _ h ↦ (List.not_mem_nil h).elim, hf_c⟩
    | cons y L' ih =>
      intro M_c ι_c q_c hq_out hvq_c hv_c hadj_c hf_c hdisj_c hnodup hmem hchain hhead
      have hqy : q_c ≠ ι_c y := fun h ↦ hq_out ⟨y, h.symm⟩
      have hsc_qy : M_c.facePerm.SameCycle q_c (ι_c y) := hhead (List.cons_ne_nil y L')
      obtain ⟨M₁, ι₁, hv₁, hle₁, hadj_qy, hsc_next, hf₁_ne, hdisj₁⟩ :=
        M_c.exists_addChordInFace q_c (ι_c y) hqy hsc_qy
      let ι_next : Fin M.n ↪ Fin M₁.n := ι_c.trans ι₁
      have hι_next : ∀ d, ι_next d = ι₁ (ι_c d) := fun _ ↦ rfl
      have hq_next_out : ι₁ q_c ∉ Set.range ι_next := fun ⟨d, hd⟩ ↦ hq_out ⟨d, ι₁.injective hd⟩
      have hv_next : ∀ d, M₁.vtx (ι_next d) = some (M.vtx d) := fun d ↦ by
        rw [hι_next, hv₁, hv_c]
      have hadj_next : ∀ u v, M.toSimpleGraph.Adj u v → M₁.toSimpleGraph.Adj (some u) (some v) :=
        fun u v h ↦ hle₁ (hadj_c u v h)
      have hf_next : ∀ d, ¬ M.facePerm.SameCycle x d →
          M₁.facePerm (ι_next d) = ι_next (M.facePerm d) := fun d hd ↦ by
        have hdq : ι_c d ≠ q_c := fun h ↦ hq_out ⟨d, h⟩
        have hdy : ι_c d ≠ ι_c y := fun h ↦
          hd ((ι_c.injective h) ▸ hmem y List.mem_cons_self)
        rw [hι_next, hι_next, hf₁_ne (ι_c d) hdq hdy, hf_c d hd]
      have hdisj_next : ∀ d, ¬ M.facePerm.SameCycle x d →
          ¬ M₁.facePerm.SameCycle (ι₁ q_c) (ι_next d) := fun d hd ↦
        hdisj₁ (ι_c d) (hdisj_c d hd)
      have hnodup' : L'.Nodup := (List.nodup_cons.mp hnodup).2
      have hy_notin : y ∉ L' := (List.nodup_cons.mp hnodup).1
      have hmem' : ∀ d ∈ L', M.facePerm.SameCycle x d := fun d hd ↦
        hmem d (List.mem_cons_of_mem y hd)
      have hchain' : ∀ i (hi : i + 1 < L'.length),
          M₁.facePerm (ι_next L'[i]) = ι_next L'[i + 1] := fun i hi ↦ by
        have hne_q : ι_c L'[i] ≠ q_c := fun h ↦ hq_out ⟨L'[i], h⟩
        have hne_y : ι_c L'[i] ≠ ι_c y := fun h ↦
          hy_notin ((ι_c.injective h) ▸ List.getElem_mem _)
        rw [hι_next, hι_next, hf₁_ne (ι_c L'[i]) hne_q hne_y]
        exact congrArg ι₁ (hchain (i + 1) (by simp; omega))
      have hhead' : ∀ hne : L' ≠ [], M₁.facePerm.SameCycle (ι₁ q_c) (ι_next (L'.head hne)) := by
        intro hne
        have hlen : 0 < L'.length := List.length_pos_of_ne_nil hne
        have h0 := hchain 0 (by simp; omega)
        change M_c.facePerm (ι_c y) = ι_c (L'[0]) at h0
        have hhead_eq : L'.head hne = L'[0] := List.head_eq_getElem hne
        rw [hhead_eq, hι_next, ← h0]
        exact hsc_next
      obtain ⟨M', ι', hv', hadj', hkeep', hL', hf'⟩ := ih M₁ ι_next (ι₁ q_c) hq_next_out
        (by rw [hv₁, hvq_c]) hv_next hadj_next hf_next hdisj_next hnodup' hmem' hchain' hhead'
      refine ⟨M', ι', hv', hadj', fun u hu ↦ hkeep' u (hle₁ hu), ?_, hf'⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · apply hkeep'
        have hne : M_c.vtx q_c ≠ M_c.vtx (ι_c d) := by rw [hvq_c, hv_c]; simp
        have h := hadj_qy hne
        rwa [hvq_c, hv_c] at h
      · exact hL' d hd'
  -- Build the list `L` of all darts in `x`'s face cycle after `x` (excluding `x` itself).
  have hfin_per : ∃ k : ℕ, 0 < k ∧ (M.facePerm ^ k) x = x := by
    obtain ⟨k, hk0, hk⟩ := (isOfFinOrder_of_finite M.facePerm).exists_pow_eq_one
    exact ⟨k, hk0, by rw [hk]; rfl⟩
  let k := Nat.find hfin_per
  have hk_pos : 0 < k := (Nat.find_spec hfin_per).1
  have hk_eq : (M.facePerm ^ k) x = x := (Nat.find_spec hfin_per).2
  have hk_min : ∀ j, 0 < j → j < k → (M.facePerm ^ j) x ≠ x := fun j hj0 hjk ↦
    fun h ↦ Nat.find_min hfin_per hjk ⟨hj0, h⟩
  let L : List (Fin M.n) := List.ofFn (fun i : Fin (k - 1) ↦ (M.facePerm ^ (i.1 + 1)) x)
  have hL_nodup : L.Nodup := by
    rw [List.nodup_ofFn]
    intro i j hij
    by_contra hne
    have hlt_aux : ∀ a b : Fin (k - 1), a.1 < b.1 →
        (M.facePerm ^ (a.1 + 1)) x = (M.facePerm ^ (b.1 + 1)) x → False := by
      intro a b hlt hab
      have hdiff : (M.facePerm ^ (b.1 - a.1)) x = x := by
        apply (M.facePerm ^ (a.1 + 1)).injective
        rw [← Perm.mul_apply, ← pow_add, show a.1 + 1 + (b.1 - a.1) = b.1 + 1 by omega]
        exact hab.symm
      exact hk_min (b.1 - a.1) (by omega) (by omega) hdiff
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · exact hlt_aux i j hlt hij
    · exact hlt_aux j i hgt hij.symm
  have hL_mem : ∀ d ∈ L, M.facePerm.SameCycle x d := by
    intro d hd
    rw [List.mem_ofFn] at hd
    obtain ⟨i, rfl⟩ := hd
    exact ⟨(i.1 + 1 : ℕ), by rw [zpow_natCast]⟩
  have hL_chain : ∀ i (hi : i + 1 < L.length), M₀.facePerm (ι₀ L[i]) = ι₀ L[i + 1] := by
    intro i hi
    simp only [L, List.length_ofFn] at hi
    simp only [L, List.getElem_ofFn]
    have hne_x : (M.facePerm ^ (i + 1)) x ≠ x := hk_min (i + 1) (by omega) (by omega)
    rw [hf₀_ne _ hne_x, ← Perm.mul_apply, ← pow_succ']
  have hL_head : ∀ hne : L ≠ [], M₀.facePerm.SameCycle q₀ (ι₀ (L.head hne)) := by
    intro hne
    rw [List.head_eq_getElem hne]
    simp only [L, List.getElem_ofFn, zero_add, pow_one]
    exact ⟨2, by rw [zpow_two, Perm.mul_apply, hf₀_q₀, hf₀_p₀]⟩
  have hdisj₀ : ∀ d, ¬ M.facePerm.SameCycle x d → ¬ M₀.facePerm.SameCycle q₀ (ι₀ d) := by
    intro d hd hsc
    obtain ⟨t, ht⟩ := hsc.symm.exists_nat_pow_eq
    have hpow : ∀ r : ℕ, (M₀.facePerm ^ r) (ι₀ d) = ι₀ ((M.facePerm ^ r) d) ∧
        ¬ M.facePerm.SameCycle x ((M.facePerm ^ r) d) := by
      intro r
      induction r with
      | zero => exact ⟨rfl, hd⟩
      | succ r ihr =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihr.1]
        have hne : (M.facePerm ^ r) d ≠ x := fun h ↦ ihr.2 (h ▸ Perm.SameCycle.rfl)
        exact ⟨hf₀_ne _ hne, fun h ↦ ihr.2 (h.trans ⟨-1, by rw [zpow_neg_one]; simp⟩)⟩
    exact hq₀_out ⟨(M.facePerm ^ t) d, (hpow t).1.symm.trans ht⟩
  have hadj₀ : ∀ u v, M.toSimpleGraph.Adj u v → M₀.toSimpleGraph.Adj (some u) (some v) := by
    intro u v ⟨hne, d, h1, h2⟩
    refine ⟨fun h ↦ hne (Option.some.inj h), ι₀ d, ?_, ?_⟩
    · rw [hv₀, h1]
    · rw [hα₀, hv₀, h2]
  have hf₀_out : ∀ d, ¬ M.facePerm.SameCycle x d → M₀.facePerm (ι₀ d) = ι₀ (M.facePerm d) :=
    fun d hd ↦ hf₀_ne d (fun h ↦ hd (h ▸ Perm.SameCycle.rfl))
  obtain ⟨M', ι', hv', hadj', hkeep', hL', hf'⟩ :=
    hstep_chain L M₀ ι₀ q₀ hq₀_out hvq₀ hv₀ hadj₀ hf₀_out hdisj₀
      hL_nodup hL_mem hL_chain hL_head
  refine ⟨M', ι', hv', hadj', ?_, hf', ?_⟩
  · rintro u ⟨d, hsc, rfl⟩
    obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
    set r := t % k
    have hmod : (M.facePerm ^ r) x = d := by
      rw [← ht]
      have hdiv : t = r + k * (t / k) := by
        rw [add_comm]
        exact (Nat.div_add_mod t k).symm
      rw [hdiv, pow_add, Perm.mul_apply]
      have hmul : ∀ n : ℕ, (M.facePerm ^ (k * n)) x = x := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hk_eq, ihn]
      rw [hmul]
    by_cases hr0 : r = 0
    · have hdx : d = x := by rw [← hmod, hr0]; rfl
      subst hdx
      apply hkeep'
      refine ⟨by simp, q₀, hvq₀, ?_⟩
      rw [hαq₀, hvp₀]
    · have hrlt : r < k := Nat.mod_lt t hk_pos
      have hd_mem : d ∈ L := by
        rw [List.mem_ofFn]
        exact ⟨⟨r - 1, by omega⟩, by dsimp only; rw [show r - 1 + 1 = r by omega]; exact hmod⟩
      exact hL' d hd_mem
  · intro d₁ d₂ hd₁
    have hpow : ∀ t : ℕ, (M'.facePerm ^ t) (ι' d₁) = ι' ((M.facePerm ^ t) d₁) ∧
        ¬ M.facePerm.SameCycle x ((M.facePerm ^ t) d₁) := by
      intro t
      induction t with
      | zero => exact ⟨rfl, hd₁⟩
      | succ t ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih.1]
        exact ⟨hf' _ ih.2, fun h ↦ ih.2 (h.trans ⟨-1, by rw [zpow_neg_one]; simp⟩)⟩
    constructor
    · intro hsc
      obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
      exact ⟨t, by rw [zpow_natCast]; exact ι'.injective ((hpow t).1.symm.trans ht)⟩
    · intro hsc
      obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
      exact ⟨t, by rw [zpow_natCast, (hpow t).1, ht]⟩

end Q4CMap

end SimpleGraph
