module

public import PaperLib.GroupTheory.Perm.HighlyHomogeneous.Relations

import PaperLib.SetTheory.Cardinal.PartitionCalculus
import Mathlib.GroupTheory.OrderOfElement

/-!
# Ramsey Canonicalization, Weight-Zero Dichotomy, and Low-Transitivity Cases

This module develops the Ramsey-theoretic foundation for Cameron's classification of highly
homogeneous infinite permutation groups:

1. **Deletion-Sign Formula** (`Equiv.Perm.delPerm`, `Equiv.Perm.sign_delPerm`): removing index `i`
   and value `σ i` from `σ : Equiv.Perm (Fin (m + 1))` multiplies `sign σ` by
   `(-1) ^ (i.val + (σ i).val)`.
2. **Ramsey Canonicalization** (`Equiv.Perm.cosetPerm`, `Equiv.Perm.IsRamseyCanonical`,
   `Equiv.Perm.exists_ramseySubseq_le`): every injection `ℕ ↪ S` admits a subsequence whose finite
   coset action patterns are constant subgroups `H_m ≤ Equiv.Perm (Fin m)` for all `m ≤ M`, closed
   under `delPerm`, with `IsMultiplyPretransitive G S m ↔ H_m = ⊤`.
3. **Weight-Zero & Boundary-Layer Dichotomy** (`Equiv.Perm.intransitive_ramsey_dichotomy`): if an
   intransitive Ramsey subgroup `H_m` (`m ≥ 2`) occurs, then either `G` fails to be `2`-transitive
   (`r' = 0`) or `H_3` fixes `1 : Fin 3` (`0 < r'`).
4. **Non-2-Transitive and Intransitive-`H_3` Classification**
   (`Equiv.Perm.denseLinearOrder_of_not_two_pretransitive`,
   `Equiv.Perm.denseBetweenness_of_two_pretransitive_fixes_one`): constructs the dense unbounded
   linear order `≤` or dense linear betweenness `B` and proves density of `G` in `Aut(S, ≤)` or
   `Aut(S, B)`.

## Main declarations

- `Equiv.Perm.delPerm`, `Equiv.Perm.succAbove_delPerm`,
  `Equiv.Perm.decomposeFin_symm_zero_delPerm`, `Equiv.Perm.sign_delPerm`.
- `Equiv.Perm.cosetPerm`, `Equiv.Perm.IsRamseyCanonical`, `Equiv.Perm.exists_ramseySubseq_le`,
  `Equiv.Perm.IsRamseyCanonical.delPerm_mem`,
  `Equiv.Perm.IsRamseyCanonical.isMultiplyPretransitive_iff`.
- `Equiv.Perm.intransitive_ramsey_dichotomy`,
  `Equiv.Perm.denseLinearOrder_of_not_two_pretransitive`,
  `Equiv.Perm.denseBetweenness_of_two_pretransitive_fixes_one`.
-/

@[expose] public section

open MulAction

namespace Equiv.Perm

section DeletionSign

/-- Delete index `i : Fin (m + 1)` and value `σ i` from `σ : Equiv.Perm (Fin (m + 1))`,
producing a permutation of `Fin m` via `Fin.succAbove`. -/
def delPerm {m : ℕ} (i : Fin (m + 1)) (σ : Perm (Fin (m + 1))) : Perm (Fin m) where
  toFun j := (finSuccAboveEquiv (σ i)).symm
    ⟨σ (i.succAbove j), fun h ↦ i.succAbove_ne j (σ.injective h)⟩
  invFun k := (finSuccAboveEquiv i).symm
    ⟨σ.symm ((σ i).succAbove k), fun h ↦ (σ i).succAbove_ne k (by simpa using congrArg σ h)⟩
  left_inv j := by
    apply Fin.succAbove_right_injective (p := i)
    let x : {x : Fin (m + 1) // x ≠ σ i} :=
      ⟨σ (i.succAbove j), fun h ↦ i.succAbove_ne j (σ.injective h)⟩
    have hx : (finSuccAboveEquiv (σ i) ((finSuccAboveEquiv (σ i)).symm x)).1 = x.1 :=
      congrArg Subtype.val ((finSuccAboveEquiv (σ i)).apply_symm_apply x)
    let k : Fin m := (finSuccAboveEquiv (σ i)).symm x
    let z : {x : Fin (m + 1) // x ≠ i} :=
      ⟨σ.symm ((σ i).succAbove k), fun h ↦ (σ i).succAbove_ne k (by simpa using congrArg σ h)⟩
    have hz : (finSuccAboveEquiv i ((finSuccAboveEquiv i).symm z)).1 = z.1 :=
      congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply z)
    have hz' : i.succAbove ((finSuccAboveEquiv i).symm z) = z.1 := hz
    have hx' : (σ i).succAbove k = x.1 := hx
    change i.succAbove ((finSuccAboveEquiv i).symm z) = i.succAbove j
    rw [hz']; dsimp [z]; rw [hx']; exact σ.symm_apply_apply _
  right_inv k := by
    apply Fin.succAbove_right_injective (p := σ i)
    let x : {x : Fin (m + 1) // x ≠ i} :=
      ⟨σ.symm ((σ i).succAbove k), fun h ↦ (σ i).succAbove_ne k (by simpa using congrArg σ h)⟩
    have hx : (finSuccAboveEquiv i ((finSuccAboveEquiv i).symm x)).1 = x.1 :=
      congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply x)
    let j : Fin m := (finSuccAboveEquiv i).symm x
    let z : {x : Fin (m + 1) // x ≠ σ i} :=
      ⟨σ (i.succAbove j), fun h ↦ i.succAbove_ne j (σ.injective h)⟩
    have hz : (finSuccAboveEquiv (σ i) ((finSuccAboveEquiv (σ i)).symm z)).1 = z.1 :=
      congrArg Subtype.val ((finSuccAboveEquiv (σ i)).apply_symm_apply z)
    have hz' : (σ i).succAbove ((finSuccAboveEquiv (σ i)).symm z) = z.1 := hz
    have hx' : i.succAbove j = x.1 := hx
    change (σ i).succAbove ((finSuccAboveEquiv (σ i)).symm z) = (σ i).succAbove k
    rw [hz']; dsimp [z]; rw [hx']; exact σ.apply_symm_apply _

@[simp]
theorem succAbove_delPerm {m : ℕ} (i : Fin (m + 1)) (σ : Perm (Fin (m + 1))) (j : Fin m) :
    (σ i).succAbove (delPerm i σ j) = σ (i.succAbove j) :=
  congrArg Subtype.val ((finSuccAboveEquiv (σ i)).apply_symm_apply
    ⟨σ (i.succAbove j), fun h ↦ i.succAbove_ne j (σ.injective h)⟩)

theorem decomposeFin_symm_zero_delPerm {m : ℕ} (i : Fin (m + 1)) (σ : Perm (Fin (m + 1))) :
    decomposeFin.symm (0, delPerm i σ) = (σ i).cycleRange * σ * i.cycleRange.symm := by
  ext j; cases j using Fin.cases with
  | zero => simp [mul_apply]
  | succ k =>
    have h1 : i.cycleRange.symm k.succ = i.succAbove k := by
      apply i.cycleRange.injective; simp
    have h2 : (σ i).cycleRange (σ (i.succAbove k)) = (delPerm i σ k).succ := by
      rw [← succAbove_delPerm i σ k, Fin.cycleRange_succAbove]
    simp [mul_apply, h1, h2]

/-- **Deletion Sign Formula**: deleting `i` and `σ i` multiplies the sign of `σ` by
`(-1) ^ (i.val + (σ i).val)`. -/
theorem sign_delPerm {m : ℕ} (i : Fin (m + 1)) (σ : Perm (Fin (m + 1))) :
    sign (delPerm i σ) = sign σ * (-1) ^ (i.val + (σ i).val) := by
  have h := congrArg sign (decomposeFin_symm_zero_delPerm i σ)
  simp only [decomposeFin.symm_sign, ↓reduceIte, one_mul, map_mul, Fin.sign_cycleRange] at h
  have hinv : sign i.cycleRange.symm = (-1 : ℤˣ) ^ i.val := by
    change sign i.cycleRange⁻¹ = _
    rw [map_inv, Fin.sign_cycleRange]
    exact Int.units_inv_eq_self _
  rw [h, hinv, pow_add]; rw [mul_comm ((-1 : ℤˣ) ^ (σ i).val) (sign σ), mul_assoc,
    mul_comm ((-1 : ℤˣ) ^ (σ i).val)]

end DeletionSign

section RamseyCanonicalization

/-- The set of permutations `π : Perm (Fin m)` realized by elements of `G` mapping `x ∘ a` onto
`x ∘ b ∘ π`. -/
def cosetPerm {S : Type*} (G : Subgroup (Perm S)) (x : ℕ ↪ S) {m : ℕ}
    (a b : Fin m ↪o ℕ) : Set (Perm (Fin m)) :=
  {π : Perm (Fin m) | ∃ g ∈ G, ∀ i : Fin m, g (x (a i)) = x (b (π i))}

theorem cosetPerm_def {S : Type*} (G : Subgroup (Perm S)) (x : ℕ ↪ S) {m : ℕ}
    (a b : Fin m ↪o ℕ) :
    cosetPerm G x a b = {π : Perm (Fin m) | ∃ g ∈ G, ∀ i : Fin m, g (x (a i)) = x (b (π i))} :=
  rfl

@[simp, grind =]
theorem mem_cosetPerm_iff {S : Type*} {G : Subgroup (Perm S)} {x : ℕ ↪ S} {m : ℕ}
    {a b : Fin m ↪o ℕ} {π : Perm (Fin m)} :
    π ∈ cosetPerm G x a b ↔ ∃ g ∈ G, ∀ i : Fin m, g (x (a i)) = x (b (π i)) := Iff.rfl

/-- `y : ℕ ↪ S` is *Ramsey-canonical at size `m` with subgroup `H`* for `G` if `cosetPerm G y a b`
equals `(H : Set (Perm (Fin m)))` for all order embeddings `a, b : Fin m ↪o ℕ`. -/
def IsRamseyCanonical {S : Type*} (G : Subgroup (Perm S)) (y : ℕ ↪ S) (m : ℕ)
    (H : Subgroup (Perm (Fin m))) : Prop :=
  ∀ a b : Fin m ↪o ℕ, cosetPerm G y a b = (H : Set (Perm (Fin m)))

theorem isRamseyCanonical_def {S : Type*} (G : Subgroup (Perm S)) (y : ℕ ↪ S) (m : ℕ)
    (H : Subgroup (Perm (Fin m))) :
    IsRamseyCanonical G y m H =
      (∀ a b : Fin m ↪o ℕ, cosetPerm G y a b = (H : Set (Perm (Fin m)))) := rfl

@[simp, grind =]
theorem isRamseyCanonical_iff {S : Type*} {G : Subgroup (Perm S)} {y : ℕ ↪ S} {m : ℕ}
    {H : Subgroup (Perm (Fin m))} :
    IsRamseyCanonical G y m H ↔
      ∀ a b : Fin m ↪o ℕ, cosetPerm G y a b = (H : Set (Perm (Fin m))) := Iff.rfl

theorem IsRamseyCanonical.comp {S : Type*} {G : Subgroup (Perm S)} {y : ℕ ↪ S} {m : ℕ}
    {H : Subgroup (Perm (Fin m))} (hy : IsRamseyCanonical G y m H) (φ : ℕ ↪o ℕ) :
    IsRamseyCanonical G (φ.toEmbedding.trans y) m H := fun a b ↦ hy (a.trans φ) (b.trans φ)

private lemma cosetPerm_mul {S : Type*} {G : Subgroup (Perm S)} {y : ℕ ↪ S} {m : ℕ}
    {a b c : Fin m ↪o ℕ} {π ρ : Perm (Fin m)}
    (hπ : π ∈ cosetPerm G y a b) (hρ : ρ ∈ cosetPerm G y b c) :
    ρ * π ∈ cosetPerm G y a c := by
  obtain ⟨g₁, hg₁, h1⟩ := hπ; obtain ⟨g₂, hg₂, h2⟩ := hρ
  exact ⟨g₂ * g₁, G.mul_mem hg₂ hg₁, fun i ↦ by simp only [mul_apply, h1 i, h2 (π i)]⟩

/-- Extract the finite permutation `π : Perm (Fin m)` induced by `g • range u = range v`. -/
theorem extract_finPerm_of_map_eq {S : Type*} {G : Subgroup (Perm S)} {m : ℕ}
    (u v : Fin m ↪ S) (g : G)
    (hg : (Finset.univ.map u).map (toPerm g).toEmbedding = Finset.univ.map v) :
    ∃ π : Perm (Fin m), ∀ i : Fin m, g.1 (u i) = v (π i) := by
  classical
  have hmem : ∀ i : Fin m, ∃ j : Fin m, v j = g.1 (u i) := fun i ↦ by
    obtain ⟨j, _, hjeq⟩ := Finset.mem_map.mp (hg ▸ Finset.mem_map.mpr
      ⟨u i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩)
    exact ⟨j, hjeq⟩
  let f : Fin m → Fin m := fun i ↦ (hmem i).choose
  have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦ u.injective (g.1.injective (by
    rw [← (hmem i₁).choose_spec, ← (hmem i₂).choose_spec]; exact congrArg v heq))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩),
    fun i ↦ ((hmem i).choose_spec).symm⟩

private lemma finset_subset_range_emb {S : Type*} {y : ℕ ↪ S} {M K : ℕ}
    (c : Fin M ↪o ℕ) {U : Finset S}
    (hsub : U ⊆ (Finset.univ.map c.toEmbedding).map y) (hcard : U.card = K) :
    ∃ b : Fin K ↪o Fin M, U = (Finset.univ.map (b.trans c).toEmbedding).map y := by
  classical
  let I : Finset (Fin M) := Finset.univ.filter (fun p ↦ y (c p) ∈ U)
  have hIU : I.map (c.toEmbedding.trans y) = U := by
    ext z; simp only [I, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_trans, Function.comp_apply]
    constructor
    · rintro ⟨p, hpU, rfl⟩; exact hpU
    · intro hzU
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp (hsub hzU)
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hn
      exact ⟨p, hzU, rfl⟩
  have hIc : I.card = K := by rw [← hIU, Finset.card_map] at hcard; exact hcard
  let b : Fin K ↪o Fin M := I.orderEmbOfFin hIc
  refine ⟨b, ?_⟩; rw [← hIU]; ext z
  simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding,
    RelEmbedding.coe_trans, Function.comp_apply, Function.Embedding.coe_trans]
  constructor
  · rintro ⟨p, hpI, rfl⟩
    have hp_b : p ∈ Finset.univ.map b.toEmbedding := by
      change p ∈ Finset.univ.map (I.orderEmbOfFin hIc).toEmbedding
      rw [Finset.map_orderEmbOfFin_univ]; exact hpI
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hp_b
    exact ⟨c (b i), ⟨i, rfl⟩, by simpa using congrArg (fun t ↦ y (c t)) hi⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨b i, Finset.orderEmbOfFin_mem I hIc i, rfl⟩

private lemma exists_ramseySubseq_single {S : Type*} {G : Subgroup (Perm S)}
    (hG : IsHighlyHomogeneous G S) (x : ℕ ↪ S) (m : ℕ) :
    ∃ (φ : ℕ ↪o ℕ) (H : Subgroup (Perm (Fin m))),
      IsRamseyCanonical G (φ.toEmbedding.trans x) m H := by
  classical
  let c₁ : (Fin m → ℕ) → Set (Perm (Fin m)) := fun u ↦ if hu : StrictMono u then
    cosetPerm G x (OrderEmbedding.ofStrictMono u hu) (OrderEmbedding.ofStrictMono u hu) else ∅
  obtain ⟨H₀, φ₁, hφ₁, hmono₁⟩ := Set.exists_strictMono_tuple_color c₁
  let eφ₁ := OrderEmbedding.ofStrictMono φ₁ hφ₁; let x₁ := eφ₁.toEmbedding.trans x
  have hx₁_diag : ∀ a : Fin m ↪o ℕ, cosetPerm G x₁ a a = H₀ := fun a ↦ by
    have h := hmono₁ a a.strictMono; simp only [c₁, hφ₁.comp a.strictMono, ↓reduceDIte] at h
    rw [← h]; ext π; simp [cosetPerm, x₁, eφ₁]
  let c₂ : (Fin (m + m) → ℕ) → Set (Perm (Fin m)) := fun w ↦ if hw : StrictMono w then
    cosetPerm G x₁ (OrderEmbedding.ofStrictMono (fun i ↦ w (Fin.castAdd m i))
      (fun _ _ hij ↦ hw (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij))))
      (OrderEmbedding.ofStrictMono (fun i ↦ w (Fin.natAdd m i))
      (fun _ _ hij ↦ hw (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij)))) else ∅
  obtain ⟨C, φ₂, hφ₂, hmono₂⟩ := Set.exists_strictMono_tuple_color c₂
  let eφ₂ := OrderEmbedding.ofStrictMono φ₂ hφ₂
  let φ := eφ₂.trans eφ₁; let y := φ.toEmbedding.trans x
  have hy_diag : ∀ a : Fin m ↪o ℕ, cosetPerm G y a a = H₀ := fun a ↦ hx₁_diag (a.trans eφ₂)
  have hy_pair : ∀ a b : Fin m ↪o ℕ, (∀ i j : Fin m, a i < b j) →
      cosetPerm G y a b = C := fun a b hab ↦ by
    let w : Fin (m + m) → ℕ := Fin.addCases a b
    have hw_l : ∀ i : Fin m, w (Fin.castAdd m i) = a i := fun i ↦ Fin.addCases_left i
    have hw_r : ∀ i : Fin m, w (Fin.natAdd m i) = b i := fun i ↦ Fin.addCases_right i
    have hw : StrictMono w := fun i j hij ↦ by
      induction i using Fin.addCases with
      | left i₁ => induction j using Fin.addCases with
        | left j₁ =>
          rw [hw_l, hw_l]
          exact a.strictMono (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij))
        | right j₂ => rw [hw_l, hw_r]; exact hab i₁ j₂
      | right i₂ => induction j using Fin.addCases with
        | left j₁ =>
          exfalso; have := Fin.lt_def.mp hij
          simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
        | right j₂ =>
          rw [hw_r, hw_r]
          exact b.strictMono (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij))
    have h := hmono₂ w hw; simp only [c₂, hφ₂.comp hw, ↓reduceDIte] at h
    rw [← h]; ext π; simp only [cosetPerm, Function.comp_apply]
    change (∃ g ∈ G, ∀ (i : Fin m), g (y (a i)) = y (b (π i))) ↔
      ∃ g ∈ G, ∀ (i : Fin m), g (x₁ (φ₂ (w (Fin.castAdd m i)))) =
        x₁ (φ₂ (w (Fin.natAdd m (π i))))
    refine exists_congr fun g ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
    rw [hw_l, hw_r]; rfl
  let a_id : Fin m ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
  let H : Subgroup (Perm (Fin m)) :=
    { carrier := H₀
      one_mem' := by rw [← hy_diag a_id]; exact ⟨1, G.one_mem, fun _ ↦ rfl⟩
      mul_mem' := fun {π ρ} hπ hρ ↦ by rw [← hy_diag a_id] at hπ hρ ⊢; exact cosetPerm_mul hρ hπ
      inv_mem' := fun {π} hπ ↦ by
        rw [← hy_diag a_id] at hπ ⊢; obtain ⟨g, hg, hgp⟩ := hπ
        exact ⟨g⁻¹, G.inv_mem hg, fun i ↦ by
          change g⁻¹ (y (a_id i)) = y (a_id (π⁻¹ i))
          simpa using (congrArg (g⁻¹ : Perm S) (hgp (π⁻¹ i))).symm⟩ }
  have h1_all : ∀ a b : Fin m ↪o ℕ, (1 : Perm (Fin m)) ∈ cosetPerm G y a b := by
    have h1_lt : ∀ a b : Fin m ↪o ℕ, (∀ i j : Fin m, a i < b j) →
        (1 : Perm (Fin m)) ∈ cosetPerm G y a b := fun a b hab ↦ by
      let a₁ := OrderEmbedding.ofStrictMono (fun i : Fin m ↦ m + i.val)
        (fun _ _ h ↦ Nat.add_lt_add_left h m)
      let a₂ := OrderEmbedding.ofStrictMono (fun i : Fin m ↦ 2 * m + i.val)
        (fun _ _ h ↦ Nat.add_lt_add_left h (2 * m))
      have h01 := hy_pair a_id a₁ fun i j ↦ by change i.val < m + j.val; omega
      have h12 := hy_pair a₁ a₂ fun i j ↦ by change m + i.val < 2 * m + j.val; omega
      have h02 := hy_pair a_id a₂ fun i j ↦ by change i.val < 2 * m + j.val; omega
      let u := a_id.toEmbedding.trans y; let v := a₁.toEmbedding.trans y
      obtain ⟨g, hg⟩ := hG (Finset.univ.map u) (Finset.univ.map v) (by simp)
      obtain ⟨π, hπ⟩ := extract_finPerm_of_map_eq u v g hg
      have hπC : π ∈ C := h01 ▸ ⟨g.1, g.2, hπ⟩
      have hpow : ∀ k : ℕ, 1 ≤ k → π ^ k ∈ C := fun k hk ↦ by
        induction k with
        | zero => omega
        | succ k ih =>
          rcases eq_or_ne k 0 with rfl | hk0
          · simpa using hπC
          · have h1 := ih (Nat.pos_of_ne_zero hk0); rw [← h01] at hπC; rw [← h12] at h1
            rw [← h02, pow_succ]; exact cosetPerm_mul hπC h1
      have h1C : (1 : Perm (Fin m)) ∈ C :=
        (pow_orderOf_eq_one π) ▸ hpow (orderOf π) (isOfFinOrder_of_finite π).orderOf_pos
      rwa [hy_pair a b hab]
    intro a b; rcases m with _ | n
    · exact ⟨1, G.one_mem, fun i ↦ Fin.elim0 i⟩
    · let M := max (a (Fin.last n)) (b (Fin.last n)) + 1
      let c := OrderEmbedding.ofStrictMono (fun i : Fin (n + 1) ↦ M + i.val)
        (fun _ _ h ↦ Nat.add_lt_add_left h M)
      obtain ⟨g₁, hg₁, h1⟩ := h1_lt a c fun i j ↦ by
        have ha : a i ≤ a (Fin.last n) := a.monotone (Fin.le_last i)
        change a i < M + j.val; omega
      obtain ⟨g₂, hg₂, h2⟩ := h1_lt b c fun i j ↦ by
        have hb : b i ≤ b (Fin.last n) := b.monotone (Fin.le_last i)
        change b i < M + j.val; omega
      refine ⟨g₂⁻¹ * g₁, G.mul_mem (G.inv_mem hg₂) hg₁, fun i ↦ ?_⟩
      simp only [mul_apply, coe_one, id_eq] at h1 h2 ⊢
      rw [h1 i, ← h2 i]; exact g₂.symm_apply_apply _
  refine ⟨φ, H, fun a b ↦ ?_⟩; ext π; obtain ⟨g₀, hg₀, h0⟩ := h1_all a b
  have h0' : ∀ i : Fin m, g₀ (y (a i)) = y (b i) := fun i ↦ by simpa using h0 i
  constructor
  · intro hπ; change π ∈ H₀; rw [← hy_diag a]; obtain ⟨g, hg, hgp⟩ := hπ
    refine ⟨g₀⁻¹ * g, G.mul_mem (G.inv_mem hg₀) hg, fun i ↦ ?_⟩
    change g₀⁻¹ (g (y (a i))) = y (a (π i))
    have hgp' : g (y (a i)) = y (b (π i)) := hgp i
    rw [hgp', ← h0' (π i)]; exact g₀.symm_apply_apply _
  · intro hπ; change π ∈ H₀ at hπ; rw [← hy_diag a] at hπ; obtain ⟨g, hg, hgp⟩ := hπ
    refine ⟨g₀ * g, G.mul_mem hg₀ hg, fun i ↦ ?_⟩
    change g₀ (g (y (a i))) = y (b (π i))
    have hgp' : g (y (a i)) = y (a (π i)) := hgp i
    rw [hgp', h0' (π i)]

/-- For any embedding `x : ℕ ↪ S` and bound `M : ℕ`, there exists a subsequence `y` of `x` which
is Ramsey-canonical at every size `m ≤ M`. -/
theorem exists_ramseySubseq_le {S : Type*} {G : Subgroup (Perm S)}
    (hG : IsHighlyHomogeneous G S) (x : ℕ ↪ S) :
    ∀ M : ℕ, ∃ (φ : ℕ ↪o ℕ),
      ∀ m ≤ M, ∃ H : Subgroup (Perm (Fin m)), IsRamseyCanonical G (φ.toEmbedding.trans x) m H
  | 0 => ⟨OrderEmbedding.ofStrictMono id strictMono_id, fun m hm ↦ by
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      exact ⟨⊤, fun _ _ ↦ by
        ext π; obtain rfl : π = 1 := Subsingleton.elim π 1
        simp only [SetLike.mem_coe, Subgroup.mem_top, iff_true]
        exact ⟨1, G.one_mem, fun i ↦ Fin.elim0 i⟩⟩⟩
  | M + 1 => by
      obtain ⟨φ₁, ih⟩ := exists_ramseySubseq_le hG x M
      obtain ⟨φ₂, H, hH⟩ := exists_ramseySubseq_single hG (φ₁.toEmbedding.trans x) (M + 1)
      refine ⟨φ₂.trans φ₁, fun m hm ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hm) with hlt | rfl
      · obtain ⟨Hm, hHm⟩ := ih m (Nat.lt_succ_iff.mp hlt); exact ⟨Hm, hHm.comp φ₂⟩
      · exact ⟨H, hH⟩

theorem IsRamseyCanonical.delPerm_mem {S : Type*} {G : Subgroup (Perm S)} {y : ℕ ↪ S} {m : ℕ}
    {H_m : Subgroup (Perm (Fin m))} {H_succ : Subgroup (Perm (Fin (m + 1)))}
    (hm : IsRamseyCanonical G y m H_m) (hsucc : IsRamseyCanonical G y (m + 1) H_succ)
    {σ : Perm (Fin (m + 1))} (hσ : σ ∈ H_succ) (i : Fin (m + 1)) :
    delPerm i σ ∈ H_m := by
  let a₀ : Fin (m + 1) ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
  have hσ_c : σ ∈ cosetPerm G y a₀ a₀ := by rw [hsucc a₀ a₀]; exact hσ
  obtain ⟨g, hg, hgp⟩ := hσ_c
  let b := OrderEmbedding.ofStrictMono (fun j : Fin m ↦ (i.succAbove j).val)
    (fun _ _ hj ↦ Fin.succAbove_lt_succAbove_iff.mpr hj)
  let c := OrderEmbedding.ofStrictMono (fun j : Fin m ↦ ((σ i).succAbove j).val)
    (fun _ _ hj ↦ Fin.succAbove_lt_succAbove_iff.mpr hj)
  have hdel : delPerm i σ ∈ cosetPerm G y b c :=
    ⟨g, hg, fun j ↦ by
      change g (y (i.succAbove j).val) = y ((σ i).succAbove (delPerm i σ j)).val
      rw [succAbove_delPerm]; exact hgp (i.succAbove j)⟩
  rw [hm b c] at hdel; exact hdel

theorem IsRamseyCanonical.isMultiplyPretransitive_iff {S : Type*} {G : Subgroup (Perm S)}
    (hG : IsHighlyHomogeneous G S) {y : ℕ ↪ S} {m : ℕ} {H : Subgroup (Perm (Fin m))}
    (hy : IsRamseyCanonical G y m H) :
    IsMultiplyPretransitive G S m ↔ H = ⊤ := by
  let a₀ : Fin m ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
  constructor
  · intro hmt; rw [Subgroup.eq_top_iff']; intro π
    obtain ⟨⟨g, hg⟩, hguv⟩ := (MulAction.isMultiplyPretransitive_iff.mp hmt)
      (a₀.toEmbedding.trans y) ((π.toEmbedding.trans a₀.toEmbedding).trans y)
    have hmem : π ∈ cosetPerm G y a₀ a₀ :=
      ⟨g, hg, fun i ↦ by simpa [a₀] using DFunLike.congr_fun hguv i⟩
    rw [hy a₀ a₀] at hmem; exact hmem
  · intro htop; rw [MulAction.isMultiplyPretransitive_iff]; intro u v; classical
    let Y_m : Finset S := Finset.univ.map (a₀.toEmbedding.trans y)
    obtain ⟨g₁, hg₁⟩ := hG (Finset.univ.map u) Y_m (by simp [Y_m])
    obtain ⟨g₂, hg₂⟩ := hG (Finset.univ.map v) Y_m (by simp [Y_m])
    obtain ⟨σ₁, hσ₁⟩ := extract_finPerm_of_map_eq u (a₀.toEmbedding.trans y) g₁ hg₁
    obtain ⟨σ₂, hσ₂⟩ := extract_finPerm_of_map_eq v (a₀.toEmbedding.trans y) g₂ hg₂
    have hπ : σ₂ * σ₁⁻¹ ∈ cosetPerm G y a₀ a₀ := by rw [hy a₀ a₀, htop]; exact Subgroup.mem_top _
    obtain ⟨h, hh, hhp⟩ := hπ
    refine ⟨⟨g₂.1⁻¹ * h * g₁.1, G.mul_mem (G.mul_mem (G.inv_mem g₂.2) hh) g₁.2⟩,
      Function.Embedding.ext fun i ↦ ?_⟩
    change g₂.1⁻¹ (h (g₁.1 (u i))) = v i
    have h1 : g₁.1 (u i) = y (a₀ (σ₁ i)) := hσ₁ i
    have h2 : g₂.1 (v i) = y (a₀ (σ₂ i)) := hσ₂ i
    have h3 : h (y (a₀ (σ₁ i))) = y (a₀ (σ₂ i)) := by simpa using hhp (σ₁ i)
    rw [h1, h3, ← h2]; exact g₂.1.symm_apply_apply (v i)

end RamseyCanonicalization

section WeightZeroDichotomy

private lemma orderEmb_sub_le {m N : ℕ} (b : Fin m ↪o Fin N) {i j : Fin m} (hij : i ≤ j) :
    j.val - i.val ≤ (b j).val - (b i).val := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  induction d generalizing j with
  | zero => rw [add_zero] at hd; rw [hd]; simp
  | succ d ih =>
    have hj_pos : 0 < j.val := by omega
    let j' : Fin m := ⟨j.val - 1, by omega⟩
    have hj'i : i ≤ j' := Fin.le_iff_val_le_val.mpr (by dsimp [j']; omega)
    have h1 := ih hj'i (by dsimp [j']; omega)
    have h2 : (b j').val < (b j).val :=
      b.strictMono (Fin.lt_def.mpr (by dsimp [j']; omega))
    have h3 : (b i).val ≤ (b j').val := b.monotone hj'i
    have h4 : j'.val = j.val - 1 := rfl
    omega

private lemma hhO_props {S : Type*} {G : Subgroup (Perm S)}
    (hG : IsHighlyHomogeneous G S) {y : ℕ ↪ S} {m : ℕ}
    {H : Subgroup (Perm (Fin m))} (hy : IsRamseyCanonical G y m H)
    {A : Finset (Fin m)} (hA : ∀ π ∈ H, ∀ i ∈ A, π i ∈ A) :
    let a₀ : Fin m ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
    let Y_m : Finset S := (Finset.univ.map a₀.toEmbedding).map y
    let O : Finset S → Finset S := fun U ↦ by
      classical
      exact if hU : U.card = m then
        ((A.map a₀.toEmbedding).map y).map
          (toPerm (hG Y_m U (by simp [Y_m, hU])).choose).toEmbedding
      else ∅
    (∀ U, O U ⊆ U) ∧
    (∀ (h : G) (U : Finset S),
      O (U.map (toPerm h).toEmbedding) = (O U).map (toPerm h).toEmbedding) ∧
    (∀ (b : Fin m ↪o ℕ) (k : Fin m),
      y (b k) ∈ O ((Finset.univ.map b.toEmbedding).map y) ↔ k ∈ A) := by
  classical
  let a₀ : Fin m ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
  let Y_m : Finset S := (Finset.univ.map a₀.toEmbedding).map y
  let O : Finset S → Finset S := fun U ↦ if hU : U.card = m then
    ((A.map a₀.toEmbedding).map y).map
      (toPerm (hG Y_m U (by simp [Y_m, hU])).choose).toEmbedding
    else ∅
  have hO_sub : ∀ U, O U ⊆ U := fun U ↦ by
    by_cases hU : U.card = m
    · simp only [O, hU, ↓reduceDIte]
      have hspec : Y_m.map (toPerm (hG Y_m U (by simp [Y_m, hU])).choose).toEmbedding = U :=
        (hG Y_m U (by simp [Y_m, hU])).choose_spec
      intro x hx; rw [← hspec]
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hn
      exact Finset.mem_map.mpr ⟨y (a₀ i), Finset.mem_map.mpr
        ⟨a₀ i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩, rfl⟩
    · simp [O, hU]
  have hO_eq : ∀ {U : Finset S} (_ : U.card = m) {g : G}, Y_m.map (toPerm g).toEmbedding = U →
      O U = ((A.map a₀.toEmbedding).map y).map (toPerm g).toEmbedding := fun {U} hU {g} hg ↦ by
    simp only [O, hU, ↓reduceDIte]
    let g₀ := (hG Y_m U (by simp [Y_m, hU])).choose
    have hg₀ : Y_m.map (toPerm g₀).toEmbedding = U := (hG Y_m U (by simp [Y_m, hU])).choose_spec
    have hstab : Y_m.map (toPerm (g₀⁻¹ * g)).toEmbedding = Y_m := by
      ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding, toPerm_apply]
      constructor
      · rintro ⟨z, hz, hzx⟩
        have hzU : g.1 z ∈ U := hg ▸ Finset.mem_map.mpr ⟨z, hz, rfl⟩
        obtain ⟨w, hw, hweq⟩ := Finset.mem_map.mp (hg₀ ▸ hzU)
        have hweq' : g₀.1 w = g.1 z := hweq
        have hzw : (g₀⁻¹ * g).1 z = w := by
          change g₀.1⁻¹ (g.1 z) = w; rw [← hweq']; exact g₀.1.symm_apply_apply w
        exact (hzw.symm.trans hzx) ▸ hw
      · intro hx
        have hxU : g₀.1 x ∈ U := hg₀ ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩
        obtain ⟨z, hz, hzeq⟩ := Finset.mem_map.mp (hg ▸ hxU)
        have hzeq' : g.1 z = g₀.1 x := hzeq
        exact ⟨z, hz, by change g₀.1⁻¹ (g.1 z) = x; rw [hzeq']; exact g₀.1.symm_apply_apply x⟩
    obtain ⟨π, hπ⟩ := extract_finPerm_of_map_eq (a₀.toEmbedding.trans y) (a₀.toEmbedding.trans y)
      (g₀⁻¹ * g) (by simpa [Y_m, Finset.map_map] using hstab)
    have hπH : π ∈ H := by
      have : π ∈ cosetPerm G y a₀ a₀ := ⟨(g₀⁻¹ * g).1, (g₀⁻¹ * g).2, hπ⟩
      rwa [hy a₀ a₀] at this
    have hπ' : ∀ i : Fin m, g₀.1 (y (a₀ (π i))) = g.1 (y (a₀ i)) := fun i ↦ by
      have h1 : g₀.1⁻¹ (g.1 (y (a₀ i))) = y (a₀ (π i)) := hπ i
      exact (congrArg g₀.1 h1).symm.trans (g₀.1.apply_symm_apply _)
    ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding, toPerm_apply]
    constructor
    · rintro ⟨w, ⟨n, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
      refine ⟨y (a₀ (π⁻¹ i)), ⟨a₀ (π⁻¹ i), ⟨π⁻¹ i, hA π⁻¹ (H.inv_mem hπH) i hi, rfl⟩, rfl⟩, ?_⟩
      change g.1 (y (a₀ (π⁻¹ i))) = g₀.1 (y (a₀ i))
      simpa using (hπ' (π⁻¹ i)).symm
    · rintro ⟨w, ⟨n, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
      refine ⟨y (a₀ (π i)), ⟨a₀ (π i), ⟨π i, hA π hπH i hi, rfl⟩, rfl⟩, ?_⟩
      change g₀.1 (y (a₀ (π i))) = g.1 (y (a₀ i)); exact hπ' i
  have hcomp_map : ∀ (V : Finset S) (h g : G),
      (V.map (toPerm g).toEmbedding).map (toPerm h).toEmbedding =
        V.map (toPerm (h * g)).toEmbedding := fun V h g ↦ by rw [Finset.map_map]; congr 1
  have hO_map : ∀ (h : G) (U : Finset S),
      O (U.map (toPerm h).toEmbedding) = (O U).map (toPerm h).toEmbedding := fun h U ↦ by
    by_cases hU : U.card = m
    · obtain ⟨g, hg⟩ := hG Y_m U (by simp [Y_m, hU])
      have hg' : Y_m.map (toPerm (h * g)).toEmbedding = U.map (toPerm h).toEmbedding := by
        rw [← hcomp_map Y_m h g, hg]
      rw [hO_eq hU hg, hO_eq (by simpa using hU) hg', hcomp_map]
    · simp [O, hU]
  have hO_rng : ∀ (b : Fin m ↪o ℕ) (k : Fin m),
      y (b k) ∈ O ((Finset.univ.map b.toEmbedding).map y) ↔ k ∈ A := fun b k ↦ by
    have h1_mem : (1 : Perm (Fin m)) ∈ cosetPerm G y a₀ b := by rw [hy a₀ b]; exact H.one_mem
    obtain ⟨g, hg, hgp⟩ := h1_mem
    have hgp' : ∀ i : Fin m, g (y (a₀ i)) = y (b i) := fun i ↦ by
      have hi := hgp i; simpa using hi
    let g₀ : G := ⟨g, hg⟩
    have hmap : Y_m.map (toPerm g₀).toEmbedding = (Finset.univ.map b.toEmbedding).map y := by
      ext x; simp only [Y_m, Finset.mem_map, Equiv.coe_toEmbedding, toPerm_apply]
      constructor
      · rintro ⟨w, ⟨n, ⟨i, _, rfl⟩, rfl⟩, hgx⟩
        exact ⟨b i, ⟨i, Finset.mem_univ i, rfl⟩, (hgp' i).symm.trans hgx⟩
      · rintro ⟨n, ⟨i, _, rfl⟩, rfl⟩
        exact ⟨y (a₀ i), ⟨a₀ i, ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩, hgp' i⟩
    have hcard_b : ((Finset.univ.map b.toEmbedding).map y).card = m := by simp
    rw [hO_eq hcard_b hmap]; simp only [Finset.mem_map, Equiv.coe_toEmbedding, toPerm_apply]
    constructor
    · rintro ⟨w, ⟨n, ⟨i, hi, rfl⟩, rfl⟩, hgx⟩
      exact b.injective (y.injective ((hgp' i).symm.trans hgx)) ▸ hi
    · intro hk
      exact ⟨y (a₀ k), ⟨a₀ k, ⟨k, hk, rfl⟩, rfl⟩, hgp' k⟩
  exact ⟨hO_sub, hO_map, hO_rng⟩

private lemma min'_val_pos_of_notMem {m : ℕ} (hm : 0 < m) {A : Finset (Fin m)}
    (hAne : A.Nonempty) (h0A : (⟨0, hm⟩ : Fin m) ∉ A) : 0 < (A.min' hAne).val := by
  by_contra h0
  have hv : (A.min' hAne).val = 0 := Nat.eq_zero_of_not_pos h0
  have heq : (⟨0, hm⟩ : Fin m) = A.min' hAne := Fin.ext hv.symm
  exact h0A (heq ▸ Finset.min'_mem A hAne)

private lemma hhZ_rng {S : Type*} {y : ℕ ↪ S} {m : ℕ} (hm : 2 ≤ m)
    (O : Finset S → Finset S) (hO_sub : ∀ U, O U ⊆ U)
    {A : Finset (Fin m)}
    (hO_rng : ∀ (b : Fin m ↪o ℕ) (k : Fin m),
      y (b k) ∈ O ((Finset.univ.map b.toEmbedding).map y) ↔ k ∈ A)
    (hAne : A.Nonempty) (h0A : (⟨0, by omega⟩ : Fin m) ∉ A)
    {N : ℕ} (hN : 2 * m ≤ N) (c : Fin N ↪o ℕ) (k : Fin N) :
    let j₀ := (A.min' hAne).val; let r' := m - 1 - (A.max' hAne).val
    (y (c k) ∈ (Finset.univ.map c.toEmbedding).map y ∧
      ∀ U ⊆ (Finset.univ.map c.toEmbedding).map y, U.card = m → y (c k) ∉ O U) ↔
        k.val < j₀ ∨ N - r' ≤ k.val := by
  classical
  intro j₀ r'
  have hm_pos : 0 < m := by
    have : 0 < 2 := by decide
    exact Nat.lt_of_lt_of_le this hm
  have hj₀_pos : 0 < j₀ := min'_val_pos_of_notMem hm_pos hAne h0A
  have hj₀_lt : j₀ < m := (A.min' hAne).isLt
  let j₁ := (A.max' hAne).val
  have hj₁_ge : j₀ ≤ j₁ := Finset.min'_le A _ (Finset.max'_mem A hAne)
  have hj₁_lt : j₁ < m := (A.max' hAne).isLt
  constructor
  · rintro ⟨_, hfor⟩; by_contra! hnot; obtain ⟨hk_ge, hk_lt⟩ := hnot
    have hex_b : ∃ (b : Fin m ↪o Fin N) (i : Fin m), i ∈ A ∧ b i = k := by
      by_cases hkm : k.val < m
      · let f : Fin m → Fin N := fun i ↦
          if i.val < j₀ then ⟨i.val, by omega⟩ else ⟨k.val + (i.val - j₀), by omega⟩
        refine ⟨OrderEmbedding.ofStrictMono f (fun a b hab ↦ by
          dsimp [f]; split_ifs with ha hb hb <;> simp only [Fin.lt_def] <;>
            have hab' : a.val < b.val := hab <;> omega),
          A.min' hAne, Finset.min'_mem A hAne, Fin.ext ?_⟩
        change (f (A.min' hAne)).val = k.val; dsimp [f]
        split_ifs with hlt
        · exact absurd hlt (lt_irrefl _)
        · dsimp [j₀]; omega
      · let f : Fin m → Fin N := fun i ↦
          if i.val < j₁ then ⟨i.val, by omega⟩ else ⟨k.val + (i.val - j₁), by omega⟩
        refine ⟨OrderEmbedding.ofStrictMono f (fun a b hab ↦ by
          dsimp [f]; split_ifs with ha hb hb <;> simp only [Fin.lt_def] <;>
            have hab' : a.val < b.val := hab <;> omega),
          A.max' hAne, Finset.max'_mem A hAne, Fin.ext ?_⟩
        change (f (A.max' hAne)).val = k.val; dsimp [f]
        split_ifs with hlt
        · exact absurd hlt (lt_irrefl _)
        · dsimp [j₁]; omega
    obtain ⟨b, i, hiA, hbi⟩ := hex_b
    let U := (Finset.univ.map (b.trans c).toEmbedding).map y
    have hUV : U ⊆ (Finset.univ.map c.toEmbedding).map y := fun z hz ↦ by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hn
      exact Finset.mem_map.mpr ⟨c (b t), Finset.mem_map.mpr ⟨b t, Finset.mem_univ _, rfl⟩, rfl⟩
    exact hfor U hUV (by simp [U]) (hbi ▸ (hO_rng (b.trans c) i).mpr hiA)
  · intro hk_rng
    refine ⟨Finset.mem_map.mpr ⟨c k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩, rfl⟩,
      fun U hUV hUc hmem ↦ ?_⟩
    obtain ⟨b, hb_map⟩ := finset_subset_range_emb c hUV hUc
    rw [hb_map] at hmem
    obtain ⟨n, hn, hbi⟩ := Finset.mem_map.mp (hO_sub _ hmem)
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hn
    have hbi_eq : b i = k := c.injective (y.injective hbi)
    have hiA : i ∈ A := (hO_rng (b.trans c) i).mp (by simpa [← hbi_eq] using hmem)
    have h1 : j₀ ≤ i.val := Finset.min'_le A i hiA
    have h2 : i.val ≤ j₁ := Finset.le_max' A i hiA
    have h3 : i.val ≤ (b i).val := by
      have h0le : (⟨0, hm_pos⟩ : Fin m) ≤ i := Fin.le_def.mpr (Nat.zero_le i.val)
      have := orderEmb_sub_le b h0le
      change i.val - 0 ≤ (b i).val - (b ⟨0, hm_pos⟩).val at this
      omega
    let m1 : Fin m := ⟨m - 1, by omega⟩
    have h4 : m1.val - i.val ≤ (b m1).val - (b i).val :=
      orderEmb_sub_le b (Fin.le_iff_val_le_val.mpr (by dsimp [m1]; omega))
    have h5 : (b m1).val ≤ N - 1 := Nat.le_pred_of_lt (b m1).isLt
    have hbi_v : (b i).val = k.val := congrArg Fin.val hbi_eq
    have hm1v : m1.val = m - 1 := rfl
    rcases hk_rng with hlt | hge <;> omega

private lemma hhZ1_rng {S : Type*} [DecidableEq S] {y : ℕ ↪ S} {m : ℕ} (hm : 2 ≤ m)
    {A : Finset (Fin m)} (hAne : A.Nonempty) (h0A : (⟨0, by omega⟩ : Fin m) ∉ A)
    (Z : Finset S → Finset S)
    (hZ_sub : ∀ V, Z V ⊆ V)
    (hZ_rng : ∀ {N : ℕ}, 2 * m ≤ N → ∀ (c : Fin N ↪o ℕ) (k : Fin N),
      y (c k) ∈ Z ((Finset.univ.map c.toEmbedding).map y) ↔
        k.val < (A.min' hAne).val ∨ N - (m - 1 - (A.max' hAne).val) ≤ k.val)
    (hrpos : 0 < m - 1 - (A.max' hAne).val) (c : Fin (2 * m + 1) ↪o ℕ) :
    let j₀ := (A.min' hAne).val; let r' := m - 1 - (A.max' hAne).val
    ((Z ((Finset.univ.map c.toEmbedding).map y)).biUnion
      (fun x ↦ Z (((Finset.univ.map c.toEmbedding).map y).erase x) \
        Z ((Finset.univ.map c.toEmbedding).map y))) =
      {y (c ⟨j₀, by omega⟩), y (c ⟨2 * m - r', by omega⟩)} := by
  intro j₀ r'
  have hj₀_pos : 0 < j₀ := min'_val_pos_of_notMem (by omega) hAne h0A
  have hj₀_lt : j₀ < m := (A.min' hAne).isLt
  have hj₁_ge : j₀ ≤ (A.max' hAne).val := Finset.min'_le A _ (Finset.max'_mem A hAne)
  have hj₁_lt : (A.max' hAne).val < m := (A.max' hAne).isLt
  have hr_lt : r' < m := by dsimp [r']; omega
  let N := 2 * m + 1
  let V := (Finset.univ.map c.toEmbedding).map y
  have herase_c : ∀ p : Fin N, V.erase (y (c p)) =
      (Finset.univ.map (p.succAboveOrderEmb.trans c).toEmbedding).map y := fun p ↦ by
    ext z; simp only [V, Finset.mem_erase, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hzp, _, ⟨q, rfl⟩, rfl⟩
      have hqp : q ≠ p := fun h ↦ hzp (by rw [h])
      obtain ⟨q', hq'⟩ := Fin.exists_succAbove_eq hqp
      exact ⟨(p.succAboveOrderEmb.trans c) q', ⟨q', rfl⟩,
        by change y (c (p.succAbove q')) = y (c q); rw [hq']⟩
    · rintro ⟨_, ⟨q', rfl⟩, rfl⟩
      exact ⟨fun h ↦ p.succAbove_ne q' (c.injective (y.injective h)),
        c (p.succAbove q'), ⟨p.succAbove q', rfl⟩, rfl⟩
  ext z; simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, hz1, hz2⟩
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp (hZ_sub _ hx)
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hn
    have hp := (hZ_rng (by omega) c p).mp hx
    have hzV : z ∈ V.erase (y (c p)) := hZ_sub _ hz1
    rw [herase_c p, Finset.mem_map] at hzV
    obtain ⟨nz, hnz, rfl⟩ := hzV; obtain ⟨q', _, rfl⟩ := Finset.mem_map.mp hnz
    have hq1 := (hZ_rng (le_refl (2 * m)) (p.succAboveOrderEmb.trans c) q').mp
      (by rwa [← herase_c p])
    have hq2 := mt (hZ_rng (by omega) c (p.succAbove q')).mpr hz2
    by_cases hlt : q'.castSucc < p
    · rw [Fin.succAbove_of_castSucc_lt p q' hlt] at hq2
      change y (c (p.succAbove q')) = _ ∨ y (c (p.succAbove q')) = _
      rw [Fin.succAbove_of_castSucc_lt p q' hlt]
      have hltv : q'.val < p.val := hlt
      exact Or.inr (congrArg (fun idx ↦ y (c idx)) (Fin.ext (by dsimp [N] at hp hq2 ⊢; omega)))
    · rw [Fin.succAbove_of_le_castSucc p q' (not_lt.mp hlt)] at hq2
      change y (c (p.succAbove q')) = _ ∨ y (c (p.succAbove q')) = _
      rw [Fin.succAbove_of_le_castSucc p q' (not_lt.mp hlt)]
      have hgev : p.val ≤ q'.val := not_lt.mp hlt
      exact Or.inl (congrArg (fun idx ↦ y (c idx)) (Fin.ext (by dsimp [N] at hp hq2 ⊢; omega)))
  · rintro (rfl | rfl)
    · refine ⟨y (c ⟨0, by omega⟩),
        (hZ_rng (by omega) c ⟨0, by omega⟩).mpr (Or.inl (by dsimp; omega)), ?_,
        mt (hZ_rng (by omega) c ⟨j₀, by omega⟩).mp (by dsimp [N]; omega)⟩
      rw [herase_c ⟨0, by omega⟩]
      have : c ⟨j₀, by omega⟩ = (Fin.succAboveOrderEmb ⟨0, by omega⟩ |>.trans c)
          ⟨j₀ - 1, by omega⟩ := by
        change c ⟨j₀, by omega⟩ = c ((⟨0, by omega⟩ : Fin N).succAbove ⟨j₀ - 1, by omega⟩)
        congr 1; ext; rw [Fin.succAbove_of_le_castSucc _ _ (by simp)]; dsimp; omega
      rw [this]
      exact (hZ_rng (le_refl (2 * m)) _ ⟨j₀ - 1, by omega⟩).mpr (Or.inl (by dsimp; omega))
    · refine ⟨y (c ⟨2 * m, by omega⟩),
        (hZ_rng (by omega) c ⟨2 * m, by omega⟩).mpr (Or.inr (by dsimp [N]; omega)), ?_,
        mt (hZ_rng (by omega) c ⟨2 * m - r', by omega⟩).mp (by dsimp [N]; omega)⟩
      rw [herase_c ⟨2 * m, by omega⟩]
      have : c ⟨2 * m - r', by omega⟩ = (Fin.succAboveOrderEmb ⟨2 * m, by omega⟩ |>.trans c)
          ⟨2 * m - r', by omega⟩ := by
        change c ⟨2 * m - r', by omega⟩ =
          c ((⟨2 * m, by omega⟩ : Fin N).succAbove ⟨2 * m - r', by omega⟩)
        congr 1; ext; rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))]; rfl
      rw [this]
      exact (hZ_rng (le_refl (2 * m)) _ ⟨2 * m - r', by omega⟩).mpr (Or.inr (by dsimp; omega))

private lemma hhEmbed_pair {S : Type*} {G : Subgroup (Perm S)}
    (hG : IsHighlyHomogeneous G S) {y : ℕ ↪ S} {N : ℕ} (c₀ : Fin N ↪o ℕ) (g : G) :
    ∃ (c₁ c₂ : Fin N ↪o ℕ) (h : G),
      ((Finset.univ.map c₀.toEmbedding).map y).map (toPerm h).toEmbedding =
        (Finset.univ.map c₁.toEmbedding).map y ∧
      (((Finset.univ.map c₀.toEmbedding).map y).map (toPerm g).toEmbedding).map
        (toPerm h).toEmbedding = (Finset.univ.map c₂.toEmbedding).map y := by
  classical
  let V₀ := (Finset.univ.map c₀.toEmbedding).map y
  let W := V₀ ∪ V₀.map (toPerm g).toEmbedding
  let aM : Fin W.card ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
  obtain ⟨h, hh⟩ := hG W ((Finset.univ.map aM.toEmbedding).map y) (by simp)
  have hsub₁ : V₀.map (toPerm h).toEmbedding ⊆ (Finset.univ.map aM.toEmbedding).map y :=
    hh ▸ Finset.map_subset_map.mpr (Finset.subset_union_left (s₁ := V₀))
  have hsub₂ : (V₀.map (toPerm g).toEmbedding).map (toPerm h).toEmbedding ⊆
      (Finset.univ.map aM.toEmbedding).map y :=
    hh ▸ Finset.map_subset_map.mpr (Finset.subset_union_right (s₁ := V₀))
  have hc₀ : V₀.card = N := by simp [V₀]
  obtain ⟨b₁, hb₁⟩ := finset_subset_range_emb aM hsub₁ (by simpa using hc₀)
  obtain ⟨b₂, hb₂⟩ := finset_subset_range_emb aM hsub₂ (by simpa using hc₀)
  exact ⟨b₁.trans aM, b₂.trans aM, h, hb₁, hb₂⟩

private lemma weightZero_branch_zero {S : Type*} {G : Subgroup (Perm S)}
    (hG : IsHighlyHomogeneous G S) {y : ℕ ↪ S} {m j₀ : ℕ} (hm : 2 ≤ m)
    (hj₀_pos : 0 < j₀) (hj₀_lt : j₀ < m)
    (Z : Finset S → Finset S)
    (hZ_map : ∀ (g : G) (V : Finset S),
      Z (V.map (toPerm g).toEmbedding) = (Z V).map (toPerm g).toEmbedding)
    (hZ_rng : ∀ {N : ℕ}, 2 * m ≤ N → ∀ (c : Fin N ↪o ℕ) (k : Fin N),
      y (c k) ∈ Z ((Finset.univ.map c.toEmbedding).map y) ↔ k.val < j₀ ∨ N ≤ k.val) :
    ¬ IsMultiplyPretransitive G S 2 := by
  classical
  intro h2t
  let N := 2 * m; let c₀ : Fin N ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
  let V₀ := (Finset.univ.map c₀.toEmbedding).map y
  let p := y 0; let q := y j₀
  have hpq : p ≠ q := y.injective.ne hj₀_pos.ne
  obtain ⟨g, hgp, hgq⟩ := is_two_pretransitive_iff.mp h2t hpq hpq.symm
  obtain ⟨c₁, c₂, h, hc₁, hc₂⟩ := hhEmbed_pair hG c₀ g
  have hlt_of : ∀ (c : Fin N ↪o ℕ) (g₀ : G),
      V₀.map (toPerm g₀).toEmbedding = (Finset.univ.map c.toEmbedding).map y →
      ∃ i₁ i₂ : Fin N, g₀.1 p = y (c i₁) ∧ g₀.1 q = y (c i₂) ∧ c i₁ < c i₂ := fun c g₀ hc ↦ by
    have hpV : g₀.1 p ∈ (Finset.univ.map c.toEmbedding).map y := hc ▸ Finset.mem_map.mpr
      ⟨p, Finset.mem_map.mpr ⟨0, Finset.mem_map.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩, rfl⟩,
        rfl⟩
    have hqV : g₀.1 q ∈ (Finset.univ.map c.toEmbedding).map y := hc ▸ Finset.mem_map.mpr
      ⟨q, Finset.mem_map.mpr ⟨j₀, Finset.mem_map.mpr ⟨⟨j₀, by omega⟩, Finset.mem_univ _, rfl⟩,
        rfl⟩, rfl⟩
    obtain ⟨n₁, hn₁, hi₁⟩ := Finset.mem_map.mp hpV; obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hn₁
    obtain ⟨n₂, hn₂, hi₂⟩ := Finset.mem_map.mp hqV; obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp hn₂
    have hi₁' : y (c i₁) = g₀.1 p := hi₁
    have hi₂' : y (c i₂) = g₀.1 q := hi₂
    have hpZ : y (c i₁) ∈ Z ((Finset.univ.map c.toEmbedding).map y) := by
      rw [hi₁', ← hc, hZ_map g₀ V₀]; refine Finset.mem_map.mpr ⟨p, ?_, rfl⟩
      exact (hZ_rng (le_refl N) c₀ ⟨0, by omega⟩).mpr (Or.inl hj₀_pos)
    have hqZ : y (c i₂) ∉ Z ((Finset.univ.map c.toEmbedding).map y) := by
      rw [hi₂', ← hc, hZ_map g₀ V₀, Finset.mem_map]; rintro ⟨x, hx, hxq⟩
      rw [g₀.1.injective hxq] at hx
      have hmem := (hZ_rng (le_refl N) c₀ ⟨j₀, by omega⟩).mp hx
      change j₀ < j₀ ∨ N ≤ j₀ at hmem; omega
    have h1 := (hZ_rng (le_refl N) c i₁).mp hpZ
    have h2 := mt (hZ_rng (le_refl N) c i₂).mpr hqZ
    exact ⟨i₁, i₂, hi₁'.symm, hi₂'.symm, c.strictMono (Fin.lt_def.mpr (by omega))⟩
  obtain ⟨i₁, i₂, h1p, h1q, hlt1⟩ := hlt_of c₁ h hc₁
  have hcomp : (V₀.map (toPerm g).toEmbedding).map (toPerm h).toEmbedding =
      V₀.map (toPerm (h * g)).toEmbedding := by rw [Finset.map_map]; congr 1
  obtain ⟨j₁', j₂', h2p, h2q, hlt2⟩ := hlt_of c₂ (h * g) (hcomp.symm.trans hc₂)
  have h2q' : h.1 p = y (c₂ j₂') := by simpa [show g.1 q = p from hgq] using h2q
  have h2p' : h.1 q = y (c₂ j₁') := by simpa [show g.1 p = q from hgp] using h2p
  have e1 : c₁ i₁ = c₂ j₂' := y.injective (h1p.symm.trans h2q')
  have e2 : c₁ i₂ = c₂ j₁' := y.injective (h1q.symm.trans h2p')
  omega

private lemma weightZero_branch_pos {S : Type*} {G : Subgroup (Perm S)}
    (hG : IsHighlyHomogeneous G S) {y : ℕ ↪ S} {m : ℕ} (hm : 2 ≤ m)
    {A : Finset (Fin m)} (hAne : A.Nonempty) (h0A : (⟨0, by omega⟩ : Fin m) ∉ A)
    (Z : Finset S → Finset S)
    (hZ_sub : ∀ V, Z V ⊆ V)
    (hZ_map : ∀ (g : G) (V : Finset S),
      Z (V.map (toPerm g).toEmbedding) = (Z V).map (toPerm g).toEmbedding)
    (hZ_rng : ∀ {N : ℕ}, 2 * m ≤ N → ∀ (c : Fin N ↪o ℕ) (k : Fin N),
      y (c k) ∈ Z ((Finset.univ.map c.toEmbedding).map y) ↔
        k.val < (A.min' hAne).val ∨ N - (m - 1 - (A.max' hAne).val) ≤ k.val)
    (hrpos : 0 < m - 1 - (A.max' hAne).val)
    {H₃ : Subgroup (Perm (Fin 3))} (h₃ : IsRamseyCanonical G y 3 H₃)
    {π : Perm (Fin 3)} (hπ : π ∈ H₃) : π 1 = 1 := by
  classical
  let j₀ := (A.min' hAne).val; let j₁ := (A.max' hAne).val; let r' := m - 1 - j₁
  have hj₀_pos : 0 < j₀ := min'_val_pos_of_notMem (by omega) hAne h0A
  have hj₀_lt : j₀ < m := (A.min' hAne).isLt
  have hj₁_ge : j₀ ≤ j₁ := Finset.min'_le A _ (Finset.max'_mem A hAne)
  have hj₁_lt : j₁ < m := (A.max' hAne).isLt
  let Z₁ : Finset S → Finset S := fun V ↦ (Z V).biUnion (fun x ↦ Z (V.erase x) \ Z V)
  have hZ₁_map : ∀ (g : G) (V : Finset S),
      Z₁ (V.map (toPerm g).toEmbedding) = (Z₁ V).map (toPerm g).toEmbedding := fun g V ↦ by
    have herase : ∀ x : S, (V.map (toPerm g).toEmbedding).erase (g.1 x) =
        (V.erase x).map (toPerm g).toEmbedding := fun x ↦ by
      ext z; simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding, toPerm_apply]
      exact ⟨fun ⟨hzx, v, hv, hgv⟩ ↦ ⟨v, ⟨fun h ↦ hzx (hgv ▸ congrArg g.1 h), hv⟩, hgv⟩,
        fun ⟨v, ⟨hvx, hv⟩, hgv⟩ ↦ ⟨fun h ↦ hvx (g.1.injective (hgv.trans h)), v, hv, hgv⟩⟩
    ext z; simp only [Z₁, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_map,
      Equiv.coe_toEmbedding, toPerm_apply]
    constructor
    · rintro ⟨gx, hgx, hz1, hz2⟩
      rw [hZ_map g V, Finset.mem_map] at hgx hz2; obtain ⟨x, hx, rfl⟩ := hgx
      have hz1' : z ∈ Z ((V.erase x).map (toPerm g).toEmbedding) := by
        simpa [herase x] using hz1
      rw [hZ_map g (V.erase x), Finset.mem_map] at hz1'; obtain ⟨w, hw1, rfl⟩ := hz1'
      exact ⟨w, ⟨x, hx, hw1, fun hw2 ↦ hz2 ⟨w, hw2, rfl⟩⟩, rfl⟩
    · rintro ⟨w, ⟨x, hx, hw1, hw2⟩, rfl⟩; refine ⟨g.1 x, ?_, ?_, ?_⟩
      · rw [hZ_map g V]; exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
      · rw [herase x, hZ_map g (V.erase x)]; exact Finset.mem_map.mpr ⟨w, hw1, rfl⟩
      · rw [hZ_map g V, Finset.mem_map]
        rintro ⟨w', hw', hw'eq⟩; exact hw2 (g.1.injective hw'eq ▸ hw')
  let N := 2 * m + 1
  let c₀ : Fin N ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
  let V₀ := (Finset.univ.map c₀.toEmbedding).map y
  have hZ₁_rng : ∀ c : Fin N ↪o ℕ, Z₁ ((Finset.univ.map c.toEmbedding).map y) =
      {y (c ⟨j₀, by omega⟩), y (c ⟨2 * m - r', by omega⟩)} :=
    fun c ↦ hhZ1_rng hm hAne h0A Z hZ_sub hZ_rng hrpos c
  let p₁ := y j₀; let q := y (j₀ + 1); let p₂ := y (2 * m - r')
  let a₃ : Fin 3 ↪o ℕ := OrderEmbedding.ofStrictMono ![j₀, j₀ + 1, 2 * m - r']
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> omega)
  have hπ_c : π ∈ cosetPerm G y a₃ a₃ := by rw [h₃ a₃ a₃]; exact hπ
  obtain ⟨g, hg, hgp⟩ := hπ_c
  obtain ⟨c₁, c₂, h, hc₁, hc₂⟩ := hhEmbed_pair hG c₀ ⟨g, hg⟩
  have mid_btw : ∀ (c : Fin N ↪o ℕ) (g₀ : G),
      V₀.map (toPerm g₀).toEmbedding = (Finset.univ.map c.toEmbedding).map y →
      ∃ n₁ n₂ nq : ℕ, g₀.1 p₁ = y n₁ ∧ g₀.1 p₂ = y n₂ ∧ g₀.1 q = y nq ∧
        ((n₁ < nq ∧ nq < n₂) ∨ (n₂ < nq ∧ nq < n₁)) := fun c g₀ hc ↦ by
    have h_l1 : Z₁ ((Finset.univ.map c.toEmbedding).map y) = {g₀.1 p₁, g₀.1 p₂} := by
      rw [← hc, hZ₁_map g₀ V₀, hZ₁_rng c₀]; ext z
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding,
        toPerm_apply]
      constructor
      · rintro ⟨w, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨p₁, Or.inl rfl, rfl⟩
        · exact ⟨p₂, Or.inr rfl, rfl⟩
    rw [hZ₁_rng c] at h_l1
    have hne : g₀.1 p₁ ≠ g₀.1 p₂ := g₀.1.injective.ne fun h ↦ by have := y.injective h; omega
    have h1 : g₀.1 p₁ ∈ ({y (c ⟨j₀, by omega⟩), y (c ⟨2 * m - r', by omega⟩)} : Finset S) := by
      rw [h_l1]; simp
    have h2 : g₀.1 p₂ ∈ ({y (c ⟨j₀, by omega⟩), y (c ⟨2 * m - r', by omega⟩)} : Finset S) := by
      rw [h_l1]; simp
    have hqV : g₀.1 q ∈ (Finset.univ.map c.toEmbedding).map y := hc ▸ Finset.mem_map.mpr
      ⟨q, Finset.mem_map.mpr ⟨j₀ + 1, Finset.mem_map.mpr ⟨⟨j₀ + 1, by omega⟩,
        Finset.mem_univ _, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨nq', hnq', hiq⟩ := Finset.mem_map.mp hqV
    obtain ⟨iq, _, rfl⟩ := Finset.mem_map.mp hnq'
    have hiq' : y (c iq) = g₀.1 q := hiq
    have hq_nZ : y (c iq) ∉ Z ((Finset.univ.map c.toEmbedding).map y) := by
      rw [hiq', ← hc, hZ_map g₀ V₀, Finset.mem_map]; rintro ⟨x, hx, hxq⟩
      rw [g₀.1.injective hxq] at hx
      have hmem := (hZ_rng (by omega) c₀ ⟨j₀ + 1, by omega⟩).mp hx
      change j₀ + 1 < j₀ ∨ N - r' ≤ j₀ + 1 at hmem; omega
    have hiq_in : j₀ ≤ iq.val ∧ iq.val < N - r' := by
      by_contra! hnot; exact hq_nZ ((hZ_rng (by omega) c iq).mpr (by omega))
    have hq_ne1 : g₀.1 q ≠ g₀.1 p₁ := g₀.1.injective.ne fun h ↦ by have := y.injective h; omega
    have hq_ne2 : g₀.1 q ≠ g₀.1 p₂ := g₀.1.injective.ne fun h ↦ by have := y.injective h; omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · have hj : j₀ < iq.val := lt_of_le_of_ne hiq_in.1 fun he ↦ hq_ne1 (by
        rw [← hiq', h1]; exact congrArg (fun idx ↦ y (c idx)) (Fin.ext he.symm))
      have hr : iq.val < 2 * m - r' := lt_of_le_of_ne (by omega) fun he ↦ hq_ne2 (by
        rw [← hiq', h2]; exact congrArg (fun idx ↦ y (c idx)) (Fin.ext he))
      exact ⟨c ⟨j₀, by omega⟩, c ⟨2 * m - r', by omega⟩, c iq, h1, h2, hiq'.symm,
        Or.inl ⟨c.strictMono (Fin.lt_def.mpr (by dsimp; omega)),
          c.strictMono (Fin.lt_def.mpr (by dsimp; omega))⟩⟩
    · have hj : j₀ < iq.val := lt_of_le_of_ne hiq_in.1 fun he ↦ hq_ne2 (by
        rw [← hiq', h2]; exact congrArg (fun idx ↦ y (c idx)) (Fin.ext he.symm))
      have hr : iq.val < 2 * m - r' := lt_of_le_of_ne (by omega) fun he ↦ hq_ne1 (by
        rw [← hiq', h1]; exact congrArg (fun idx ↦ y (c idx)) (Fin.ext he))
      exact ⟨c ⟨2 * m - r', by omega⟩, c ⟨j₀, by omega⟩, c iq, h1, h2, hiq'.symm,
        Or.inr ⟨c.strictMono (Fin.lt_def.mpr (by dsimp; omega)),
          c.strictMono (Fin.lt_def.mpr (by dsimp; omega))⟩⟩
    · exact absurd (h1.trans h2.symm) hne
  obtain ⟨n₁, n₂, nq, hn1, hn2, hnq, hbtw1⟩ := mid_btw c₁ h hc₁
  have hcomp : (V₀.map (toPerm (⟨g, hg⟩ : G)).toEmbedding).map (toPerm h).toEmbedding =
      V₀.map (toPerm (h * ⟨g, hg⟩)).toEmbedding := by rw [Finset.map_map]; congr 1
  obtain ⟨m₁, m₂, mq, hm1, hm2, hmq, hbtw2⟩ := mid_btw c₂ (h * ⟨g, hg⟩) (hcomp.symm.trans hc₂)
  have h0 : g p₁ = y (a₃ (π 0)) := hgp 0
  have h1 : g q = y (a₃ (π 1)) := hgp 1
  have h2 : g p₂ = y (a₃ (π 2)) := hgp 2
  by_contra hpi1
  have hpi_fin : ∀ k : Fin 3, π k = 0 ∨ π k = 1 ∨ π k = 2 := fun k ↦ by
    rcases (by omega : (π k).val = 0 ∨ (π k).val = 1 ∨ (π k).val = 2) with hv | hv | hv
    · exact Or.inl (Fin.ext hv)
    · exact Or.inr (Or.inl (Fin.ext hv))
    · exact Or.inr (Or.inr (Fin.ext hv))
  have hcase : π 1 = 0 ∨ π 1 = 2 := (hpi_fin 1).elim Or.inl fun h' ↦ h'.elim
    (fun heq ↦ absurd heq hpi1) Or.inr
  have hgp_q : g q = p₁ ∨ g q = p₂ := by
    rcases hcase with hpi | hpi
    · exact Or.inl (by rw [h1, hpi]; rfl)
    · exact Or.inr (by rw [h1, hpi]; rfl)
  have h_in : ∀ {z : S}, z = g p₁ ∨ z = g p₂ →
      ∃ n : ℕ, h.1 z = y n ∧ (n = n₁ ∨ n = n₂ ∨ n = nq) := by
    intro z hz
    have hmem : z = p₁ ∨ z = p₂ ∨ z = q := by
      rcases hz with rfl | rfl
      · rw [h0]; rcases hpi_fin 0 with hv | hv | hv <;> rw [hv]
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · rw [h2]; rcases hpi_fin 2 with hv | hv | hv <;> rw [hv]
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
    rcases hmem with rfl | rfl | rfl
    · exact ⟨n₁, hn1, Or.inl rfl⟩
    · exact ⟨n₂, hn2, Or.inr (Or.inl rfl)⟩
    · exact ⟨nq, hnq, Or.inr (Or.inr rfl)⟩
  obtain ⟨k₁, hk₁, hk₁_in⟩ := h_in (Or.inl rfl)
  obtain ⟨k₂, hk₂, hk₂_in⟩ := h_in (Or.inr rfl)
  have hm1' : m₁ = k₁ := y.injective (hm1.symm.trans hk₁)
  have hm2' : m₂ = k₂ := y.injective (hm2.symm.trans hk₂)
  have hmq_in : mq = n₁ ∨ mq = n₂ := by
    rcases hgp_q with hq1 | hq2
    · left; exact y.injective (by change y mq = y n₁; rw [← hmq, ← hn1]; exact congrArg h.1 hq1)
    · right; exact y.injective (by change y mq = y n₂; rw [← hmq, ← hn2]; exact congrArg h.1 hq2)
  have hne12 : m₁ ≠ m₂ := fun heq ↦ by
    have hp12 : p₁ = p₂ := g.injective (h.1.injective (by
      change (h * ⟨g, hg⟩).1 p₁ = (h * ⟨g, hg⟩).1 p₂; rw [hm1, hm2, heq]))
    have := y.injective hp12; omega
  have hne1q : m₁ ≠ mq := fun heq ↦ by
    have hp1q : p₁ = q := g.injective (h.1.injective (by
      change (h * ⟨g, hg⟩).1 p₁ = (h * ⟨g, hg⟩).1 q; rw [hm1, hmq, heq]))
    have := y.injective hp1q; omega
  have hne2q : m₂ ≠ mq := fun heq ↦ by
    have hp2q : p₂ = q := g.injective (h.1.injective (by
      change (h * ⟨g, hg⟩).1 p₂ = (h * ⟨g, hg⟩).1 q; rw [hm2, hmq, heq]))
    have := y.injective hp2q; omega
  rw [hm1'] at hbtw2 hne12 hne1q; rw [hm2'] at hbtw2 hne12 hne2q
  have hcontra : ∀ x y z : ℕ, ((x < z ∧ z < y) ∨ (y < z ∧ z < x)) →
      (z = n₁ ∨ z = n₂) → (x = n₁ ∨ x = n₂ ∨ x = nq) → (y = n₁ ∨ y = n₂ ∨ y = nq) →
      x ≠ y → x ≠ z → y ≠ z → False := fun x y z h1 h2 h3 h4 hxy hxz hyz ↦ by
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;>
      rcases h4 with rfl | rfl | rfl <;> omega
  exact hcontra k₁ k₂ mq hbtw2 hmq_in hk₁_in hk₂_in hne12 hne1q hne2q

/-- Weight-zero and boundary-layer dichotomy for a nonempty `H`-invariant subset `A ⊂ Fin m`
avoiding `0`: if `max A = m - 1` (`r' = 0`), then `G` fails to be `2`-transitive; if `0 < r'`,
then every `π ∈ H₃` fixes `1 : Fin 3`. -/
theorem weightZero_embed_dichotomy {S : Type*} {G : Subgroup (Perm S)}
    (hG : IsHighlyHomogeneous G S) {y : ℕ ↪ S} {m : ℕ} (hm : 2 ≤ m)
    {H : Subgroup (Perm (Fin m))} (hy : IsRamseyCanonical G y m H)
    {A : Finset (Fin m)} (hAne : A.Nonempty) (h0A : (⟨0, by omega⟩ : Fin m) ∉ A)
    (hA : ∀ π ∈ H, ∀ i ∈ A, π i ∈ A) :
    let r' := m - 1 - (A.max' hAne).val
    (r' = 0 → ¬ IsMultiplyPretransitive G S 2) ∧
      (0 < r' → ∀ {H₃ : Subgroup (Perm (Fin 3))}, IsRamseyCanonical G y 3 H₃ →
        ∀ π ∈ H₃, π 1 = 1) := by
  classical
  let j₀ := (A.min' hAne).val; let j₁ := (A.max' hAne).val; let r' := m - 1 - j₁
  have hj₀_pos : 0 < j₀ := min'_val_pos_of_notMem (by omega) hAne h0A
  have hj₀_lt : j₀ < m := (A.min' hAne).isLt
  let a₀ : Fin m ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
  let Y_m : Finset S := (Finset.univ.map a₀.toEmbedding).map y
  let O : Finset S → Finset S := fun U ↦ if hU : U.card = m then
    ((A.map a₀.toEmbedding).map y).map (toPerm (hG Y_m U (by simp [Y_m, hU])).choose).toEmbedding
    else ∅
  obtain ⟨hO_sub, hO_map, hO_rng⟩ := hhO_props hG hy hA
  change (∀ U, O U ⊆ U) at hO_sub
  change (∀ (h : G) (U : Finset S),
    O (U.map (toPerm h).toEmbedding) = (O U).map (toPerm h).toEmbedding) at hO_map
  change (∀ (b : Fin m ↪o ℕ) (k : Fin m),
    y (b k) ∈ O ((Finset.univ.map b.toEmbedding).map y) ↔ k ∈ A) at hO_rng
  let Z : Finset S → Finset S := fun V ↦
    V.filter (fun x ↦ ∀ U : Finset S, U ⊆ V → U.card = m → x ∉ O U)
  have hZ_map : ∀ (g : G) (V : Finset S),
      Z (V.map (toPerm g).toEmbedding) = (Z V).map (toPerm g).toEmbedding := fun g V ↦ by
    ext x; simp only [Z, Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding, toPerm_apply]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hfor⟩; refine ⟨v, ⟨hv, fun U hUV hUc hvU ↦ ?_⟩, rfl⟩
      exact hfor (U.map (toPerm g).toEmbedding) (Finset.map_subset_map.mpr hUV) (by simpa using hUc)
        (by rw [hO_map g U]; exact Finset.mem_map.mpr ⟨v, hvU, rfl⟩)
    · rintro ⟨v, ⟨hv, hfor⟩, rfl⟩; refine ⟨⟨v, hv, rfl⟩, fun U' hU'V hU'c hmem ↦ ?_⟩
      let U := U'.map (toPerm g⁻¹).toEmbedding
      have hU_map : U.map (toPerm g).toEmbedding = U' := by ext z; simp [U]
      have hUV : U ⊆ V := fun z hz ↦ by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨v', hv', hv'eq⟩ := Finset.mem_map.mp (hU'V hw); simpa [← hv'eq] using hv'
      rw [← hU_map, hO_map g U, Finset.mem_map] at hmem; obtain ⟨w, hwU, hw_eq⟩ := hmem
      exact hfor U hUV (by simpa [U] using hU'c) (g.1.injective hw_eq ▸ hwU)
  have hZ_rng : ∀ {N : ℕ}, 2 * m ≤ N → ∀ (c : Fin N ↪o ℕ) (k : Fin N),
      y (c k) ∈ Z ((Finset.univ.map c.toEmbedding).map y) ↔ k.val < j₀ ∨ N - r' ≤ k.val :=
    fun hN c k ↦ by
      simpa only [Z, Finset.mem_filter] using hhZ_rng hm O hO_sub hO_rng hAne h0A hN c k
  refine ⟨fun hr0 ↦ weightZero_branch_zero (y := y) hG hm hj₀_pos hj₀_lt Z hZ_map ?_,
    fun hrpos _ h₃ _ hπ ↦ weightZero_branch_pos hG hm hAne h0A Z
      (fun _ ↦ Finset.filter_subset _ _) hZ_map hZ_rng hrpos h₃ hπ⟩
  intro N hN c k
  have hr0' : r' = 0 := hr0
  simpa [hr0'] using hZ_rng hN c k


/-- If a Ramsey-canonical subgroup `H ≤ Perm (Fin m)` (`m ≥ 2`) is intransitive on `Fin m`, then
either `G` is not `2`-transitive on `S`, or every `π ∈ H₃` fixes `1 : Fin 3`. -/
theorem intransitive_ramsey_dichotomy {S : Type*} {G : Subgroup (Perm S)}
    (hG : IsHighlyHomogeneous G S) {y : ℕ ↪ S} {m : ℕ} (hm : 2 ≤ m)
    {H : Subgroup (Perm (Fin m))} (hy : IsRamseyCanonical G y m H)
    (hnt : ¬ IsPretransitive H (Fin m)) :
    (¬ IsMultiplyPretransitive G S 2) ∨
      ∀ {H₃ : Subgroup (Perm (Fin 3))}, IsRamseyCanonical G y 3 H₃ → ∀ π ∈ H₃, π 1 = 1 := by
  classical
  let z0 : Fin m := ⟨0, by omega⟩
  have hex : ∃ k₀ : Fin m, ¬ ∃ π ∈ H, π z0 = k₀ := by
    by_contra! hall; apply hnt; refine ⟨fun x y ↦ ?_⟩
    obtain ⟨π₁, hπ₁, h1⟩ := hall x; obtain ⟨π₂, hπ₂, h2⟩ := hall y
    exact ⟨⟨π₂ * π₁⁻¹, H.mul_mem hπ₂ (H.inv_mem hπ₁)⟩, by
      change (π₂ * π₁⁻¹) x = y; simp [mul_apply, ← h1, h2]⟩
  obtain ⟨k₀, hk₀⟩ := hex
  let A : Finset (Fin m) := Finset.univ.filter (fun i ↦ ∃ π ∈ H, π k₀ = i)
  have hAne : A.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, H.one_mem, rfl⟩⟩
  have h0A : z0 ∉ A := fun h0 ↦ by
    obtain ⟨π, hπ, hπ0⟩ := (Finset.mem_filter.mp h0).2
    exact hk₀ ⟨π⁻¹, H.inv_mem hπ, by simpa using congrArg (π⁻¹ : Perm (Fin m)) hπ0.symm⟩
  have hA : ∀ π ∈ H, ∀ i ∈ A, π i ∈ A := fun π hπ i hi ↦ by
    obtain ⟨ρ, hρ, rfl⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, π * ρ, H.mul_mem hπ hρ, rfl⟩
  have h := weightZero_embed_dichotomy hG hm hy hAne h0A hA
  by_cases hr : m - 1 - (A.max' hAne).val = 0
  · exact Or.inl (h.1 hr)
  · exact Or.inr (h.2 (Nat.pos_of_ne_zero hr))

end WeightZeroDichotomy

end Equiv.Perm
