module

public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Data.Rat.Encodable
import TauCeti.GroupTheory.FreeGroup.ResiduallyP

/-!
# Neumann–Neumann Two-Generator Embeddings and Rank-Two Free Quotients of Countable Groups

This module formalizes the unrestricted shift wreath extension $\mathcal{W}(G) = G^{\mathbb{Z}}
\rtimes_\sigma \mathbb{Z}$ of a group $G$, the commutator identity $[\psi(g), t] = \delta_0(g)$
between half-line step elements and the shift generator, and the B. H. Neumann–H. Neumann theorem
embedding every countable group (in any universe $u$) into a $2$-generated group in the same
universe and hence into a quotient $F_2 / K$ of the rank-$2$ free group `FreeGroup (Fin 2)`.

We also exhibit `Multiplicative ℚ` as a concrete non-finitely-generated countable witness: it
embeds injectively into a quotient of `FreeGroup (Fin 2)`, whereas residual finiteness of
`FreeGroup (Fin 2)` rules out any injective homomorphism `Multiplicative ℚ →* FreeGroup (Fin 2)`.

## Main declarations

- `Group.shiftIntAction`: the right-shift action `Multiplicative ℤ →* MulAut (ℤ → G)` sending `k`
  to `f ↦ (fun x ↦ f (x - Multiplicative.toAdd k))`.
- `Group.ShiftWreath`: the unrestricted shift wreath extension
  `(ℤ → G) ⋊[shiftIntAction G] Multiplicative ℤ`.
- `Group.shiftWreathGen`: the shift generator `SemidirectProduct.inr (Multiplicative.ofAdd 1)` of
  `ShiftWreath G`, together with `Group.shiftWreathGen_zpow`, `Group.shiftWreathGen_zpow_conj_inl`,
  and `Group.shiftWreathGen_conj_inl`.
- `Group.shiftWreathSingle₀`, `Group.shiftWreathSingle₀_injective`: the injective point-mass
  homomorphism `G →* ShiftWreath G` supported at coordinate `0 : ℤ`.
- `Group.shiftWreathStep`, `Group.commutatorElement_shiftWreathStep_gen`: the half-line step
  element supported on `{x : ℤ | 0 ≤ x}` and its commutator identity
  `⁅shiftWreathStep g, shiftWreathGen G⁆ = shiftWreathSingle₀ G g`.
- `Group.exists_injective_shiftWreath_and_two_generators_of_seq`,
  `Group.exists_injective_and_two_generators_of_seq`: embeds any group `C` into
  `ShiftWreath (ShiftWreath C)` so that a given countable sequence lies in a $2$-generated
  subgroup.
- `Group.exists_two_generated_overgroup_and_injective`: every countable group embeds injectively
  into a $2$-generated overgroup in the same universe.
- `Group.exists_normal_freeGroup_fin_two_and_injective`: every countable group `C` embeds
  injectively into `FreeGroup (Fin 2) ⧸ K` for some normal subgroup `K` of `FreeGroup (Fin 2)`.
- `Group.exists_normal_freeGroup_fin_two_and_injective_multiplicative_rat`,
  `Group.not_exists_injective_multiplicative_rat_to_freeGroup_fin_two`: non-vacuity and sharpness
  witnesses on `Multiplicative ℚ`.
-/

public section

open scoped commutatorElement

namespace Group

universe u

section ShiftWreath

/-- The right-shift action of `Multiplicative ℤ` by group automorphisms on the function group
`ℤ → G`, sending `k` to the automorphism `f ↦ (fun x ↦ f (x - Multiplicative.toAdd k))`. -/
def shiftIntAction (G : Type u) [Group G] : Multiplicative ℤ →* MulAut (ℤ → G) where
  toFun k :=
    { toFun := fun f x ↦ f (x - Multiplicative.toAdd k)
      invFun := fun f x ↦ f (x + Multiplicative.toAdd k)
      left_inv := fun f ↦ funext fun x ↦ congrArg f (add_sub_cancel_right x _)
      right_inv := fun f ↦ funext fun x ↦ congrArg f (sub_add_cancel x _)
      map_mul' := fun _ _ ↦ rfl }
  map_one' := MulEquiv.ext fun f ↦ funext fun x ↦ congrArg f (sub_zero x)
  map_mul' _ _ := MulEquiv.ext fun f ↦ funext fun x ↦ congrArg f (sub_sub x _ _).symm

/-- Function-level unfolding of `Group.shiftIntAction` at an integer shift `k` and function `f`. -/
theorem shiftIntAction_def {G : Type u} [Group G] (k : Multiplicative ℤ) (f : ℤ → G) :
    shiftIntAction G k f = fun x ↦ f (x - Multiplicative.toAdd k) := by
  rfl

/-- Evaluating `Group.shiftIntAction` at shift `k`, function `f`, and coordinate `x` yields
`f (x - Multiplicative.toAdd k)`. -/
@[simp, grind =]
theorem shiftIntAction_apply {G : Type u} [Group G] (k : Multiplicative ℤ) (f : ℤ → G) (x : ℤ) :
    shiftIntAction G k f x = f (x - Multiplicative.toAdd k) := by
  rfl

/-- Evaluating the inverse automorphism `(Group.shiftIntAction G k).symm` at `f` and `x` yields
`f (x + Multiplicative.toAdd k)`. -/
@[simp, grind =]
theorem shiftIntAction_symm_apply {G : Type u} [Group G] (k : Multiplicative ℤ) (f : ℤ → G)
    (x : ℤ) : (shiftIntAction G k).symm f x = f (x + Multiplicative.toAdd k) := by
  rfl

/-- The unrestricted shift wreath extension `(ℤ → G) ⋊[shiftIntAction G] Multiplicative ℤ` of a
group `G` by `ℤ`. -/
abbrev ShiftWreath (G : Type u) [Group G] : Type u :=
  (ℤ → G) ⋊[shiftIntAction G] Multiplicative ℤ

/-- The unrestricted shift wreath extension `ShiftWreath G` is nontrivial for every group `G`, as
the infinite cyclic shift factor `Multiplicative ℤ` embeds injectively. -/
instance instNontrivialShiftWreath (G : Type u) [Group G] : Nontrivial (ShiftWreath G) :=
  SemidirectProduct.inr_injective.nontrivial

/-- The canonical shift generator `SemidirectProduct.inr (Multiplicative.ofAdd 1)` of
`ShiftWreath G`. -/
def shiftWreathGen (G : Type u) [Group G] : ShiftWreath G :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))

/-- Definitional unfolding of `Group.shiftWreathGen` as `SemidirectProduct.inr (ofAdd 1)`. -/
theorem shiftWreathGen_def (G : Type u) [Group G] :
    shiftWreathGen G = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
  rfl

/-- The base component of `Group.shiftWreathGen` is `1`. -/
@[simp, grind =]
theorem left_shiftWreathGen (G : Type u) [Group G] : (shiftWreathGen G).left = 1 := by
  rfl

/-- The cyclic shift component of `Group.shiftWreathGen` is `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem right_shiftWreathGen (G : Type u) [Group G] :
    (shiftWreathGen G).right = Multiplicative.ofAdd (1 : ℤ) := by
  rfl

/-- Raising `Group.shiftWreathGen` to an integer power `k` yields
`SemidirectProduct.inr (Multiplicative.ofAdd k)`. -/
theorem shiftWreathGen_zpow (G : Type u) [Group G] (k : ℤ) :
    shiftWreathGen G ^ k = SemidirectProduct.inr (Multiplicative.ofAdd k) := by
  rw [shiftWreathGen_def, ← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]

/-- Conjugating a base element `SemidirectProduct.inl f` in `ShiftWreath G` by
`shiftWreathGen G ^ k` shifts `f` by `k`, sending `x ↦ f (x - k)`. -/
theorem shiftWreathGen_zpow_conj_inl {G : Type u} [Group G] (k : ℤ) (f : ℤ → G) :
    shiftWreathGen G ^ k * SemidirectProduct.inl f * (shiftWreathGen G ^ k)⁻¹ =
      SemidirectProduct.inl (fun x ↦ f (x - k)) := by
  rw [shiftWreathGen_zpow, ← map_inv, ← SemidirectProduct.inl_aut]
  rfl

/-- Conjugating a base element `SemidirectProduct.inl f` in `ShiftWreath G` by `shiftWreathGen G`
shifts `f` by `1`, sending `x ↦ f (x - 1)`. -/
theorem shiftWreathGen_conj_inl {G : Type u} [Group G] (f : ℤ → G) :
    shiftWreathGen G * SemidirectProduct.inl f * (shiftWreathGen G)⁻¹ =
      SemidirectProduct.inl (fun x ↦ f (x - 1)) := by
  simpa using shiftWreathGen_zpow_conj_inl (G := G) 1 f

/-- The point-mass group homomorphism `G →* ShiftWreath G` embedding `G` at coordinate `0` of the
base group `ℤ → G`. -/
def shiftWreathSingle₀ (G : Type u) [Group G] : G →* ShiftWreath G where
  toFun g := SemidirectProduct.inl fun x ↦ if x = 0 then g else 1
  map_one' := by ext x <;> simp
  map_mul' g₁ g₂ := by
    ext x
    · dsimp
      by_cases hx : x = 0 <;> simp [hx]
    · simp

/-- Definitional unfolding of `Group.shiftWreathSingle₀` at `g : G`. -/
theorem shiftWreathSingle₀_def {G : Type u} [Group G] (g : G) :
    shiftWreathSingle₀ G g = SemidirectProduct.inl (fun x ↦ if x = 0 then g else 1) := by
  rfl

/-- The base component of `Group.shiftWreathSingle₀ G g` at coordinate `x` equals `g` when `x = 0`
and `1` otherwise. -/
@[simp, grind =]
theorem left_shiftWreathSingle₀_apply {G : Type u} [Group G] (g : G) (x : ℤ) :
    (shiftWreathSingle₀ G g).left x = if x = 0 then g else 1 := by
  rfl

/-- The cyclic shift component of `Group.shiftWreathSingle₀ G g` is `1`. -/
@[simp, grind =]
theorem right_shiftWreathSingle₀ {G : Type u} [Group G] (g : G) :
    (shiftWreathSingle₀ G g).right = 1 := by
  rfl

/-- The point-mass homomorphism `Group.shiftWreathSingle₀` is injective. -/
theorem shiftWreathSingle₀_injective (G : Type u) [Group G] :
    Function.Injective (shiftWreathSingle₀ G) :=
  fun _ _ h ↦ by simpa using congrFun (congrArg SemidirectProduct.left h) 0

/-- The half-line step element in `ShiftWreath G` taking value `g` at nonnegative integer
coordinates `0 ≤ x` and `1` at negative coordinates `x < 0`. -/
def shiftWreathStep {G : Type u} [Group G] (g : G) : ShiftWreath G :=
  SemidirectProduct.inl fun x ↦ if 0 ≤ x then g else 1

/-- Definitional unfolding of `Group.shiftWreathStep` at `g : G`. -/
theorem shiftWreathStep_def {G : Type u} [Group G] (g : G) :
    shiftWreathStep g = SemidirectProduct.inl (fun x ↦ if 0 ≤ x then g else 1) := by
  rfl

/-- The base component of `Group.shiftWreathStep g` at coordinate `x` equals `g` when `0 ≤ x` and
`1` otherwise. -/
@[simp, grind =]
theorem left_shiftWreathStep_apply {G : Type u} [Group G] (g : G) (x : ℤ) :
    (shiftWreathStep g).left x = if 0 ≤ x then g else 1 := by
  rfl

/-- The cyclic shift component of `Group.shiftWreathStep g` is `1`. -/
@[simp, grind =]
theorem right_shiftWreathStep {G : Type u} [Group G] (g : G) :
    (shiftWreathStep g).right = 1 := by
  rfl

/-- In `ShiftWreath G`, the group commutator of the half-line step element `shiftWreathStep g`
with the shift generator `shiftWreathGen G` equals the point-mass element `shiftWreathSingle₀ G g`.
-/
theorem commutatorElement_shiftWreathStep_gen {G : Type u} [Group G] (g : G) :
    ⁅shiftWreathStep g, shiftWreathGen G⁆ = shiftWreathSingle₀ G g := by
  rw [commutatorElement_def, mul_assoc (shiftWreathStep g),
    mul_assoc (shiftWreathStep g) (shiftWreathGen G * (shiftWreathStep g)⁻¹),
    shiftWreathStep_def, ← map_inv, shiftWreathGen_conj_inl, ← map_mul, shiftWreathSingle₀_def]
  congr 1
  funext x
  dsimp
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · by_cases hx : 0 ≤ x
    · have hx1 : 1 ≤ x := by omega
      simp [hx0, hx, hx1]
    · have hx1 : ¬ 1 ≤ x := by omega
      simp [hx0, hx, hx1]

end ShiftWreath

section TwoGeneratorEmbedding

/-- Auxiliary parity-separated base function `ℤ → ShiftWreath C` for a sequence `c : ℕ → C`:
`0 ↦ shiftWreathGen C`, `2n + 1 ↦ shiftWreathStep (c n)` for `n : ℕ`, and `1` elsewhere. -/
private def neumannSeqFun {C : Type u} [Group C] (c : ℕ → C) (y : ℤ) : ShiftWreath C :=
  if y = 0 then shiftWreathGen C
  else if 0 < y ∧ y % 2 = 1 then shiftWreathStep (c ((y - 1) / 2).toNat)
  else 1

private lemma commutatorElement_neumannSeqFun_shift {C : Type u} [Group C] (c : ℕ → C) (n : ℕ)
    (y : ℤ) :
    ⁅neumannSeqFun c (y + (2 * (n : ℤ) + 1)), neumannSeqFun c y⁆ =
      if y = 0 then shiftWreathSingle₀ C (c n) else 1 := by
  by_cases hy0 : y = 0
  · subst hy0
    have hpos : 0 < 2 * (n : ℤ) + 1 ∧ (2 * (n : ℤ) + 1) % 2 = 1 := by omega
    have hidx : ((2 * (n : ℤ) + 1 - 1) / 2).toNat = n := by omega
    simp only [zero_add, ↓reduceIte, neumannSeqFun, show ¬(2 * (n : ℤ) + 1 = 0) by omega,
      hpos, and_self, hidx]
    exact commutatorElement_shiftWreathStep_gen (c n)
  · simp only [hy0, ↓reduceIte]
    by_cases hodd : 0 < y ∧ y % 2 = 1
    · have h1 : y + (2 * (n : ℤ) + 1) ≠ 0 := by omega
      have h2 : ¬(0 < y + (2 * (n : ℤ) + 1) ∧ (y + (2 * (n : ℤ) + 1)) % 2 = 1) := by omega
      have hleft : neumannSeqFun c (y + (2 * (n : ℤ) + 1)) = 1 := by
        simp [neumannSeqFun, h1, h2]
      rw [hleft, commutatorElement_one_left]
    · have hright : neumannSeqFun c y = 1 := by simp [neumannSeqFun, hy0, hodd]
      rw [hright, commutatorElement_one_right]

/-- For any group `C` and sequence `c : ℕ → C`, there exist an injective group homomorphism
`ι : C →* ShiftWreath (ShiftWreath C)` and two elements `s, u : ShiftWreath (ShiftWreath C)` such
that every term `ι (c n)` belongs to `Subgroup.closure {s, u}`. -/
theorem exists_injective_shiftWreath_and_two_generators_of_seq {C : Type u} [Group C]
    (c : ℕ → C) :
    ∃ (ι : C →* ShiftWreath (ShiftWreath C)) (s u : ShiftWreath (ShiftWreath C)),
      Function.Injective ι ∧
        ∀ n : ℕ, ι (c n) ∈ Subgroup.closure ({s, u} : Set (ShiftWreath (ShiftWreath C))) := by
  let M := ShiftWreath C
  let P := ShiftWreath M
  let ι : C →* P := (shiftWreathSingle₀ M).comp (shiftWreathSingle₀ C)
  let s : P := shiftWreathGen M
  let u : P := SemidirectProduct.inl (neumannSeqFun c)
  refine ⟨ι, s, u,
    (shiftWreathSingle₀_injective M).comp (shiftWreathSingle₀_injective C), fun n ↦ ?_⟩
  let m : ℤ := 2 * (n : ℤ) + 1
  have hs : s ∈ Subgroup.closure ({s, u} : Set P) := Subgroup.subset_closure (by simp)
  have hu : u ∈ Subgroup.closure ({s, u} : Set P) := Subgroup.subset_closure (by simp)
  have hv_mem : s ^ (-m) * u * (s ^ (-m))⁻¹ ∈ Subgroup.closure ({s, u} : Set P) :=
    mul_mem (mul_mem (zpow_mem hs (-m)) hu) (inv_mem (zpow_mem hs (-m)))
  have hcomm_mem : ⁅s ^ (-m) * u * (s ^ (-m))⁻¹, u⁆ ∈ Subgroup.closure ({s, u} : Set P) := by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hv_mem hu) (inv_mem hv_mem)) (inv_mem hu)
  have hv_eq : s ^ (-m) * u * (s ^ (-m))⁻¹ =
      SemidirectProduct.inl (fun y ↦ neumannSeqFun c (y + m)) := by
    simpa [s, u, sub_neg_eq_add] using shiftWreathGen_zpow_conj_inl (-m) (neumannSeqFun c)
  have hcomm_eq : ⁅s ^ (-m) * u * (s ^ (-m))⁻¹, u⁆ = ι (c n) := by
    rw [hv_eq]
    simp only [u, ι, commutatorElement_def, ← map_inv, ← map_mul, MonoidHom.comp_apply,
      shiftWreathSingle₀_def]
    congr 1
    funext y
    exact commutatorElement_neumannSeqFun_shift c n y
  exact hcomm_eq ▸ hcomm_mem

/-- For any group `C` and sequence `c : ℕ → C`, there exist an overgroup `P` in the same universe,
an injective group homomorphism `ι : C →* P`, and two elements `s, u : P` such that every term
`ι (c n)` belongs to `Subgroup.closure {s, u}`. -/
theorem exists_injective_and_two_generators_of_seq {C : Type u} [Group C] (c : ℕ → C) :
    ∃ (P : Type u) (_ : Group P) (ι : C →* P) (s u : P),
      Function.Injective ι ∧ ∀ n : ℕ, ι (c n) ∈ Subgroup.closure ({s, u} : Set P) :=
  let ⟨ι, s, u, hι, hc⟩ := exists_injective_shiftWreath_and_two_generators_of_seq c
  ⟨ShiftWreath (ShiftWreath C), inferInstance, ι, s, u, hι, hc⟩

/-- **B. H. Neumann–H. Neumann Two-Generator Embedding Theorem.** Every countable group `C` embeds
injectively into a two-generated group `H` in the same universe. -/
theorem exists_two_generated_overgroup_and_injective (C : Type u) [Group C] [Countable C] :
    ∃ (H : Type u) (_ : Group H) (h₀ h₁ : H) (e : C →* H),
      Subgroup.closure ({h₀, h₁} : Set H) = ⊤ ∧ Function.Injective e := by
  obtain ⟨c, hc_surj⟩ := exists_surjective_nat C
  obtain ⟨P, instP, ι, s, u, hι, hc_mem⟩ := exists_injective_and_two_generators_of_seq c
  let L : Subgroup P := Subgroup.closure ({s, u} : Set P)
  have hmem : ∀ x : C, ι x ∈ L := fun x ↦ by
    obtain ⟨n, rfl⟩ := hc_surj x
    exact hc_mem n
  let h₀ : L := ⟨s, Subgroup.subset_closure (by simp)⟩
  let h₁ : L := ⟨u, Subgroup.subset_closure (by simp)⟩
  let e : C →* L := ι.codRestrict L hmem
  let K : Subgroup L := Subgroup.closure ({h₀, h₁} : Set L)
  have hle : L ≤ K.map L.subtype := (Subgroup.closure_le (K.map L.subtype)).mpr fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact ⟨h₀, Subgroup.subset_closure (Set.mem_insert h₀ {h₁}), rfl⟩
    · rw [Set.mem_singleton_iff.mp hz']
      exact ⟨h₁, Subgroup.subset_closure (Set.mem_insert_of_mem h₀ rfl), rfl⟩
  refine ⟨L, inferInstance, h₀, h₁, e, (Subgroup.eq_top_iff' K).mpr fun x ↦ ?_,
    fun x₁ x₂ hx ↦ hι (congrArg Subtype.val hx)⟩
  obtain ⟨y, hyK, hyx⟩ := hle x.2
  exact Subtype.ext hyx ▸ hyK

/-- Every countable group `C` (in any universe `u`) embeds injectively into a quotient
`FreeGroup (Fin 2) ⧸ K` of the free group on two generators by a normal subgroup `K`. -/
theorem exists_normal_freeGroup_fin_two_and_injective (C : Type u) [Group C] [Countable C] :
    ∃ (K : Subgroup (FreeGroup (Fin 2))) (_ : K.Normal) (j : C →* FreeGroup (Fin 2) ⧸ K),
      Function.Injective j := by
  obtain ⟨H, instH, h₀, h₁, e, hgen, he⟩ := exists_two_generated_overgroup_and_injective C
  let π : FreeGroup (Fin 2) →* H := FreeGroup.lift (fun i ↦ if i = 0 then h₀ else h₁)
  have hπ_range : π.range = ⊤ :=
    top_unique <| hgen ▸ (Subgroup.closure_le π.range).mpr fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · exact ⟨FreeGroup.of 0, by simp [π]⟩
      · rw [Set.mem_singleton_iff.mp hz']
        exact ⟨FreeGroup.of 1, by simp [π]⟩
  have hπ_surj : Function.Surjective π := MonoidHom.range_eq_top.mp hπ_range
  let iso : FreeGroup (Fin 2) ⧸ π.ker ≃* H :=
    QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
  exact ⟨π.ker, inferInstance, iso.symm.toMonoidHom.comp e, iso.symm.injective.comp he⟩

end TwoGeneratorEmbedding

section Witnesses

/-- Non-vacuity witness: the countable divisible group `Multiplicative ℚ` (which is not finitely
generated) embeds injectively into a quotient `FreeGroup (Fin 2) ⧸ K` of the rank-two free group. -/
theorem exists_normal_freeGroup_fin_two_and_injective_multiplicative_rat :
    ∃ (K : Subgroup (FreeGroup (Fin 2))) (_ : K.Normal)
      (j : Multiplicative ℚ →* FreeGroup (Fin 2) ⧸ K), Function.Injective j :=
  have : Countable (Multiplicative ℚ) := Multiplicative.toAdd.injective.countable
  exists_normal_freeGroup_fin_two_and_injective (Multiplicative ℚ)

/-- Sharpness witness: `Multiplicative ℚ` admits no injective group homomorphism into
`FreeGroup (Fin 2)` itself, showing that passing to a nontrivial quotient `FreeGroup (Fin 2) ⧸ K`
in `exists_normal_freeGroup_fin_two_and_injective_multiplicative_rat` is essential. -/
theorem not_exists_injective_multiplicative_rat_to_freeGroup_fin_two :
    ¬ ∃ φ : Multiplicative ℚ →* FreeGroup (Fin 2), Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  have h1 : φ (Multiplicative.ofAdd (1 : ℚ)) ≠ 1 :=
    (map_ne_one_iff φ hφ).mpr (by simp)
  obtain ⟨N, hN⟩ := exists_finiteIndexNormalSubgroup_notMem _ h1
  let m : ℕ := N.toSubgroup.index
  have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
  have hpow : (Multiplicative.ofAdd (m : ℚ)⁻¹) ^ m = Multiplicative.ofAdd (1 : ℚ) := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_inv_cancel₀ hm]
  apply hN
  rw [← FiniteIndexNormalSubgroup.mem_toSubgroup_iff, ← hpow, map_pow]
  exact N.toSubgroup.pow_index_mem _

end Witnesses

end Group
