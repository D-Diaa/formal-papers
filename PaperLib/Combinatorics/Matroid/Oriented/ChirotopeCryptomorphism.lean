module

public import PaperLib.Combinatorics.Matroid.Oriented.ChirotopeSignedMatroid

/-!
# Oriented Matroid Chirotope Cryptomorphism and Witnesses on $U_{2,3}$

This module establishes the inverse cryptomorphism from finite signed-circuit oriented matroids
(`OrientedMatroid.SignedMatroid E`) to rank-`r` Grassmann–Plücker chirotopes
(`OrientedMatroid.Chirotope E r`) via relative basis-exchange signs, proves the full round-trip
cryptomorphism identities and uniqueness up to global sign reversal, and exhibits concrete
witnesses on the uniform matroid $U_{2,3}$.

## Main declarations

- `OrientedMatroid.SignedMatroid.exists_chirotope`,
  `OrientedMatroid.SignedMatroid.toChirotope`,
  `OrientedMatroid.SignedMatroid.toChirotope_def`,
  `OrientedMatroid.SignedMatroid.toChirotope_toSignedMatroid`,
  `OrientedMatroid.SignedMatroid.toChirotope_underlyingMatroid_eq`:
  existence and construction of the chirotope induced by a finite signed-circuit oriented matroid
  on `Set.univ` of rank `r`, recovering the signed matroid and its underlying unoriented matroid.
- `OrientedMatroid.Chirotope.eq_or_eq_neg_of_toSignedMatroid_eq`,
  `OrientedMatroid.Chirotope.toSignedMatroid_toChirotope`:
  uniqueness up to `{±1}` of a chirotope inducing a given signed-circuit oriented matroid, and
  the round-trip cryptomorphism `χ.toSignedMatroid.toChirotope = ±χ`.
- `OrientedMatroid.triangleChirotope_underlyingMatroid_eq`,
  `OrientedMatroid.triangleChirotope_reorientSigns_toSignedMatroid_eq`,
  `OrientedMatroid.uniformTwoThreeSignedMatroid_toChirotope`:
  concrete rank-`2` witnesses on `Fin 3` ($U_{2,3}$) linking `OrientedMatroid.triangleChirotope`
  and `OrientedMatroid.uniformTwoThreeSignedMatroid` via sign reorientation.
-/

public section

namespace OrientedMatroid

section SignedMatroidToChirotope

private lemma signType_mul_self_of_ne_zero {s : SignType} (hs : s ≠ 0) : s * s = 1 := by
  revert s; decide

private lemma signType_perm_sign_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : SignType.sign (Equiv.Perm.sign σ : ℤ) ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma toSignFun_ne_zero {E : Type*} {S : SignedSet E} {e : E} (he : e ∈ S.support) :
    S.toSignFun e ≠ 0 :=
  mt SignedSet.toSignFun_eq_zero_iff.mp (not_not.mpr he)

private lemma injective_update_of_notMem_range {α β : Type*} [DecidableEq α]
    {x : α → β} (hx : Function.Injective x) (i : α) {b : β} (hb : b ∉ Set.range x) :
    Function.Injective (Function.update x i b) := fun p q hpq ↦ by
  by_cases hpi : p = i <;> by_cases hqi : q = i
  · exact hpi.trans hqi.symm
  · subst hpi; exact (hb ⟨q, by simpa [Function.update_of_ne hqi] using hpq.symm⟩).elim
  · subst hqi; exact (hb ⟨p, by simpa [Function.update_of_ne hpi] using hpq⟩).elim
  · exact hx (by simpa [Function.update_of_ne hpi, Function.update_of_ne hqi] using hpq)

private lemma notMem_range_of_update_injective {α β : Type*} [DecidableEq α]
    {x : α → β} {i : α} {b : β} (hinj : Function.Injective (Function.update x i b))
    (hbi : b ≠ x i) : b ∉ Set.range x := by
  rintro ⟨m, hm⟩; by_cases hmi : m = i
  · exact hbi (hm.symm.trans (congrArg x hmi))
  · exact hmi (hinj (by simp [Function.update_of_ne hmi, hm]))

private lemma range_update_of_injective {α β : Type*} [DecidableEq α]
    {x : α → β} (hx : Function.Injective x) (i : α) (b : β) :
    Set.range (Function.update x i b) = insert b (Set.range x \ {x i}) := by
  ext y; constructor
  · rintro ⟨j, rfl⟩; by_cases hji : j = i
    · exact Or.inl (hji ▸ Function.update_self j b x)
    · exact Or.inr ⟨⟨j, (Function.update_of_ne hji b x).symm⟩, fun h ↦
        hji (hx ((Function.update_of_ne hji b x).symm.trans (Set.mem_singleton_iff.mp h)))⟩
  · rintro (hy | ⟨⟨j, rfl⟩, hj⟩)
    · exact ⟨i, (Function.update_self i b x).trans hy.symm⟩
    · exact ⟨j, Function.update_of_ne (fun h ↦ hj (congrArg x h)) b x⟩

private lemma notMem_range_update_of_ne {α β : Type*} [DecidableEq α] {x : α → β}
    (hx : Function.Injective x) (i : α) {f g : β} (hgf : g ≠ f) (hg : g ∉ Set.range x) :
    g ∉ Set.range (Function.update x i f) := by
  rw [range_update_of_injective hx i f]; exact fun h ↦ h.elim hgf (hg ·.1)

private lemma notMem_range_update_self {α β : Type*} [DecidableEq α] {x : α → β}
    (hx : Function.Injective x) {i : α} {f : β} (hfx : f ≠ x i) :
    x i ∉ Set.range (Function.update x i f) := by
  rw [range_update_of_injective hx i f]; exact fun h ↦ h.elim (fun h' ↦ hfx h'.symm) (·.2 rfl)

private lemma notMem_of_subset_insert_update {E : Type*} {r : ℕ} {x : Fin r → E}
    (hx : Function.Injective x) {i : Fin r} {f g : E} (hf : f ∉ Set.range x)
    (hg : g ∉ Set.range x) {S : Set E}
    (hsub : S ⊆ insert g (Set.range (Function.update x i f))) : x i ∉ S := fun h ↦
  (hsub h).elim (fun h' ↦ hg ⟨i, h'⟩) fun h' ↦
    (range_update_of_injective hx i f ▸ h').elim (fun h'' ↦ hf ⟨i, h''⟩) (·.2 rfl)

private lemma update_update_self_eq {α β : Type*} [DecidableEq α] (a : α → β) (i : α) (f : β) :
    Function.update (Function.update a i f) i (a i) = a := by
  ext t; by_cases ht : t = i <;> simp [ht]

private lemma update_swap_eq {α β : Type*} [DecidableEq α] (x : α → β) {i j : α}
    (hij : i ≠ j) (f : β) :
    Function.update (Function.update x i f) j (x i) = Function.update x j f ∘ Equiv.swap i j := by
  ext k; by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j <;> [subst hkj; skip] <;> simp [Equiv.swap_apply_of_ne_of_ne, *]

private lemma update_update_swap_eq {α β : Type*} [DecidableEq α] (x : α → β) {i j : α}
    (hij : i ≠ j) (f g : β) :
    Function.update (Function.update x j f) i g =
      Function.update (Function.update x i f) j g ∘ Equiv.swap i j := by
  ext k; by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j <;> [subst hkj; skip] <;> simp [Equiv.swap_apply_of_ne_of_ne, *]

private lemma exists_perm_eq_comp_of_range_eq {E : Type*} {r : ℕ} {x y : Fin r → E}
    (hx : Function.Injective x) (hy : Function.Injective y) (hrange : Set.range x = Set.range y) :
    ∃ σ : Equiv.Perm (Fin r), y = x ∘ σ := by
  let eqSet : Set.range y ≃ Set.range x :=
    ⟨fun a ↦ ⟨a.1, hrange.symm ▸ a.2⟩, fun a ↦ ⟨a.1, hrange ▸ a.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let σ := (Equiv.ofInjective y hy).trans (eqSet.trans (Equiv.ofInjective x hx).symm)
  exact ⟨σ, funext fun i ↦ (congrArg Subtype.val (by simp [σ, eqSet] :
    (Equiv.ofInjective x hx) (σ i) = ⟨y i, hrange.symm ▸ Set.mem_range_self i⟩)).symm⟩

private lemma isBase_insert_sdiff_of_isCircuit {α : Type*} {M : Matroid α} {B S : Set α}
    {f a : α} (hB : M.IsBase B) (hS : M.IsCircuit S) (hSsub : S ⊆ insert f B)
    (haS : a ∈ S) (haB : a ∈ B) : M.IsBase (insert f (B \ {a})) := by
  have hfE : f ∈ M.E := hS.subset_ground (by_contra fun hf ↦
    hS.not_indep (hB.indep.subset ((Set.subset_insert_iff_of_notMem hf).mp hSsub)))
  have hfB : f ∉ B := fun h ↦
    hS.not_indep (hB.indep.subset (hSsub.trans (Set.insert_eq_of_mem h).subset))
  have hind : M.Indep (insert f (B \ {a})) := by
    rw [Matroid.indep_iff_not_dep,
      and_iff_left (Set.insert_subset hfE (Set.sdiff_subset.trans hB.subset_ground))]
    intro hdep; obtain ⟨S', hS'sub, hS'⟩ := hdep.exists_isCircuit_subset
    have hEq := (hS.eq_fundCircuit_of_subset hB.indep hSsub).trans (hS'.eq_fundCircuit_of_subset
      hB.indep (hS'sub.trans (Set.insert_subset_insert Set.sdiff_subset))).symm
    exact (hS'sub (hEq ▸ haS)).elim (fun h ↦ hfB (h ▸ haB)) (fun h ↦ h.2 rfl)
  refine Matroid.isBase_iff_indep_closure_eq.mpr ⟨hind, Set.Subset.antisymm
    (M.closure_subset_ground _) (hB.closure_eq ▸ M.closure_subset_closure_of_subset_closure
      fun x hxB ↦ ?_)⟩
  by_cases hxa : x = a
  · subst hxa
    refine M.closure_subset_closure ?_ (hS.mem_closure_sdiff_singleton_of_mem haS)
    exact fun y hy ↦ (hSsub hy.1).elim (· ▸ Set.mem_insert _ _)
      fun h ↦ Set.mem_insert_of_mem _ ⟨h, hy.2⟩
  · exact M.subset_closure _ (Set.insert_subset hfE (Set.sdiff_subset.trans hB.subset_ground))
      (Set.mem_insert_of_mem _ ⟨hxB, hxa⟩)

private lemma prependTwo_comp_swap01 {α : Type*} {r : ℕ} (hr : 2 ≤ r) (u v : α)
    (γ : Fin (r - 2) → α) :
    prependTwo v u γ ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ = prependTwo u v γ := by
  ext ⟨p, hp⟩; rcases (by omega : p = 0 ∨ p = 1 ∨ 2 ≤ p) with rfl | rfl | hp2
  · simp [prependTwo_zero hr, prependTwo_one hr]
  · simp [prependTwo_zero hr, prependTwo_one hr]
  · have h0 : (⟨p, hp⟩ : Fin r) ≠ ⟨0, by omega⟩ := fun h ↦ by cases h; omega
    have h1 : (⟨p, hp⟩ : Fin r) ≠ ⟨1, by omega⟩ := fun h ↦ by cases h; omega
    simp [prependTwo_def, Equiv.swap_apply_of_ne_of_ne h0 h1, show p ≠ 0 by omega,
      show p ≠ 1 by omega]

private lemma update_prependTwo_zero {α : Type*} {r : ℕ} (hr : 2 ≤ r) (a b c : α)
    (γ : Fin (r - 2) → α) :
    Function.update (prependTwo a b γ) ⟨0, by omega⟩ c = prependTwo c b γ := by
  ext ⟨p, hp⟩; by_cases hp0 : p = 0
  · subst hp0; rw [Function.update_self, prependTwo_zero hr]
  · simp [hp0, Fin.ext_iff, prependTwo_def]

private lemma update_prependTwo_one {α : Type*} {r : ℕ} (hr : 2 ≤ r) (a b c : α)
    (γ : Fin (r - 2) → α) :
    Function.update (prependTwo a b γ) ⟨1, by omega⟩ c = prependTwo a c γ := by
  ext ⟨p, hp⟩; rcases (by omega : p = 0 ∨ p = 1 ∨ 2 ≤ p) with rfl | rfl | hp2
  · simp [Fin.ext_iff, prependTwo_zero hr]
  · rw [Function.update_self, prependTwo_one hr]
  · simp [Fin.ext_iff, prependTwo_def, show p ≠ 0 by omega, show p ≠ 1 by omega]

private lemma grassmannPlucker_of_exchange {E : Type*} {r : ℕ} (χ_fun : (Fin r → E) → SignType)
    (halt : ∀ (σ : Equiv.Perm (Fin r)) (x : Fin r → E),
      χ_fun (x ∘ σ) = SignType.sign (Equiv.Perm.sign σ : ℤ) * χ_fun x)
    (huni : ∀ x, ¬ Function.Injective x → χ_fun x = 0)
    (hex : ∀ (x y : Fin r → E) (i₀ : Fin r), χ_fun x * χ_fun y ≠ 0 → ∃ k : Fin r,
      0 < χ_fun x * χ_fun y *
        χ_fun (Function.update x i₀ (y k)) * χ_fun (Function.update y k (x i₀)))
    (hr : 2 ≤ r) (a b c d : E) (γ : Fin (r - 2) → E)
    (h1 : 0 ≤ χ_fun (prependTwo a d γ) * χ_fun (prependTwo b c γ))
    (h2 : 0 ≤ χ_fun (prependTwo c d γ) * χ_fun (prependTwo a b γ)) :
    0 ≤ χ_fun (prependTwo a c γ) * χ_fun (prependTwo b d γ) := by
  classical
  by_contra hlt
  obtain ⟨⟨kv, hkv⟩, hk⟩ := hex (prependTwo a c γ) (prependTwo b d γ) ⟨0, by omega⟩
    (fun h0 ↦ hlt (by rw [h0]))
  have hswap : ∀ u v : E, χ_fun (prependTwo u v γ) = -χ_fun (prependTwo v u γ) := fun u v ↦ by
    have h := halt (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) (prependTwo v u γ)
    rw [prependTwo_comp_swap01 hr u v γ, Equiv.Perm.sign_swap (by simp [Fin.ext_iff] :
      (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩)] at h; simpa using h
  have hneg : χ_fun (prependTwo a c γ) * χ_fun (prependTwo b d γ) = -1 :=
    (by decide : ∀ s : SignType, ¬ (0 ≤ s) → s = -1) _ hlt
  have hcontra : ∀ s : SignType, 0 ≤ s → ¬ (0 < -1 * s) := by decide
  rcases (by omega : kv = 0 ∨ kv = 1 ∨ 2 ≤ kv) with rfl | rfl | hkv2
  · rw [prependTwo_zero hr, prependTwo_zero hr, update_prependTwo_zero hr,
      update_prependTwo_zero hr, mul_assoc, hneg] at hk
    exact hcontra _ (by simpa [mul_comm] using h1) hk
  · rw [prependTwo_one hr, prependTwo_zero hr, update_prependTwo_zero hr,
      update_prependTwo_one hr, hswap d c, hswap b a] at hk
    have hk' : 0 < (χ_fun (prependTwo a c γ) * χ_fun (prependTwo b d γ)) *
        (χ_fun (prependTwo c d γ) * χ_fun (prependTwo a b γ)) := by
      simpa [neg_mul_neg, mul_assoc] using hk
    rw [hneg] at hk'; exact hcontra _ h2 hk'
  · have h0ne : (⟨0, by omega⟩ : Fin r) ≠ ⟨kv, hkv⟩ := by simp [Fin.ext_iff]; omega
    have hrep : ¬ Function.Injective (Function.update (prependTwo a c γ) ⟨0, by omega⟩
        (prependTwo b d γ ⟨kv, hkv⟩)) := fun hinj ↦ h0ne (hinj (by
      rw [Function.update_self, Function.update_of_ne h0ne.symm, prependTwo_def, prependTwo_def]
      simp [show kv ≠ 0 by omega, show kv ≠ 1 by omega]))
    rw [huni _ hrep, mul_zero, zero_mul] at hk; exact (lt_irrefl 0) hk

private def IsBasisTuple {E : Type*} (M : SignedMatroid E) {r : ℕ} (x : Fin r → E) : Prop :=
  Function.Injective x ∧ M.toMatroid.IsBase (Set.range x)

private lemma isBasisTuple_comp_perm {E : Type*} {M : SignedMatroid E} {r : ℕ}
    {x : Fin r → E} (σ : Equiv.Perm (Fin r)) : IsBasisTuple M (x ∘ σ) ↔ IsBasisTuple M x := by
  simp only [IsBasisTuple, Set.range_comp, σ.surjective.range_eq, Set.image_univ,
    Equiv.injective_comp]

private lemma exists_isBasisTuple_of_isBase {E : Type*} {M : SignedMatroid E} {r : ℕ}
    (hrank : M.toMatroid.rank = r) {B : Set E} (hB : M.toMatroid.IsBase B) :
    ∃ x : Fin r → E, IsBasisTuple M x ∧ Set.range x = B := by
  classical
  have hfin : B.Finite := M.toMatroid.ground_finite.subset hB.subset_ground
  let e : Fin r ≃ hfin.toFinset := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card B hfin, hB.ncard_eq_rank, hrank])).symm
  have hr : Set.range (fun i : Fin r ↦ (e i).1) = B := by
    ext z; refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ hfin.mem_toFinset.mp (e i).2, fun hz ↦ ?_⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨z, hfin.mem_toFinset.mpr hz⟩; exact ⟨i, congrArg Subtype.val hi⟩
  exact ⟨fun i ↦ (e i).1, ⟨Subtype.val_injective.comp e.injective, by rwa [hr]⟩, hr⟩

private lemma exists_isBasisTuple_of_rank_eq {E : Type*} (M : SignedMatroid E) {r : ℕ}
    (hrank : M.toMatroid.rank = r) : ∃ x : Fin r → E, IsBasisTuple M x :=
  let ⟨_, hB⟩ := M.toMatroid.exists_isBase
  let ⟨x, hx, _⟩ := exists_isBasisTuple_of_isBase hrank hB; ⟨x, hx⟩

private lemma isBasisTuple_update_iff {E : Type*} {M : SignedMatroid E} (hME : M.E = Set.univ)
    {r : ℕ} {x : Fin r → E} (hx : IsBasisTuple M x) (i : Fin r) (f : E) :
    IsBasisTuple M (Function.update x i f) ↔
      f = x i ∨ (f ∉ Set.range x ∧ x i ∈ (M.anchoredFundCircuit f (Set.range x)).support) := by
  classical
  by_cases hfx : f = x i
  · subst hfx; simpa using hx
  · constructor
    · intro hupd
      have hfnot : f ∉ Set.range x := notMem_range_of_update_injective hupd.1 hfx
      refine Or.inr ⟨hfnot, by_contra fun hnot ↦ ?_⟩
      have hspec := M.anchoredFundCircuit_spec hx.2 ⟨hME ▸ Set.mem_univ f, hfnot⟩
      have hsub : (M.anchoredFundCircuit f (Set.range x)).support ⊆
          Set.range (Function.update x i f) := by
        rw [range_update_of_injective hx.1 i f]; intro z hz
        exact (Set.mem_insert_iff.mp (hspec.2.1 hz)).elim (· ▸ Set.mem_insert _ _)
          fun hzr ↦ Set.mem_insert_of_mem _ ⟨hzr, fun hzx ↦ hnot (hzx ▸ hz)⟩
      exact hspec.1.toMatroid_isCircuit.not_indep (hupd.2.indep.subset hsub)
    · rintro (h | ⟨hfnot, hxiC⟩)
      · exact (hfx h).elim
      · have hspec := M.anchoredFundCircuit_spec hx.2 ⟨hME ▸ Set.mem_univ f, hfnot⟩
        refine ⟨injective_update_of_notMem_range hx.1 i hfnot, ?_⟩
        rw [range_update_of_injective hx.1 i f]
        exact isBase_insert_sdiff_of_isCircuit hx.2 hspec.1.toMatroid_isCircuit hspec.2.1 hxiC
          ⟨i, rfl⟩

private lemma mem_anchoredFundCircuit_of_update {E : Type*} {M : SignedMatroid E}
    (hME : M.E = Set.univ) {r : ℕ} {x : Fin r → E} (hx : IsBasisTuple M x) {i : Fin r}
    {f : E} (hupd : IsBasisTuple M (Function.update x i f)) (hfx : f ≠ x i) :
    x i ∈ (M.anchoredFundCircuit f (Set.range x)).support :=
  (((isBasisTuple_update_iff hME hx i f).mp hupd).resolve_left hfx).2

private lemma exists_basis_exchange_step {E : Type*} {M : SignedMatroid E} {r : ℕ}
    {x y : Fin r → E} (hx : IsBasisTuple M x) (hy : IsBasisTuple M y) {l : Fin r}
    (hl : x l ∈ Set.range x \ Set.range y) :
    ∃ k : Fin r, y k ∈ Set.range y \ Set.range x ∧ IsBasisTuple M (Function.update x l (y k)) := by
  classical
  obtain ⟨b, ⟨⟨k, rfl⟩, hk2⟩, hb⟩ := hx.2.exchange hy.2 hl
  refine ⟨k, ⟨⟨k, rfl⟩, hk2⟩, injective_update_of_notMem_range hx.1 l hk2, ?_⟩
  rwa [range_update_of_injective hx.1 l (y k)]

private noncomputable def stepSign {E : Type*} (M : SignedMatroid E) {r : ℕ} (x : Fin r → E)
    (i : Fin r) (f : E) : SignType := by
  classical exact if f = x i then 1 else (M.anchoredFundCircuit f (Set.range x)).toSignFun (x i)

private lemma stepSign_of_ne {E : Type*} (M : SignedMatroid E) {r : ℕ} {x : Fin r → E}
    {i : Fin r} {f : E} (hfx : f ≠ x i) :
    stepSign M x i f = (M.anchoredFundCircuit f (Set.range x)).toSignFun (x i) := by
  classical simp [stepSign, hfx]

private lemma stepSign_of_notMem {E : Type*} (M : SignedMatroid E) {r : ℕ} {x : Fin r → E}
    (i : Fin r) {f : E} (hf : f ∉ Set.range x) :
    stepSign M x i f = (M.anchoredFundCircuit f (Set.range x)).toSignFun (x i) :=
  stepSign_of_ne M fun h ↦ hf ⟨i, h.symm⟩

private lemma stepSign_comp_perm {E : Type*} (M : SignedMatroid E) {r : ℕ} (x : Fin r → E)
    (σ : Equiv.Perm (Fin r)) (i : Fin r) (f : E) :
    stepSign M (x ∘ σ) i f = stepSign M x (σ i) f := by
  classical simp [stepSign, Set.range_comp, σ.surjective.range_eq]

private lemma stepSign_ne_zero_iff {E : Type*} {M : SignedMatroid E} (hME : M.E = Set.univ)
    {r : ℕ} {x : Fin r → E} (hx : IsBasisTuple M x) (i : Fin r) (f : E) :
    stepSign M x i f ≠ 0 ↔ IsBasisTuple M (Function.update x i f) := by
  classical
  rw [stepSign, isBasisTuple_update_iff hME hx i f]
  by_cases hfx : f = x i
  · simp [hfx]
  · by_cases hf : f ∈ Set.range x
    · simp [hfx, hf, M.anchoredFundCircuit_eq_empty_of_not fun h ↦ h.2.2 hf]
    · simp [hfx, hf]; tauto

private lemma afc_spec {E : Type*} {M : SignedMatroid E} (hME : M.E = Set.univ)
    {r : ℕ} {x : Fin r → E} (hx : IsBasisTuple M x) {g : E} (hg : g ∉ Set.range x) :
    M.IsCircuit (M.anchoredFundCircuit g (Set.range x)) ∧
      (M.anchoredFundCircuit g (Set.range x)).support ⊆ insert g (Set.range x) ∧
      g ∈ (M.anchoredFundCircuit g (Set.range x)).neg :=
  M.anchoredFundCircuit_spec hx.2 ⟨hME ▸ Set.mem_univ g, hg⟩

private lemma isCircuit_eq_or_neg_anchoredFundCircuit {E : Type*} {M : SignedMatroid E}
    (hME : M.E = Set.univ) {r : ℕ} {x : Fin r → E} (hx : IsBasisTuple M x) {g : E}
    (hg : g ∉ Set.range x) {A : SignedSet E} (hA : M.IsCircuit A)
    (hAsub : A.support ⊆ insert g (Set.range x)) :
    A = M.anchoredFundCircuit g (Set.range x) ∨ A = -M.anchoredFundCircuit g (Set.range x) :=
  have hD := afc_spec hME hx hg
  M.eq_or_eq_neg_of_subset hA hD.1 (hA.toMatroid_isCircuit.eq_fundCircuit_of_subset hx.2.indep hAsub
    ▸ (hD.1.toMatroid_isCircuit.eq_fundCircuit_of_subset hx.2.indep hD.2.1).symm.subset)

private lemma mul_eq_of_eq_or_eq_neg {E : Type*} {A D : SignedSet E}
    (h : A = D ∨ A = -D) (u v : E) :
    A.toSignFun u * A.toSignFun v = D.toSignFun u * D.toSignFun v := by
  rcases h with rfl | rfl <;> simp

private lemma support_eq_of_eq_or_eq_neg {E : Type*} {A D : SignedSet E}
    (h : A = D ∨ A = -D) : A.support = D.support := by rcases h with h | h <;> simp [h]

private lemma toSignFun_eq_of_eq_or_eq_neg_anchor {E : Type*} {M : SignedMatroid E}
    (hME : M.E = Set.univ) {r : ℕ} {x : Fin r → E} (hx : IsBasisTuple M x) {g : E}
    (hg : g ∉ Set.range x) {A : SignedSet E} (hA : M.IsCircuit A)
    (hAsub : A.support ⊆ insert g (Set.range x)) (u : E) :
    (M.anchoredFundCircuit g (Set.range x)).toSignFun u = -(A.toSignFun g * A.toSignFun u) := by
  have h := mul_eq_of_eq_or_eq_neg (isCircuit_eq_or_neg_anchoredFundCircuit hME hx hg hA hAsub) u g
  rw [SignedSet.toSignFun_apply_of_mem_neg (afc_spec hME hx hg).2.2] at h
  simpa [mul_neg, neg_mul, mul_comm, neg_neg] using congrArg Neg.neg h.symm

private lemma insert_self_range_update_subset {α β : Type*} [DecidableEq α] {x : α → β}
    (hx : Function.Injective x) (i : α) (f : β) :
    insert (x i) (Set.range (Function.update x i f)) ⊆ insert f (Set.range x) := by
  rw [range_update_of_injective hx i f]; rintro z (rfl | rfl | ⟨h, _⟩) <;>
    simp [Set.mem_insert_iff, *]

private lemma subset_insert_range_of_update {α β : Type*} [DecidableEq α] {x : α → β}
    (hx : Function.Injective x) {i : α} {f g : β} {S : Set β}
    (hS : S ⊆ insert g (Set.range (Function.update x i f))) (hf : f ∉ S) :
    S ⊆ insert g (Set.range x) := fun _ hz ↦ (hS hz).elim (· ▸ Set.mem_insert _ _) fun hzx ↦
  (range_update_of_injective hx i f ▸ hzx).elim (fun h ↦ (hf (h ▸ hz)).elim)
    (fun h ↦ Set.mem_insert_of_mem _ h.1)

private lemma union_sdiff_subset_insert_update {α β : Type*} [DecidableEq α] {x : α → β}
    (hx : Function.Injective x) {i : α} {f g : β} {S₁ S₂ : Set β}
    (h₁ : S₁ ⊆ insert f (Set.range x)) (h₂ : S₂ ⊆ insert g (Set.range x)) :
    (S₁ ∪ S₂) \ {x i} ⊆ insert g (Set.range (Function.update x i f)) := by
  rw [range_update_of_injective hx i f]; rintro z ⟨hz₁ | hz₂, hzi⟩
  exacts [(h₁ hz₁).elim (· ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (fun h ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨h, hzi⟩)),
    (h₂ hz₂).elim (· ▸ Set.mem_insert _ _)
      (fun h ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨h, hzi⟩))]

private lemma union_sdiff_update_subset_insert {α β : Type*} [DecidableEq α] {x : α → β}
    (hx : Function.Injective x) {i : α} {f g : β} {S₁ S₂ : Set β}
    (h₁ : S₁ ⊆ insert f (Set.range x))
    (h₂ : S₂ ⊆ insert g (Set.range (Function.update x i f))) :
    (S₁ ∪ S₂) \ {f} ⊆ insert g (Set.range x) := by
  rintro z ⟨hz₁ | hz₂, hzf⟩
  · exact (h₁ hz₁).elim (fun h ↦ (hzf h).elim) (Set.mem_insert_of_mem _)
  · exact (h₂ hz₂).elim (· ▸ Set.mem_insert _ _) fun hzx ↦ (range_update_of_injective hx i f ▸
      hzx).elim (fun h ↦ (hzf h).elim) (fun h ↦ Set.mem_insert_of_mem _ h.1)

private lemma union_sdiff_update_subset_insert_update {α β : Type*} [DecidableEq α] {x : α → β}
    (hx : Function.Injective x) {i j : α} {f g : β} {S₁ S₂ : Set β}
    (h₁ : S₁ ⊆ insert f (Set.range x))
    (h₂ : S₂ ⊆ insert g (Set.range (Function.update x i f))) :
    (S₁ ∪ S₂) \ {x j} ⊆ insert f (Set.range (Function.update x j g)) := by
  rw [range_update_of_injective hx j g]; rintro z ⟨hz₁ | hz₂, hzj⟩
  · exact (h₁ hz₁).elim (· ▸ Set.mem_insert _ _)
      fun h ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨h, hzj⟩)
  · exact (h₂ hz₂).elim (· ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)) fun hzx₁ ↦
      (range_update_of_injective hx i f ▸ hzx₁).elim (· ▸ Set.mem_insert _ _)
        fun h ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨h.1, hzj⟩)

private lemma stepSign_self_symm {E : Type*} {M : SignedMatroid E} (hME : M.E = Set.univ)
    {r : ℕ} {x : Fin r → E} (hx : IsBasisTuple M x) {i : Fin r} {f : E}
    (hupd : IsBasisTuple M (Function.update x i f)) :
    stepSign M (Function.update x i f) i (x i) = stepSign M x i f := by
  classical
  by_cases hfx : f = x i
  · subst hfx; simp [stepSign]
  · have hfnot : f ∉ Set.range x := notMem_range_of_update_injective hupd.1 hfx
    let D := M.anchoredFundCircuit (x i) (Set.range (Function.update x i f))
    have hD := afc_spec hME hupd (notMem_range_update_self hx.1 hfx)
    have hval := toSignFun_eq_of_eq_or_eq_neg_anchor hME hx hfnot hD.1
      (hD.2.1.trans (insert_self_range_update_subset hx.1 i f)) (x i)
    rw [SignedSet.toSignFun_apply_of_mem_neg hD.2.2, mul_neg, mul_one, neg_neg] at hval
    rw [stepSign_of_ne M (by rw [Function.update_self]; exact Ne.symm hfx),
      Function.update_self, stepSign_of_ne M hfx, hval]

private lemma circuit_ne_and_ne_neg_of_mem_notMem {E : Type*} {C₁ C₂ : SignedSet E} {g : E}
    (hg₂ : g ∈ C₂.support) (hg₁ : g ∉ C₁.support) : C₁ ≠ C₂ ∧ C₁ ≠ -C₂ :=
  ⟨fun h ↦ hg₁ (h ▸ hg₂), fun h ↦ hg₁ (by simpa [h] using hg₂)⟩

private lemma circuit_elim_sign {E : Type*} {M : SignedMatroid E} {C₁ C₂ : SignedSet E} {e : E}
    (h₁ : M.IsCircuit C₁) (h₂ : M.IsCircuit C₂) (he₁ : C₁.toSignFun e ≠ 0)
    (he₂ : C₂.toSignFun e ≠ 0) (hne : C₁ ≠ C₂ ∧ C₁ ≠ -C₂) :
    ∃ C₃ : SignedSet E, M.IsCircuit C₃ ∧ C₃.support ⊆ (C₁.support ∪ C₂.support) \ {e} ∧
      (∀ g ∈ C₃.support, g ∉ C₂.support → C₃.toSignFun g = C₁.toSignFun e * C₁.toSignFun g) ∧
      (∀ g ∈ C₃.support, g ∉ C₁.support →
        C₃.toSignFun g = -(C₂.toSignFun e * C₂.toSignFun g)) := by
  have hpos : ∀ {C : SignedSet E}, M.IsCircuit C → C.toSignFun e ≠ 0 →
      ∃ A : SignedSet E, M.IsCircuit A ∧ A.support = C.support ∧ e ∈ A.pos ∧
        (∀ g, A.toSignFun g = C.toSignFun e * C.toSignFun g) ∧ (A = C ∨ A = -C) := by
    intro C hC he; rcases SignType.trichotomy (C.toSignFun e) with h | h | h
    · exact ⟨-C, M.isCircuit_neg hC, by simp, SignedSet.toSignFun_eq_neg_one_iff.mp h,
        fun _ ↦ by simp [h], Or.inr rfl⟩
    · exact (he h).elim
    · exact ⟨C, hC, rfl, SignedSet.toSignFun_eq_one_iff.mp h, fun _ ↦ by simp [h], Or.inl rfl⟩
  obtain ⟨A₁, hA₁, hA₁p, heA₁, hA₁s, hA₁eq⟩ := hpos h₁ he₁
  obtain ⟨B₂, hB₂, hB₂p, heB₂, hB₂s, hB₂eq⟩ := hpos h₂ he₂
  let A₂ := -B₂
  have hA₂p : A₂.support = C₂.support := by simp [A₂, hB₂p]
  have hA₂s : ∀ g, A₂.toSignFun g = -(C₂.toSignFun e * C₂.toSignFun g) := fun g ↦ by
    simp [A₂, hB₂s]
  have hAne : A₁ ≠ -A₂ := by
    rcases hA₁eq with rfl | rfl <;> rcases hB₂eq with rfl | rfl
    exacts [hne.1, by simpa [A₂] using hne.2,
      fun h ↦ hne.2 (neg_eq_iff_eq_neg.mp (by simpa [A₂] using h)),
      fun h ↦ hne.1 (neg_inj.mp (by simpa [A₂] using h))]
  obtain ⟨C₃, hC₃, hp, hn⟩ := M.circuit_elim hA₁ (M.isCircuit_neg hB₂) hAne heA₁
    (by simpa [A₂] using heB₂)
  refine ⟨C₃, hC₃, ?_, fun g hg hg₂ ↦ ?_, fun g hg hg₁ ↦ ?_⟩
  · rintro g (h | h) <;> [exact ⟨(hp h).1.imp (hA₁p ▸ A₁.pos_subset_support ·)
        (hA₂p ▸ A₂.pos_subset_support ·), (hp h).2⟩;
      exact ⟨(hn h).1.imp (hA₁p ▸ A₁.neg_subset_support ·)
        (hA₂p ▸ A₂.neg_subset_support ·), (hn h).2⟩]
  · rw [← hA₁s]; rcases hg with h | h
    · rw [C₃.toSignFun_apply_of_mem_pos h, A₁.toSignFun_apply_of_mem_pos
        ((hp h).1.resolve_right fun x ↦ hg₂ (hA₂p ▸ A₂.pos_subset_support x))]
    · rw [C₃.toSignFun_apply_of_mem_neg h, A₁.toSignFun_apply_of_mem_neg
        ((hn h).1.resolve_right fun x ↦ hg₂ (hA₂p ▸ A₂.neg_subset_support x))]
  · rw [← hA₂s]; rcases hg with h | h
    · rw [C₃.toSignFun_apply_of_mem_pos h, A₂.toSignFun_apply_of_mem_pos
        ((hp h).1.resolve_left fun x ↦ hg₁ (hA₁p ▸ A₁.pos_subset_support x))]
    · rw [C₃.toSignFun_apply_of_mem_neg h, A₂.toSignFun_apply_of_mem_neg
        ((hn h).1.resolve_left fun x ↦ hg₁ (hA₁p ▸ A₁.neg_subset_support x))]

private lemma stepSign_same_idx {E : Type*} {M : SignedMatroid E} (hME : M.E = Set.univ)
    {r : ℕ} {x : Fin r → E} (hx : IsBasisTuple M x) (i : Fin r) {f g : E}
    (hf : IsBasisTuple M (Function.update x i f)) (hg : IsBasisTuple M (Function.update x i g)) :
    stepSign M x i f * stepSign M (Function.update x i f) i g = stepSign M x i g := by
  classical
  by_cases hfx : f = x i
  · subst hfx; simp [stepSign]
  · by_cases hgx : g = x i
    · subst hgx; rw [stepSign_self_symm hME hx hf,
        signType_mul_self_of_ne_zero ((stepSign_ne_zero_iff hME hx i f).mpr hf)]; simp [stepSign]
    · by_cases hfg : f = g
      · subst hfg; rw [show stepSign M (Function.update x i f) i f = 1 by simp [stepSign], mul_one]
      · have hfnot : f ∉ Set.range x := notMem_range_of_update_injective hf.1 hfx
        have hgnot : g ∉ Set.range x := notMem_range_of_update_injective hg.1 hgx
        have hgn1 := notMem_range_update_of_ne hx.1 i (Ne.symm hfg) hgnot
        let C₁ := M.anchoredFundCircuit f (Set.range x)
        let C₂ := M.anchoredFundCircuit g (Set.range x)
        have hC₁ := afc_spec hME hx hfnot; have hC₂ := afc_spec hME hx hgnot
        have hxif := mem_anchoredFundCircuit_of_update hME hx hf hfx
        have hgnot₁ : g ∉ C₁.support :=
          fun h ↦ (Set.mem_insert_iff.mp (hC₁.2.1 h)).elim (fun h' ↦ hfg h'.symm) hgnot
        obtain ⟨A, hA, hAsub, hA_not₂, hA_not₁⟩ := circuit_elim_sign hC₁.1 hC₂.1
          (toSignFun_ne_zero hxif)
          (toSignFun_ne_zero (mem_anchoredFundCircuit_of_update hME hx hg hgx))
          (circuit_ne_and_ne_neg_of_mem_notMem (SignedSet.neg_subset_support _ hC₂.2.2) hgnot₁)
        have hAsub' := hAsub.trans (union_sdiff_subset_insert_update hx.1 hC₁.2.1 hC₂.2.1)
        have hgA : g ∈ A.support := by_contra fun h ↦ hA.toMatroid_isCircuit.not_indep
          (hf.2.indep.subset fun z hz ↦
            (Set.mem_insert_iff.mp (hAsub' hz)).resolve_left fun hzg ↦ h (hzg ▸ hz))
        have hg' : IsBasisTuple M (Function.update (Function.update x i f) i g) := by
          simpa [Function.update_idem] using hg
        have hfC₃ : f ∈ (M.anchoredFundCircuit g (Set.range (Function.update x i f))).support :=
          by simpa using mem_anchoredFundCircuit_of_update hME hf hg' (by simp [Ne.symm hfg])
        have hAC₃ := isCircuit_eq_or_neg_anchoredFundCircuit hME hf hgn1 hA hAsub'
        have hAf := hA_not₂ f ((support_eq_of_eq_or_eq_neg hAC₃).symm ▸ hfC₃)
          fun h ↦ hfnot ((Set.mem_insert_iff.mp (hC₂.2.1 h)).resolve_left hfg)
        have heq := toSignFun_eq_of_eq_or_eq_neg_anchor hME hf hgn1 hA hAsub' f
        rw [hA_not₁ g hgA hgnot₁, hAf, SignedSet.toSignFun_apply_of_mem_neg hC₁.2.2,
          SignedSet.toSignFun_apply_of_mem_neg hC₂.2.2] at heq
        simp only [mul_neg, mul_one, neg_neg] at heq
        rw [stepSign_of_ne M hfx, stepSign_of_ne M hgx,
          stepSign_of_ne M (by rw [Function.update_self]; exact Ne.symm hfg),
          Function.update_self, heq, mul_comm (C₂.toSignFun (x i)), ← mul_assoc,
          signType_mul_self_of_ne_zero (toSignFun_ne_zero hxif), one_mul]

private lemma mem_anchoredFundCircuit_update_of_ne {E : Type*} {M : SignedMatroid E}
    (hME : M.E = Set.univ) {r : ℕ} {x : Fin r → E} {i j : Fin r} (hij : j ≠ i) {f g : E}
    (hg : g ∉ Set.range x) (hx₁ : IsBasisTuple M (Function.update x i f))
    (hw : IsBasisTuple M (Function.update (Function.update x i f) j g)) :
    x j ∈ (M.anchoredFundCircuit g (Set.range (Function.update x i f))).support := by
  simpa [Function.update_of_ne hij] using mem_anchoredFundCircuit_of_update hME hx₁ hw
    (by rw [Function.update_of_ne hij]; exact fun h ↦ hg ⟨j, h.symm⟩)

private lemma mem_anchoredFundCircuit_update_swap {E : Type*} {M : SignedMatroid E}
    (hME : M.E = Set.univ) {r : ℕ} {x : Fin r → E} (hx : IsBasisTuple M x) {i : Fin r}
    {f g : E} (hg : g ∉ Set.range x) (hx₁ : IsBasisTuple M (Function.update x i f))
    (hg₁ : g ∉ Set.range (Function.update x i f)) {u : E}
    (hu : u ∈ (M.anchoredFundCircuit g (Set.range x)).support)
    (hnot : u ∉ (M.anchoredFundCircuit g (Set.range (Function.update x i f))).support) :
    f ∈ (M.anchoredFundCircuit g (Set.range (Function.update x i f))).support := by
  by_contra hfnot
  have hD₁ := afc_spec hME hx₁ hg₁
  have hDC := isCircuit_eq_or_neg_anchoredFundCircuit hME hx hg hD₁.1
    (subset_insert_range_of_update hx.1 hD₁.2.1 hfnot)
  exact hnot ((support_eq_of_eq_or_eq_neg hDC).symm ▸ hu)

private lemma stepSign_square_same_elem {E : Type*} {M : SignedMatroid E} (hME : M.E = Set.univ)
    {r : ℕ} {x : Fin r → E} (hx : IsBasisTuple M x) {i j : Fin r}
    (hij : i ≠ j) {f g : E} (hf : f ∉ Set.range x) (hg : g ∉ Set.range x) (hfg : f ≠ g)
    (hx₁ : IsBasisTuple M (Function.update x i f)) (hx₂ : IsBasisTuple M (Function.update x j f))
    (hw₁ : IsBasisTuple M (Function.update (Function.update x i f) j g)) :
    stepSign M x i f * stepSign M (Function.update x i f) j g =
      -(stepSign M x j f * stepSign M (Function.update x j f) i g) := by
  classical
  let x₁ := Function.update x i f; let x₂ := Function.update x j f
  have hg₁ := notMem_range_update_of_ne hx.1 i (Ne.symm hfg) hg
  have hg₂ := notMem_range_update_of_ne hx.1 j (Ne.symm hfg) hg
  have hw₂ : IsBasisTuple M (Function.update x₂ i g) := by
    rw [update_update_swap_eq x hij f g, isBasisTuple_comp_perm]; exact hw₁
  let C₁ := M.anchoredFundCircuit f (Set.range x)
  let D₁ := M.anchoredFundCircuit g (Set.range x₁); let D₂ := M.anchoredFundCircuit g (Set.range x₂)
  have hC₁ := afc_spec hME hx hf; have hD₁ := afc_spec hME hx₁ hg₁; have hD₂ := afc_spec hME hx₂ hg₂
  have hxj₁ := mem_anchoredFundCircuit_of_update hME hx hx₂ (fun h ↦ hf ⟨j, h.symm⟩)
  have hxjD₁ := mem_anchoredFundCircuit_update_of_ne hME hij.symm hg hx₁ hw₁
  have hxiD₂ := mem_anchoredFundCircuit_update_of_ne hME hij hg hx₂ hw₂
  have hgnotC : g ∉ C₁.support := fun h ↦ (hC₁.2.1 h).elim (fun h' ↦ hfg h'.symm) hg
  obtain ⟨E₀, hE₀, hEsub, hE_not₂, hE_not₁⟩ := circuit_elim_sign hC₁.1 hD₁.1
    (toSignFun_ne_zero hxj₁) (toSignFun_ne_zero hxjD₁)
    (circuit_ne_and_ne_neg_of_mem_notMem (SignedSet.neg_subset_support _ hD₁.2.2) hgnotC)
  have hEsub' : E₀.support ⊆ insert g (Set.range x₂) := by
    have h := hEsub.trans (union_sdiff_update_subset_insert_update hx.1 hC₁.2.1 hD₁.2.1)
    rwa [range_update_of_injective hx.1 j g, Set.insert_comm,
      ← range_update_of_injective hx.1 j f] at h
  have hED₂ := isCircuit_eq_or_neg_anchoredFundCircuit hME hx₂ hg₂ hE₀ hEsub'
  have hEi := hE_not₂ (x i) ((support_eq_of_eq_or_eq_neg hED₂).symm ▸ hxiD₂)
    (notMem_of_subset_insert_update hx.1 hf hg hD₁.2.1)
  have hEg := hE_not₁ g
    ((support_eq_of_eq_or_eq_neg hED₂).symm ▸ SignedSet.neg_subset_support _ hD₂.2.2) hgnotC
  have heq := toSignFun_eq_of_eq_or_eq_neg_anchor hME hx₂ hg₂ hE₀ hEsub' (x i)
  rw [hEi, hEg, SignedSet.toSignFun_apply_of_mem_neg hD₁.2.2] at heq
  simp only [mul_neg, mul_one, neg_neg] at heq
  rw [stepSign_of_notMem M i hf, stepSign_of_notMem M j hg₁, stepSign_of_notMem M j hf,
    stepSign_of_notMem M i hg₂]
  simp only [Function.update_of_ne hij.symm, Function.update_of_ne hij]
  rw [heq, mul_neg, show C₁.toSignFun (x j) * (D₁.toSignFun (x j) * (C₁.toSignFun (x j) *
      C₁.toSignFun (x i))) = (C₁.toSignFun (x j) * C₁.toSignFun (x j)) *
      (C₁.toSignFun (x i) * D₁.toSignFun (x j)) by ac_rfl,
    signType_mul_self_of_ne_zero (toSignFun_ne_zero hxj₁), one_mul, neg_neg]

private lemma stepSign_square_of_zero {E : Type*} {M : SignedMatroid E} (hME : M.E = Set.univ)
    {r : ℕ} {x : Fin r → E} (hx : IsBasisTuple M x) {i j : Fin r}
    (hij : i ≠ j) {f g : E} (hf : f ∉ Set.range x) (hg : g ∉ Set.range x) (hfg : f ≠ g)
    (hx₁ : IsBasisTuple M (Function.update x i f)) (hx₂ : IsBasisTuple M (Function.update x j g))
    (hzero : ¬ IsBasisTuple M (Function.update (Function.update x i f) j g)) :
    IsBasisTuple M (Function.update x j f) := by
  classical
  by_contra hnot
  let x₁ := Function.update x i f
  have hg₁ := notMem_range_update_of_ne hx.1 i (Ne.symm hfg) hg
  let C₁ := M.anchoredFundCircuit f (Set.range x); let D₁ := M.anchoredFundCircuit g (Set.range x₁)
  have hC₁ := afc_spec hME hx hf; have hD₁ := afc_spec hME hx₁ hg₁
  have hxj₁ : x j ∉ C₁.support :=
    fun h ↦ hnot ((isBasisTuple_update_iff hME hx j f).mpr (Or.inr ⟨hf, h⟩))
  have hxjD₁ : x j ∉ D₁.support := fun h ↦ hzero ((isBasisTuple_update_iff hME hx₁ j g).mpr
    (Or.inr ⟨hg₁, by simpa [x₁, Function.update_of_ne hij.symm] using h⟩))
  have hxj₂ := mem_anchoredFundCircuit_of_update hME hx hx₂ (fun h ↦ hg ⟨j, h.symm⟩)
  have hfD₁ := mem_anchoredFundCircuit_update_swap hME hx hg hx₁ hg₁ hxj₂ hxjD₁
  have hgC₁ : g ∉ C₁.support := fun h ↦ (hC₁.2.1 h).elim (fun h' ↦ hfg h'.symm) hg
  obtain ⟨A, hA, hAsub, _, _⟩ := circuit_elim_sign hC₁.1 hD₁.1
    (by simp [SignedSet.toSignFun_apply_of_mem_neg hC₁.2.2]) (toSignFun_ne_zero hfD₁)
    (circuit_ne_and_ne_neg_of_mem_notMem (SignedSet.neg_subset_support _ hD₁.2.2) hgC₁)
  have hAC₂ := isCircuit_eq_or_neg_anchoredFundCircuit hME hx hg hA
    (hAsub.trans (union_sdiff_update_subset_insert hx.1 hC₁.2.1 hD₁.2.1))
  exact (hAsub ((support_eq_of_eq_or_eq_neg hAC₂).symm ▸ hxj₂)).1.elim hxj₁ hxjD₁

private lemma stepSign_square_of_notMem {E : Type*} {M : SignedMatroid E} (hME : M.E = Set.univ)
    {r : ℕ} {x : Fin r → E} (hx : IsBasisTuple M x) {i j : Fin r}
    (hij : i ≠ j) {f g : E} (hf : f ∉ Set.range x) (hg : g ∉ Set.range x) (hfg : f ≠ g)
    (hx₁ : IsBasisTuple M (Function.update x i f)) (hx₂ : IsBasisTuple M (Function.update x j g))
    (_hx₁₂ : IsBasisTuple M (Function.update (Function.update x i f) j g))
    (hnot : x j ∉ (M.anchoredFundCircuit f (Set.range x)).support) :
    stepSign M x i f * stepSign M (Function.update x i f) j g =
      stepSign M x j g * stepSign M (Function.update x j g) i f := by
  classical
  let x₁ := Function.update x i f; let x₂ := Function.update x j g
  have hf₂ := notMem_range_update_of_ne hx.1 j hfg hf
  have hg₁ := notMem_range_update_of_ne hx.1 i (Ne.symm hfg) hg
  let C₁ := M.anchoredFundCircuit f (Set.range x)
  let C₂ := M.anchoredFundCircuit g (Set.range x); let D₁ := M.anchoredFundCircuit g (Set.range x₁)
  have hC₁ := afc_spec hME hx hf; have hC₂ := afc_spec hME hx hg; have hD₁ := afc_spec hME hx₁ hg₁
  have hC₁sub : C₁.support ⊆ insert f (Set.range x₂) := fun z hz ↦ by
    dsimp only [x₂]; rw [range_update_of_injective hx.1 j g]
    exact (hC₁.2.1 hz).elim (· ▸ Set.mem_insert _ _)
      fun hzx ↦ Set.mem_insert_of_mem _ (Or.inr ⟨hzx, fun h ↦ hnot (h ▸ hz)⟩)
  have hD₂_eq := toSignFun_eq_of_eq_or_eq_neg_anchor hME hx₂ hf₂ hC₁.1 hC₁sub (x i)
  rw [SignedSet.toSignFun_apply_of_mem_neg hC₁.2.2, neg_mul, one_mul, neg_neg] at hD₂_eq
  have hD₁_eq : D₁.toSignFun (x j) = C₂.toSignFun (x j) := by
    by_cases hxiC₂ : x i ∈ C₂.support
    · have hfD₁ := mem_anchoredFundCircuit_update_swap hME hx hg hx₁ hg₁
        hxiC₂ (notMem_of_subset_insert_update hx.1 hf hg hD₁.2.1)
      have hgnotC₁ : g ∉ C₁.support := fun h ↦ (hC₁.2.1 h).elim (fun h' ↦ hfg h'.symm) hg
      obtain ⟨E₀, hE₀, hEsub, _, hE_not₁⟩ := circuit_elim_sign hC₁.1 hD₁.1
        (by simp [SignedSet.toSignFun_apply_of_mem_neg hC₁.2.2]) (toSignFun_ne_zero hfD₁)
        (circuit_ne_and_ne_neg_of_mem_notMem (SignedSet.neg_subset_support _ hD₁.2.2) hgnotC₁)
      have hEsub' := hEsub.trans (union_sdiff_update_subset_insert hx.1 hC₁.2.1 hD₁.2.1)
      have hEC₂ := isCircuit_eq_or_neg_anchoredFundCircuit hME hx hg hE₀ hEsub'
      have hExj := hE_not₁ (x j) ((support_eq_of_eq_or_eq_neg hEC₂).symm ▸
        mem_anchoredFundCircuit_of_update hME hx hx₂ (fun h ↦ hg ⟨j, h.symm⟩)) hnot
      have hEg := hE_not₁ g
        ((support_eq_of_eq_or_eq_neg hEC₂).symm ▸ SignedSet.neg_subset_support _ hC₂.2.2) hgnotC₁
      have heq := toSignFun_eq_of_eq_or_eq_neg_anchor hME hx hg hE₀ hEsub' (x j)
      rw [hEg, hExj, SignedSet.toSignFun_apply_of_mem_neg hD₁.2.2] at heq
      simp only [mul_neg, mul_one, neg_neg] at heq
      rw [show D₁.toSignFun f * (D₁.toSignFun f * D₁.toSignFun (x j)) =
          (D₁.toSignFun f * D₁.toSignFun f) * D₁.toSignFun (x j) by ac_rfl,
        signType_mul_self_of_ne_zero (toSignFun_ne_zero hfD₁), one_mul] at heq; exact heq.symm
    · have hC₂sub : C₂.support ⊆ insert g (Set.range x₁) := fun z hz ↦ by
        dsimp only [x₁]; rw [range_update_of_injective hx.1 i f]
        exact (hC₂.2.1 hz).elim (· ▸ Set.mem_insert _ _)
          fun hzx ↦ Set.mem_insert_of_mem _ (Or.inr ⟨hzx, fun h ↦ hxiC₂ (h ▸ hz)⟩)
      simpa [SignedSet.toSignFun_apply_of_mem_neg hC₂.2.2] using
        toSignFun_eq_of_eq_or_eq_neg_anchor hME hx₁ hg₁ hC₂.1 hC₂sub (x j)
  rw [stepSign_of_notMem M i hf, stepSign_of_notMem M j hg, stepSign_of_notMem M j hg₁,
    stepSign_of_notMem M i hf₂]
  simp only [Function.update_of_ne hij.symm, Function.update_of_ne hij]
  rw [hD₁_eq, hD₂_eq, mul_comm]

private lemma stepSign_square {E : Type*} {M : SignedMatroid E} (hME : M.E = Set.univ)
    {r : ℕ} {x : Fin r → E} (hx : IsBasisTuple M x) {i j : Fin r}
    (hij : i ≠ j) {f g : E} (hf : f ∉ Set.range x) (hg : g ∉ Set.range x) (hfg : f ≠ g)
    (hx₁ : IsBasisTuple M (Function.update x i f)) (hx₂ : IsBasisTuple M (Function.update x j g))
    (hx₁₂ : IsBasisTuple M (Function.update (Function.update x i f) j g)) :
    stepSign M x i f * stepSign M (Function.update x i f) j g =
      stepSign M x j g * stepSign M (Function.update x j g) i f := by
  classical
  let x₁ := Function.update x i f; let x₂ := Function.update x j g
  let C₁ := M.anchoredFundCircuit f (Set.range x); let C₂ := M.anchoredFundCircuit g (Set.range x)
  by_cases hxj : x j ∈ C₁.support
  · by_cases hxi : x i ∈ C₂.support
    · have hf₂ := notMem_range_update_of_ne hx.1 j hfg hf
      have hg₁ := notMem_range_update_of_ne hx.1 i (Ne.symm hfg) hg
      let D₁ := M.anchoredFundCircuit g (Set.range x₁)
      let D₂ := M.anchoredFundCircuit f (Set.range x₂)
      have hC₁ := afc_spec hME hx hf; have hC₂ := afc_spec hME hx hg
      have hD₁ := afc_spec hME hx₁ hg₁; have hD₂ := afc_spec hME hx₂ hf₂
      have hx₁₂' : IsBasisTuple M (Function.update x₂ i f) := by
        simpa [x₁, x₂, Function.update_comm hij] using hx₁₂
      have hxj₂ := mem_anchoredFundCircuit_of_update hME hx hx₂ (fun h ↦ hg ⟨j, h.symm⟩)
      have hxjD₁ := mem_anchoredFundCircuit_update_of_ne hME hij.symm hg hx₁ hx₁₂
      have hxiD₂ := mem_anchoredFundCircuit_update_of_ne hME hij hf hx₂ hx₁₂'
      have hgD₂ := mem_anchoredFundCircuit_update_swap hME hx hf hx₂ hf₂
        hxj (notMem_of_subset_insert_update hx.1 hg hf hD₂.2.1)
      have hfnot₂ : f ∉ C₂.support := fun h ↦ (hC₂.2.1 h).elim hfg hf
      have hgnot₁ : g ∉ C₁.support := fun h ↦ (hC₁.2.1 h).elim (fun h' ↦ hfg h'.symm) hg
      have hxinD₁ := notMem_of_subset_insert_update hx.1 hf hg hD₁.2.1
      obtain ⟨B, hB, hBsub, hB_not₂, hB_not₁⟩ := circuit_elim_sign hC₁.1 hC₂.1
        (toSignFun_ne_zero hxj) (toSignFun_ne_zero hxj₂)
        (circuit_ne_and_ne_neg_of_mem_notMem (SignedSet.neg_subset_support _ hC₂.2.2) hgnot₁)
      have hBsub' := (Set.union_comm C₁.support C₂.support ▸ hBsub).trans
        (union_sdiff_subset_insert_update hx.1 hC₂.2.1 hC₁.2.1)
      have hBD₂ := isCircuit_eq_or_neg_anchoredFundCircuit hME hx₂ hf₂ hB hBsub'
      have hBf := hB_not₂ f
        ((support_eq_of_eq_or_eq_neg hBD₂).symm ▸ SignedSet.neg_subset_support _ hD₂.2.2) hfnot₂
      have hBg := hB_not₁ g ((support_eq_of_eq_or_eq_neg hBD₂).symm ▸ hgD₂) hgnot₁
      have hD₂g := toSignFun_eq_of_eq_or_eq_neg_anchor hME hx₂ hf₂ hB hBsub' g
      rw [hBf, hBg, SignedSet.toSignFun_apply_of_mem_neg hC₁.2.2,
        SignedSet.toSignFun_apply_of_mem_neg hC₂.2.2] at hD₂g
      simp only [neg_mul, mul_neg, mul_one, neg_neg] at hD₂g
      obtain ⟨E', hE', hE'sub, hE'_not₂, hE'_not₁⟩ := circuit_elim_sign hC₁.1 hD₁.1
        (toSignFun_ne_zero hxj) (toSignFun_ne_zero hxjD₁)
        (circuit_ne_and_ne_neg_of_mem_notMem (SignedSet.neg_subset_support _ hD₁.2.2) hgnot₁)
      have hE'sub' := hE'sub.trans (union_sdiff_update_subset_insert_update hx.1 hC₁.2.1 hD₁.2.1)
      have hE'D₂ := isCircuit_eq_or_neg_anchoredFundCircuit hME hx₂ hf₂ hE' hE'sub'
      have hE'i := hE'_not₂ (x i) ((support_eq_of_eq_or_eq_neg hE'D₂).symm ▸ hxiD₂) hxinD₁
      have hE'g := hE'_not₁ g ((support_eq_of_eq_or_eq_neg hE'D₂).symm ▸ hgD₂) hgnot₁
      have hm₂ := mul_eq_of_eq_or_eq_neg hE'D₂ (x i) g
      rw [hE'i, hE'g, SignedSet.toSignFun_apply_of_mem_neg hD₁.2.2, hD₂g] at hm₂
      rw [stepSign_of_notMem M i hf, stepSign_of_notMem M j hg, stepSign_of_notMem M j hg₁,
        stepSign_of_notMem M i hf₂]
      simp only [Function.update_of_ne hij.symm, Function.update_of_ne hij]
      simp only [mul_neg, mul_one, neg_neg] at hm₂
      have hmul := congrArg (C₁.toSignFun (x j) * ·) hm₂
      rwa [show ∀ a b c : SignType, a * (a * b * c) = (a * a) * (b * c) from fun _ _ _ ↦ by ac_rfl,
        show ∀ a b c : SignType, a * (b * (a * c)) = (a * a) * (c * b) from fun _ _ _ ↦ by ac_rfl,
        signType_mul_self_of_ne_zero (toSignFun_ne_zero hxj), one_mul, one_mul] at hmul
    · exact (stepSign_square_of_notMem hME hx hij.symm hg hf hfg.symm hx₂ hx₁
        (by simpa [Function.update_comm hij] using hx₁₂) hxi).symm
  · exact stepSign_square_of_notMem hME hx hij hf hg hfg hx₁ hx₂ hx₁₂ hxj

private lemma stepSign_update_inv {E : Type*} {M : SignedMatroid E} (hME : M.E = Set.univ)
    {r : ℕ} {x : Fin r → E} (hx : IsBasisTuple M x) {i p : Fin r}
    (hip : i ≠ p) {f : E} (hf : f ∉ Set.range x)
    (hx₁ : IsBasisTuple M (Function.update x i f)) :
    stepSign M (Function.update x i f) p (x i) = -(stepSign M x i f * stepSign M x p f) := by
  classical
  let K₂ := M.anchoredFundCircuit (x i) (Set.range (Function.update x i f))
  have hK₂ := afc_spec hME hx₁ (notMem_range_update_self hx.1 (fun h ↦ hf ⟨i, h.symm⟩))
  have hK₂K₁ := isCircuit_eq_or_neg_anchoredFundCircuit hME hx hf hK₂.1
    (hK₂.2.1.trans (insert_self_range_update_subset hx.1 i f))
  have hm := mul_eq_of_eq_or_eq_neg hK₂K₁ (x p) (x i)
  rw [SignedSet.toSignFun_apply_of_mem_neg hK₂.2.2] at hm
  have hp_eq : Function.update x i f p = x p := Function.update_of_ne hip.symm f x
  have hne : x i ≠ Function.update x i f p := by rw [hp_eq]; exact fun h ↦ hip (hx.1 h)
  rw [stepSign_of_ne M hne, hp_eq, stepSign_of_notMem M i hf, stepSign_of_notMem M p hf]
  simpa [mul_neg, mul_comm] using congrArg Neg.neg hm

private noncomputable def diffCard {E : Type*} {r : ℕ} (x y : Fin r → E) : ℕ :=
  (Set.range x \ Set.range y).ncard

private lemma diffCard_comp_perm {E : Type*} {r : ℕ} (x y : Fin r → E) (σ : Equiv.Perm (Fin r)) :
    diffCard (x ∘ σ) y = diffCard x y := by
  simp [diffCard, Set.range_comp, σ.surjective.range_eq, Set.image_univ]

private lemma diffCard_update_dec {E : Type*} {r : ℕ} {x y : Fin r → E}
    (hx : Function.Injective x) {i : Fin r} (hxi : x i ∉ Set.range y) {f : E}
    (hf : f ∈ Set.range y) : diffCard (Function.update x i f) y + 1 = diffCard x y := by
  classical
  have heq :
      Set.range (Function.update x i f) \ Set.range y = (Set.range x \ Set.range y) \ {x i} := by
    rw [range_update_of_injective hx i f]; ext z
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, hzy⟩ ↦ have h' := hz.resolve_left (fun h ↦ hzy (h ▸ hf)); ⟨⟨h'.1, hzy⟩, h'.2⟩,
      fun ⟨⟨hzx, hzy⟩, hne⟩ ↦ ⟨Or.inr ⟨hzx, hne⟩, hzy⟩⟩
  simpa only [diffCard, heq] using
    Set.ncard_sdiff_singleton_add_one (s := Set.range x \ Set.range y) ⟨⟨i, rfl⟩, hxi⟩
      (Set.toFinite _)

private lemma diffCard_update_eq_in {E : Type*} {r : ℕ} {x y : Fin r → E}
    (hx : Function.Injective x) {i : Fin r} (hxi : x i ∈ Set.range y) {f : E}
    (hf : f ∈ Set.range y) : diffCard (Function.update x i f) y = diffCard x y := by
  classical
  have heq : Set.range (Function.update x i f) \ Set.range y = Set.range x \ Set.range y := by
    rw [range_update_of_injective hx i f]; ext z
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, hzy⟩ ↦ ⟨(hz.resolve_left (fun h ↦ hzy (h ▸ hf))).1, hzy⟩,
      fun ⟨hzx, hzy⟩ ↦ ⟨Or.inr ⟨hzx, fun h ↦ hzy (h ▸ hxi)⟩, hzy⟩⟩
  simp only [diffCard, heq]

private lemma diffCard_update_eq_out {E : Type*} {r : ℕ} {x y : Fin r → E}
    (hx : Function.Injective x) {i : Fin r} (hxi : x i ∉ Set.range y) {f : E}
    (hf : f ∉ Set.range y) (hfx : f ∉ Set.range x) :
    diffCard (Function.update x i f) y = diffCard x y := by
  classical
  have heq : Set.range (Function.update x i f) \ Set.range y =
      insert f ((Set.range x \ Set.range y) \ {x i}) := by
    rw [range_update_of_injective hx i f]; ext z
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, hzy⟩ ↦ hz.elim Or.inl fun ⟨hzx, hne⟩ ↦ Or.inr ⟨⟨hzx, hzy⟩, hne⟩,
      fun hz ↦ hz.elim (fun h ↦ ⟨Or.inl h, h ▸ hf⟩)
        fun ⟨⟨hzx, hzy⟩, hne⟩ ↦ ⟨Or.inr ⟨hzx, hne⟩, hzy⟩⟩
  have hsub := Set.ncard_sdiff_singleton_add_one (s := Set.range x \ Set.range y)
    ⟨⟨i, rfl⟩, hxi⟩ (Set.toFinite _)
  have hins := Set.ncard_insert_of_notMem (fun h : f ∈ (Set.range x \ Set.range y) \ {x i} ↦
    hfx h.1.1) (Set.toFinite _)
  simp only [diffCard, heq]; omega

private lemma diffCard_update_inc {E : Type*} {r : ℕ} {a y : Fin r → E}
    (ha : Function.Injective a) {i : Fin r} (hai : a i ∈ Set.range y) {f : E}
    (hfnot : f ∉ Set.range a) (hfny : f ∉ Set.range y) :
    diffCard a y + 1 = diffCard (Function.update a i f) y := by
  have h1 := diffCard_update_dec (injective_update_of_notMem_range ha i hfnot)
    (i := i) (f := a i) (by simpa using hfny) hai
  rwa [update_update_self_eq] at h1

private lemma exists_sdiff_basis_step {E : Type*} {M : SignedMatroid E} {r : ℕ}
    {x y : Fin r → E} (hx : IsBasisTuple M x) (hy : IsBasisTuple M y) {n : ℕ}
    (hcard : diffCard x y = n + 1) :
    ∃ (l k : Fin r), x l ∈ Set.range x \ Set.range y ∧ y k ∈ Set.range y \ Set.range x ∧
      IsBasisTuple M (Function.update x l (y k)) := by
  obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < diffCard x y by omega)
  obtain ⟨l, rfl⟩ := hu.1; obtain ⟨k, hk, hupd⟩ := exists_basis_exchange_step hx hy hu
  exact ⟨l, k, hu, hk, hupd⟩

private lemma range_eq_of_isBasisTuple_sdiff_empty {E : Type*} {M : SignedMatroid E} {r : ℕ}
    {x y : Fin r → E} (hx : IsBasisTuple M x) (hy : IsBasisTuple M y)
    (hcard : diffCard x y = 0) : Set.range x = Set.range y :=
  hx.2.eq_of_subset_indep hy.2.indep
    (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp hcard))

private noncomputable def relSignAux {E : Type*} (M : SignedMatroid E) :
    ∀ {r : ℕ}, ℕ → (Fin r → E) → (Fin r → E) → SignType
  | _, 0, x, y => by
    classical exact if h : IsBasisTuple M x ∧ IsBasisTuple M y ∧ Set.range x = Set.range y then
      SignType.sign (Equiv.Perm.sign
        (exists_perm_eq_comp_of_range_eq h.1.1 h.2.1.1 h.2.2).choose : ℤ)
    else 0
  | _, n + 1, x, y => by
    classical exact if h : IsBasisTuple M x ∧ IsBasisTuple M y ∧ diffCard x y = n + 1 then
      let ex := exists_sdiff_basis_step h.1 h.2.1 h.2.2
      stepSign M x ex.choose (y ex.choose_spec.choose) *
        relSignAux M n (Function.update x ex.choose (y ex.choose_spec.choose)) y
    else 0

private noncomputable def relSign {E : Type*} (M : SignedMatroid E) {r : ℕ}
    (x y : Fin r → E) : SignType := relSignAux M (diffCard x y) x y

private lemma relSign_eq_zero_of_not {E : Type*} {M : SignedMatroid E} {r : ℕ}
    {x y : Fin r → E} (hx : ¬ IsBasisTuple M x) : relSign M x y = 0 := by
  dsimp only [relSign]
  cases diffCard x y <;> (rw [relSignAux]; split_ifs with h; exact (hx h.1).elim; rfl)

private lemma relSignAux_zero_eq {E : Type*} {M : SignedMatroid E} {r : ℕ} {x y : Fin r → E}
    (hx : IsBasisTuple M x) (hy : IsBasisTuple M y) {σ : Equiv.Perm (Fin r)} (hσ : y = x ∘ σ) :
    relSignAux M 0 x y = SignType.sign (Equiv.Perm.sign σ : ℤ) := by
  classical
  have hrange : Set.range x = Set.range y := by
    rw [hσ, Set.range_comp, σ.surjective.range_eq, Set.image_univ]
  rw [relSignAux]; split_ifs with h
  · have hspec := (exists_perm_eq_comp_of_range_eq h.1.1 h.2.1.1 h.2.2).choose_spec
    rw [Equiv.ext fun i ↦ hx.1 ((congr_fun hspec i).symm.trans (congr_fun hσ i))]
  · exact (h ⟨hx, hy, hrange⟩).elim

private lemma relSignAux_ne_zero {E : Type*} {M : SignedMatroid E} (hME : M.E = Set.univ)
    {r : ℕ} {y : Fin r → E} (hy : IsBasisTuple M y) :
    ∀ n (x : Fin r → E), IsBasisTuple M x → diffCard x y = n → relSignAux M n x y ≠ 0 := fun n ↦ by
  induction n with
  | zero =>
    intro x hx hcard
    obtain ⟨σ, hσ⟩ := exists_perm_eq_comp_of_range_eq hx.1 hy.1
      (range_eq_of_isBasisTuple_sdiff_empty hx hy hcard)
    rw [relSignAux_zero_eq hx hy hσ]; exact signType_perm_sign_ne_zero σ
  | succ m ih =>
    intro x hx hcard; classical
    rw [relSignAux]; split_ifs with h
    · set ex := exists_sdiff_basis_step h.1 h.2.1 h.2.2
      obtain ⟨hl, _, hupd⟩ := ex.choose_spec.choose_spec
      have hcard' : diffCard (Function.update x ex.choose (y ex.choose_spec.choose)) y = m := by
        have := diffCard_update_dec hx.1 hl.2 ⟨ex.choose_spec.choose, rfl⟩; omega
      exact mul_ne_zero ((stepSign_ne_zero_iff hME hx _ _).mpr hupd) (ih _ hupd hcard')
    · exact (h ⟨hx, hy, hcard⟩).elim

private lemma relSign_ne_zero {E : Type*} {M : SignedMatroid E} (hME : M.E = Set.univ)
    {r : ℕ} {y x : Fin r → E} (hy : IsBasisTuple M y) (hx : IsBasisTuple M x) :
    relSign M x y ≠ 0 := relSignAux_ne_zero hME hy _ x hx rfl

private lemma relSignAux_inv {E : Type*} {M : SignedMatroid E}
    (hME : M.E = Set.univ) {r : ℕ} (y : Fin r → E) (hy : IsBasisTuple M y) : ∀ n : ℕ,
    (∀ a : Fin r → E, IsBasisTuple M a → diffCard a y ≤ n → ∀ σ : Equiv.Perm (Fin r),
      relSign M (a ∘ σ) y = SignType.sign (Equiv.Perm.sign σ : ℤ) * relSign M a y) ∧
    (∀ a : Fin r → E, IsBasisTuple M a → diffCard a y ≤ n → ∀ (i : Fin r) (f : E),
      IsBasisTuple M (Function.update a i f) → diffCard (Function.update a i f) y ≤ n →
      stepSign M a i f * relSign M (Function.update a i f) y = relSign M a y) := fun n ↦ by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hP2_dec : ∀ (a : Fin r → E), IsBasisTuple M a → diffCard a y = n →
        ∀ (i k : Fin r), a i ∈ Set.range a \ Set.range y → y k ∈ Set.range y \ Set.range a →
        IsBasisTuple M (Function.update a i (y k)) →
        stepSign M a i (y k) * relSign M (Function.update a i (y k)) y = relSign M a y := by
      intro a ha hcard i k hai hyk ha_upd
      rcases n with _ | m
      · exact absurd hcard (ne_of_gt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨a i, hai⟩))
      · have hdec : diffCard (Function.update a i (y k)) y = m := by
          have := diffCard_update_dec ha.1 hai.2 ⟨k, rfl⟩; omega
        let ex := exists_sdiff_basis_step ha hy hcard
        let l := ex.choose; let k₀ := ex.choose_spec.choose
        have hspec : a l ∈ Set.range a \ Set.range y ∧ y k₀ ∈ Set.range y \ Set.range a ∧
            IsBasisTuple M (Function.update a l (y k₀)) := ex.choose_spec.choose_spec
        obtain ⟨hl, hk₀, hv⟩ := hspec
        let u := Function.update a i (y k); let v := Function.update a l (y k₀)
        have hdec_v : diffCard v y = m := by
          dsimp only [v]; have := diffCard_update_dec ha.1 hl.2 ⟨k₀, rfl⟩; omega
        rw [show relSign M a y = stepSign M a l (y k₀) * relSign M v y by
          rw [relSign, hcard, relSignAux]; split_ifs with h
          exacts [congrArg (stepSign M a l (y k₀) * ·) (by rw [relSign, hdec_v]),
            (h ⟨ha, hy, hcard⟩).elim]]
        have hsubA : ∀ {i₁ i₂ k₁ : Fin r} {u₁ u₂ : Fin r → E}, i₁ ≠ i₂ → a i₁ ∉ Set.range y →
            a i₂ ∉ Set.range y → y k₁ ∉ Set.range a → u₁ = Function.update a i₁ (y k₁) →
            u₂ = Function.update a i₂ (y k₁) → IsBasisTuple M u₁ → IsBasisTuple M u₂ →
            diffCard u₁ y = m → diffCard u₂ y = m → 1 ≤ m →
            stepSign M a i₁ (y k₁) * relSign M u₁ y = stepSign M a i₂ (y k₁) * relSign M u₂ y := by
          intro i₁ i₂ k₁ u₁ u₂ hi₁₂ hai₁ hai₂ hyk₁ hu₁eq hu₂eq hu₁ hu₂ hmu₁ hmu₂ hm1
          have hu₁i₂ : u₁ i₂ ∈ Set.range u₁ \ Set.range y :=
            ⟨Set.mem_range_self i₂, by rw [hu₁eq, Function.update_of_ne hi₁₂.symm]; exact hai₂⟩
          obtain ⟨k', hk', hw₁⟩ := exists_basis_exchange_step hu₁ hy hu₁i₂
          have hyk'_not : y k' ∉ Set.range a := fun ⟨t, ht⟩ ↦ by
            by_cases hti₁ : t = i₁
            · subst hti₁; exact hai₁ (ht ▸ Set.mem_range_self k')
            · exact hk'.2 (hu₁eq ▸ ⟨t, by rw [Function.update_of_ne hti₁, ht]⟩)
          have hk'k₁ : y k₁ ≠ y k' := fun h ↦ hk'.2 (hu₁eq ▸ h ▸ ⟨i₁, Function.update_self _ _ _⟩)
          have hw₂_eq : Function.update u₂ i₁ (y k') =
              Function.update u₁ i₂ (y k') ∘ Equiv.swap i₁ i₂ := by
            rw [hu₁eq, hu₂eq]; exact update_update_swap_eq a hi₁₂ (y k₁) (y k')
          have hw₂ : IsBasisTuple M (Function.update u₂ i₁ (y k')) := by
            rw [hw₂_eq, isBasisTuple_comp_perm]; exact hw₁
          have hdw₁ : diffCard (Function.update u₁ i₂ (y k')) y + 1 = m :=
            hmu₁ ▸ diffCard_update_dec hu₁.1 hu₁i₂.2 ⟨k', rfl⟩
          have hdw₂ : diffCard (Function.update u₂ i₁ (y k')) y + 1 = m := by
            rw [hw₂_eq, diffCard_comp_perm]; exact hdw₁
          have hrel₁ := (ih m (by omega)).2 u₁ hu₁ (by omega) i₂ (y k') hw₁ (by omega)
          have hrel₂ := (ih m (by omega)).2 u₂ hu₂ (by omega) i₁ (y k') hw₂ (by omega)
          have hperm :=
            (ih m (by omega)).1 (Function.update u₁ i₂ (y k')) hw₁ (by omega) (Equiv.swap i₁ i₂)
          rw [← hw₂_eq, Equiv.Perm.sign_swap hi₁₂,
            show SignType.sign ((-1 : ℤˣ) : ℤ) = -1 from rfl] at hperm
          have hsq := stepSign_square_same_elem hME ha hi₁₂ hyk₁ hyk'_not hk'k₁
            (hu₁eq ▸ hu₁) (hu₂eq ▸ hu₂) (by rw [← hu₁eq]; exact hw₁)
          rw [← hu₁eq, ← hu₂eq] at hsq
          rw [← hrel₁, ← hrel₂, hperm, ← mul_assoc, hsq]; simp only [neg_mul, mul_neg, one_mul]
          ac_rfl
        rcases eq_or_ne m 0 with rfl | hm0
        · have hs1 : (Set.range a \ Set.range y).encard = 1 :=
            (Set.toFinite _).cast_ncard_eq.symm.trans (congrArg Nat.cast hcard)
          have hs2 : (Set.range y \ Set.range a).encard = 1 :=
            (M.toMatroid.isBase_exchange.encard_sdiff_eq ha.2 hy.2).symm.trans hs1
          obtain ⟨z, hz⟩ := Set.encard_eq_one.mp hs1; obtain ⟨w, hw⟩ := Set.encard_eq_one.mp hs2
          obtain rfl : i = l := ha.1 ((Set.mem_singleton_iff.mp (hz ▸ hai)).trans
            (Set.mem_singleton_iff.mp (hz ▸ hl)).symm)
          obtain rfl : k = k₀ := hy.1 ((Set.mem_singleton_iff.mp (hw ▸ hyk)).trans
            (Set.mem_singleton_iff.mp (hw ▸ hk₀)).symm)
          rfl
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          by_cases hil : i = l
          · subst hil; by_cases hkk₀ : k = k₀
            · subst hkk₀; rfl
            · have huv : u = Function.update v l (y k) := by simp [u, v, Function.update_idem]
              have hrel := (ih m (by omega)).2 v hv (by omega) l (y k) (huv ▸ ha_upd)
                (by rw [← huv]; dsimp only [u]; omega)
              rw [← huv] at hrel; rw [← hrel, ← mul_assoc, stepSign_same_idx hME ha l hv ha_upd]
          · by_cases hkk₀ : k = k₀
            · subst hkk₀; exact hsubA hil hai.2 hl.2 hyk.2 rfl rfl ha_upd hv hdec hdec_v hm1
            · by_cases hw : IsBasisTuple M (Function.update u l (y k₀))
              · have hw' : Function.update v i (y k) = Function.update u l (y k₀) := by
                  simp [u, v, Function.update_comm hil]
                have hdw : diffCard (Function.update u l (y k₀)) y + 1 = m := hdec ▸
                  diffCard_update_dec ha_upd.1
                    (by simpa [u, Function.update_of_ne (Ne.symm hil)] using hl.2) ⟨k₀, rfl⟩
                have hrel₁ := (ih m (by omega)).2 u ha_upd (by dsimp only [u]; omega)
                  l (y k₀) hw (by omega)
                have hrel₂ := (ih m (by omega)).2 v hv (by omega) i (y k) (hw' ▸ hw)
                  (by rw [hw']; omega)
                rw [hw'] at hrel₂; rw [← hrel₁, ← hrel₂, ← mul_assoc, ← mul_assoc,
                  stepSign_square hME ha hil hyk.2 hk₀.2 (fun h ↦ hkk₀ (hy.1 h)) ha_upd hv hw]
              · have hz : IsBasisTuple M (Function.update a l (y k)) := stepSign_square_of_zero
                  hME ha hil hyk.2 hk₀.2 (fun h ↦ hkk₀ (hy.1 h)) ha_upd hv hw
                have hdz : diffCard (Function.update a l (y k)) y = m := by
                  have := diffCard_update_dec ha.1 hl.2 ⟨k, rfl⟩; omega
                have hA := hsubA hil hai.2 hl.2 hyk.2 rfl rfl ha_upd hz hdec hdz hm1
                have hvz : Function.update a l (y k₀) =
                    Function.update (Function.update a l (y k)) l (y k₀) :=
                  (Function.update_idem _ _ _).symm
                have hrel := (ih m (by omega)).2 (Function.update a l (y k)) hz (by omega) l
                  (y k₀) (hvz ▸ hv) (by rw [← hvz]; dsimp only [v] at hdec_v; omega)
                rw [← hvz] at hrel
                rw [hA, ← hrel, ← mul_assoc, stepSign_same_idx hME ha l hz (hvz ▸ hv)]
    have hP1 : ∀ (a : Fin r → E), IsBasisTuple M a → diffCard a y = n →
        ∀ (σ : Equiv.Perm (Fin r)),
          relSign M (a ∘ σ) y = SignType.sign (Equiv.Perm.sign σ : ℤ) * relSign M a y := by
      intro a ha hcard σ
      have hcard' : diffCard (a ∘ σ) y = n := (diffCard_comp_perm a y σ).trans hcard
      rcases n with _ | m
      · obtain ⟨τ, hτ⟩ := exists_perm_eq_comp_of_range_eq ha.1 hy.1
          (range_eq_of_isBasisTuple_sdiff_empty ha hy hcard)
        have hτ' : y = (a ∘ σ) ∘ (σ⁻¹ * τ) := by ext i; simp [hτ, Function.comp_apply]
        simp only [relSign, hcard', hcard]
        rw [relSignAux_zero_eq ha hy hτ, relSignAux_zero_eq ((isBasisTuple_comp_perm σ).mpr ha)
          hy hτ', Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, sign_mul]
      · let ex := exists_sdiff_basis_step ha hy hcard
        let l := ex.choose; let k := ex.choose_spec.choose
        have hspec : a l ∈ Set.range a \ Set.range y ∧ y k ∈ Set.range y \ Set.range a ∧
            IsBasisTuple M (Function.update a l (y k)) := ex.choose_spec.choose_spec
        obtain ⟨hl, hk, hu⟩ := hspec
        have hperm_step :
            Function.update (a ∘ σ) (σ⁻¹ l) (y k) = Function.update a l (y k) ∘ σ := by
          ext j; by_cases hj : j = σ⁻¹ l
          · subst hj; simp
          · simp only [Function.comp_apply]
            rw [Function.update_of_ne hj,
              Function.update_of_ne fun h ↦ hj (σ.injective (by simpa using h))]; rfl
        have hdec : diffCard (Function.update a l (y k)) y = m := by
          have := diffCard_update_dec ha.1 hl.2 ⟨k, rfl⟩; omega
        have hσdec := hP2_dec (a ∘ σ) ((isBasisTuple_comp_perm σ).mpr ha) hcard' (σ⁻¹ l) k
          (by simpa [Set.range_comp, σ.surjective.range_eq] using hl)
          (by simpa [Set.range_comp, σ.surjective.range_eq] using hk)
          (by rw [hperm_step, isBasisTuple_comp_perm]; exact hu)
        have hIH := (ih m (Nat.lt_succ_self m)).1 (Function.update a l (y k)) hu (by omega) σ
        have hrhs : relSign M a y =
            stepSign M a l (y k) * relSign M (Function.update a l (y k)) y := by
          rw [relSign, hcard, relSignAux]; split_ifs with h
          exacts [congrArg (stepSign M a l (y k) * ·) (by rw [relSign, hdec]),
            (h ⟨ha, hy, hcard⟩).elim]
        rw [← hσdec, hperm_step, hIH, stepSign_comp_perm,
          show σ (σ⁻¹ l) = l from σ.apply_symm_apply l, hrhs]; ac_rfl
    refine ⟨fun a ha hle σ ↦ (lt_or_eq_of_le hle).elim (fun hlt ↦ (ih _ hlt).1 a ha le_rfl σ)
        (fun heq ↦ hP1 a ha heq σ), fun a ha hle i f hb hleb ↦ ?_⟩
    by_cases hfa : f = a i
    · subst hfa; simp [stepSign]
    · have hfnot : f ∉ Set.range a := notMem_range_of_update_injective hb.1 hfa
      rcases lt_or_eq_of_le hle with hlt | hna <;> rcases lt_or_eq_of_le hleb with hltb | hnb
      · exact (ih (max (diffCard a y) (diffCard (Function.update a i f) y))
          (max_lt hlt hltb)).2 a ha (le_max_left _ _) i f hb (le_max_right _ _)
      · have ha_in : a i ∈ Set.range y := by_contra fun hai ↦ by
          by_cases hfy : f ∈ Set.range y <;> [have := diffCard_update_dec ha.1 hai hfy;
            have := diffCard_update_eq_out ha.1 hai hfy hfnot] <;> omega
        have hf_not_y : f ∉ Set.range y := fun hfy ↦ by
          rw [diffCard_update_eq_in ha.1 ha_in hfy] at hnb; omega
        obtain ⟨k₀, hk₀⟩ := ha_in
        have hP := hP2_dec (Function.update a i f) hb hnb i k₀
          ⟨Set.mem_range_self i, by simpa using hf_not_y⟩
          ⟨⟨k₀, rfl⟩, hk₀ ▸ notMem_range_update_self ha.1 hfa⟩
          (by rw [hk₀, update_update_self_eq]; exact ha)
        rw [hk₀, update_update_self_eq, stepSign_self_symm hME ha hb] at hP
        have hsq := signType_mul_self_of_ne_zero ((stepSign_ne_zero_iff hME ha i f).mpr hb)
        simpa [← mul_assoc, hsq] using congrArg (stepSign M a i f * ·) hP.symm
      · have hai : a i ∉ Set.range y := fun hai_in ↦ by
          by_cases hfy : f ∈ Set.range y <;> [rw [diffCard_update_eq_in ha.1 hai_in hfy] at hltb;
            have := diffCard_update_inc ha.1 hai_in hfnot hfy] <;> omega
        obtain ⟨k, hk⟩ : f ∈ Set.range y := by_contra fun hfny ↦ by
          rw [diffCard_update_eq_out ha.1 hai hfny hfnot] at hltb; omega
        simpa [hk] using hP2_dec a ha hna i k ⟨⟨i, rfl⟩, hai⟩ ⟨⟨k, rfl⟩, hk ▸ hfnot⟩ (hk ▸ hb)
      · by_cases hai : a i ∈ Set.range y
        · obtain ⟨k₀, hk₀⟩ := hai
          obtain ⟨k₁, hk₁⟩ : f ∈ Set.range y := by_contra fun hfny ↦ by
            have := diffCard_update_inc ha.1 ⟨k₀, hk₀⟩ hfnot hfny; omega
          have hcard_pos : 0 < diffCard a y := Nat.pos_of_ne_zero fun h0 ↦
            hfnot (range_eq_of_isBasisTuple_sdiff_empty ha hy h0 ▸ ⟨k₁, hk₁⟩)
          have hn_pos : 0 < n := hna ▸ hcard_pos
          obtain ⟨_, hp_mem⟩ := (Set.ncard_pos (Set.toFinite _)).mp hcard_pos
          obtain ⟨p, rfl⟩ := hp_mem.1
          have hip : i ≠ p := fun h ↦ hp_mem.2 (h ▸ ⟨k₀, hk₀⟩)
          obtain ⟨q, hq, ha'⟩ := exists_basis_exchange_step ha hy hp_mem
          have hPa' := hP2_dec a ha hna p q hp_mem hq ha'
          have h_of_hw : IsBasisTuple M (Function.update a p f) →
              stepSign M a i f * relSign M (Function.update a i f) y = relSign M a y := fun hw ↦ by
            have hPaw := hP2_dec a ha hna p k₁ hp_mem ⟨⟨k₁, rfl⟩, hk₁ ▸ hfnot⟩ (hk₁ ▸ hw)
            rw [hk₁] at hPaw
            have hbw_eq : Function.update (Function.update a i f) p (a i) =
                Function.update a p f ∘ Equiv.swap i p := update_swap_eq a hip f
            have hPbw := hP2_dec (Function.update a i f) hb hnb p k₀
              ⟨Set.mem_range_self p, by rw [Function.update_of_ne hip.symm]; exact hp_mem.2⟩
              ⟨⟨k₀, rfl⟩, hk₀ ▸ notMem_range_update_self ha.1 hfa⟩
              (hk₀ ▸ (hbw_eq ▸ (isBasisTuple_comp_perm (Equiv.swap i p)).mpr hw))
            rw [hk₀] at hPbw
            have hperm := (ih (n - 1) (by omega)).1 (Function.update a p f) hw
              (by have := diffCard_update_dec ha.1 hp_mem.2 ⟨k₁, hk₁⟩; omega) (Equiv.swap i p)
            rw [← hbw_eq, Equiv.Perm.sign_swap hip,
              show SignType.sign ((-1 : ℤˣ) : ℤ) = -1 from rfl] at hperm
            rw [← hPaw, ← hPbw, stepSign_update_inv hME ha hip hfnot hb, hperm]
            simp only [neg_mul, mul_neg, one_mul, neg_neg]
            rw [← mul_assoc, ← mul_assoc,
              signType_mul_self_of_ne_zero ((stepSign_ne_zero_iff hME ha i f).mpr hb), one_mul]
          by_cases hyqf : y q = f
          · exact h_of_hw (hyqf ▸ ha')
          · by_cases hb' : IsBasisTuple M (Function.update (Function.update a i f) p (y q))
            · have hPb' := hP2_dec (Function.update a i f) hb hnb p q
                ⟨Set.mem_range_self p, by rw [Function.update_of_ne hip.symm]; exact hp_mem.2⟩
                ⟨⟨q, rfl⟩, notMem_range_update_of_ne ha.1 i hyqf hq.2⟩ hb'
              have hcomm := Function.update_comm hip f (y q) a
              have hIH := (ih (n - 1) (by omega)).2 (Function.update a p (y q)) ha'
                (by have := diffCard_update_dec ha.1 hp_mem.2 ⟨q, rfl⟩; omega) i f (hcomm ▸ hb')
                (by
                  rw [← hcomm]
                  have := diffCard_update_dec hb.1
                    (by rw [Function.update_of_ne hip.symm]; exact hp_mem.2) ⟨q, rfl⟩
                  omega)
              rw [← hcomm] at hIH
              have hsq := stepSign_square hME ha hip hfnot hq.2 (Ne.symm hyqf) hb ha' hb'
              rw [← hPa', ← hPb', ← hIH, ← mul_assoc, hsq, mul_assoc]
            · exact h_of_hw (stepSign_square_of_zero hME ha hip hfnot hq.2 (Ne.symm hyqf) hb ha'
                (by simpa [Function.update_comm hip] using hb'))
        · have hfy : f ∉ Set.range y := fun hfy' ↦ by
            have := diffCard_update_dec ha.1 hai hfy'; omega
          obtain ⟨q, hq, ha'⟩ := exists_basis_exchange_step ha hy ⟨⟨i, rfl⟩, hai⟩
          have ha'_upd : Function.update (Function.update a i f) i (y q) =
              Function.update a i (y q) := by simp [Function.update_idem]
          have hPa' := hP2_dec a ha hna i q ⟨⟨i, rfl⟩, hai⟩ hq ha'
          have hPb' := hP2_dec (Function.update a i f) hb hnb i q
            ⟨Set.mem_range_self i, by simpa using hfy⟩
            ⟨⟨q, rfl⟩, notMem_range_update_of_ne ha.1 i (fun h ↦ hfy (h ▸ ⟨q, rfl⟩)) hq.2⟩
            (ha'_upd ▸ ha')
          rw [ha'_upd] at hPb'; rw [← hPa', ← hPb', ← mul_assoc, stepSign_same_idx hME ha i hb ha']

private lemma relSign_step_mul {E : Type*} {M : SignedMatroid E} (hME : M.E = Set.univ)
    {r : ℕ} {y x : Fin r → E} (hy : IsBasisTuple M y) (hx : IsBasisTuple M x) (i : Fin r) (f : E)
    (hx' : IsBasisTuple M (Function.update x i f)) :
    relSign M x y * relSign M (Function.update x i f) y = stepSign M x i f := by
  have hinv := (relSignAux_inv hME y hy _).2 x hx (le_max_left _ _) i f hx' (le_max_right _ _)
  rw [← hinv, mul_assoc, signType_mul_self_of_ne_zero (relSign_ne_zero hME hy hx'), mul_one]

private lemma chirotope_exchange_of_signedMatroid {E : Type*} {M : SignedMatroid E}
    (hME : M.E = Set.univ) {r : ℕ} {y x y₀ : Fin r → E} (hy : IsBasisTuple M y)
    (hx : IsBasisTuple M x) (hy₀ : IsBasisTuple M y₀) (i₀ : Fin r) :
    ∃ k : Fin r, 0 < relSign M x y * relSign M y₀ y *
        relSign M (Function.update x i₀ (y₀ k)) y *
        relSign M (Function.update y₀ k (x i₀)) y := by
  classical
  by_cases hin : x i₀ ∈ Set.range y₀
  · obtain ⟨k, hk⟩ := hin; refine ⟨k, ?_⟩
    rw [show Function.update x i₀ (y₀ k) = x by rw [hk, Function.update_eq_self],
      show Function.update y₀ k (x i₀) = y₀ by rw [← hk, Function.update_eq_self],
      show relSign M x y * relSign M y₀ y * relSign M x y * relSign M y₀ y =
        (relSign M x y * relSign M x y) * (relSign M y₀ y * relSign M y₀ y) by ac_rfl,
      signType_mul_self_of_ne_zero (relSign_ne_zero hME hy hx),
      signType_mul_self_of_ne_zero (relSign_ne_zero hME hy hy₀), one_mul]; decide
  · have hmem : ∀ {S₁ S₂ : SignedSet E} {u}, S₁.toSignFun u * S₂.toSignFun u ≠ 0 →
        u ∈ S₁.support ∧ u ∈ S₂.support := fun h ↦
      ⟨by rw [← SignedSet.support_toSignFun]; exact fun h0 ↦ h (by rw [h0, zero_mul]),
       by rw [← SignedSet.support_toSignFun]; exact fun h0 ↦ h (by rw [h0, mul_zero])⟩
    have hBd : M.dual.toMatroid.IsBase (Set.univ \ Set.range x) := by
      rw [M.dual_toMatroid]; have h1 := hx.2.compl_isBase_dual; rwa [M.toMatroid_ground, hME] at h1
    let D := M.dual.anchoredFundCircuit (x i₀) (Set.univ \ Set.range x)
    have hD := M.dual.anchoredFundCircuit_spec hBd
      ⟨M.dual_ground ▸ hME ▸ Set.mem_univ _, fun h ↦ h.2 ⟨i₀, rfl⟩⟩
    have hDcoc : M.IsCocircuit D := (M.dual_isCircuit_iff D).mp hD.1
    let C := M.anchoredFundCircuit (x i₀) (Set.range y₀)
    have hC := afc_spec hME hy₀ hin
    have horth := (M.isCocircuit_iff.mp hDcoc).2 C hC.1
    have hxi_prod : C.toSignFun (x i₀) * D.toSignFun (x i₀) = 1 := by
      rw [SignedSet.toSignFun_apply_of_mem_neg hC.2.2,
        SignedSet.toSignFun_apply_of_mem_neg hD.2.2]; decide
    rw [← SignedSet.ofSignFun_toSignFun C, ← SignedSet.isOrthogonalSign_def,
      SignedSet.isOrthogonalSign_iff_mul] at horth
    obtain ⟨e, he_mul⟩ := horth.mp ⟨x i₀, hxi_prod⟩
    have hex_ne : e ≠ x i₀ := fun h ↦ by rw [h, hxi_prod] at he_mul; cases he_mul
    obtain ⟨heC, heD_supp⟩ := @hmem C D e (by rw [he_mul]; decide)
    obtain ⟨k, rfl⟩ := (Set.mem_insert_iff.mp (hC.2.1 heC)).resolve_left hex_ne
    have he_not_x : y₀ k ∉ Set.range x :=
      ((Set.mem_insert_iff.mp (hD.2.1 heD_supp)).resolve_left hex_ne).2
    let Cz := M.anchoredFundCircuit (y₀ k) (Set.range x)
    have hCz := afc_spec hME hx he_not_x
    have horthz := (M.isCocircuit_iff.mp hDcoc).2 Cz hCz.1
    have hz_prod : Cz.toSignFun (y₀ k) * D.toSignFun (y₀ k) ≠ 0 := by
      rw [SignedSet.toSignFun_apply_of_mem_neg hCz.2.2]
      exact mul_ne_zero (by decide) (toSignFun_ne_zero heD_supp)
    obtain ⟨w, hw⟩ :
        ∃ w, Cz.toSignFun w * D.toSignFun w = -(Cz.toSignFun (y₀ k) * D.toSignFun (y₀ k)) := by
      rw [← SignedSet.ofSignFun_toSignFun Cz, ← SignedSet.isOrthogonalSign_def,
        SignedSet.isOrthogonalSign_iff_mul] at horthz
      rcases SignType.trichotomy (Cz.toSignFun (y₀ k) * D.toSignFun (y₀ k)) with hm | hm | hm
      · exact (horthz.mpr ⟨y₀ k, hm⟩).imp fun w hw ↦ by rw [hw, hm]; rfl
      · exact (hz_prod hm).elim
      · exact (horthz.mp ⟨y₀ k, hm⟩).imp fun w hw ↦ by rw [hw, hm]
    obtain ⟨hwCz, hwD⟩ := @hmem Cz D w (by rw [hw]; exact mt SignType.neg_eq_zero_iff.mp hz_prod)
    have hw_ne_yk : w ≠ y₀ k := fun h ↦ by rw [h, SignType.self_eq_neg_iff] at hw; exact hz_prod hw
    obtain rfl : w = x i₀ := (Set.mem_insert_iff.mp (hD.2.1 hwD)).elim id
      fun h ↦ absurd ((Set.mem_insert_iff.mp (hCz.2.1 hwCz)).resolve_left hw_ne_yk) h.2
    have hx_upd := (isBasisTuple_update_iff hME hx i₀ (y₀ k)).mpr (Or.inr ⟨he_not_x, hwCz⟩)
    have hy_upd := (isBasisTuple_update_iff hME hy₀ k (x i₀)).mpr (Or.inr ⟨hin, heC⟩)
    rw [SignedSet.toSignFun_apply_of_mem_neg hD.2.2,
      SignedSet.toSignFun_apply_of_mem_neg hCz.2.2] at hw
    have hD_yk : stepSign M x i₀ (y₀ k) = -D.toSignFun (y₀ k) := by
      rw [stepSign_of_notMem M i₀ he_not_x]
      simpa [mul_neg, mul_one, neg_neg] using congrArg Neg.neg hw
    have hsteps : stepSign M x i₀ (y₀ k) * stepSign M y₀ k (x i₀) = 1 := by
      rw [stepSign_of_ne M hex_ne.symm, hD_yk, neg_mul, mul_comm (D.toSignFun (y₀ k)), he_mul]
      decide
    refine ⟨k, ?_⟩
    rw [show relSign M x y * relSign M y₀ y *
        relSign M (Function.update x i₀ (y₀ k)) y * relSign M (Function.update y₀ k (x i₀)) y =
      (relSign M x y * relSign M (Function.update x i₀ (y₀ k)) y) *
        (relSign M y₀ y * relSign M (Function.update y₀ k (x i₀)) y) by ac_rfl,
      relSign_step_mul hME hy hx i₀ (y₀ k) hx_upd,
      relSign_step_mul hME hy hy₀ k (x i₀) hy_upd, hsteps]; decide

private noncomputable def chirotopeOfBasisTuple {E : Type*} [Fintype E] [DecidableEq E]
    (M : SignedMatroid E) (hME : M.E = Set.univ) {r : ℕ} (y : Fin r → E)
    (hy : IsBasisTuple M y) : Chirotope E r :=
  let halt : ∀ (σ : Equiv.Perm (Fin r)) (x : Fin r → E),
      relSign M (x ∘ σ) y = SignType.sign (Equiv.Perm.sign σ : ℤ) * relSign M x y := fun σ x ↦ by
    by_cases hx : IsBasisTuple M x
    · exact (relSignAux_inv hME y hy _).1 x hx le_rfl σ
    · rw [relSign_eq_zero_of_not hx,
        relSign_eq_zero_of_not (mt (isBasisTuple_comp_perm σ).mp hx), mul_zero]
  let hex : ∀ (x y₀ : Fin r → E) (i₀ : Fin r), relSign M x y * relSign M y₀ y ≠ 0 → ∃ k : Fin r,
      0 < relSign M x y * relSign M y₀ y * relSign M (Function.update x i₀ (y₀ k)) y *
        relSign M (Function.update y₀ k (x i₀)) y := fun x y₀ i₀ hxy ↦
    have hnz : ∀ z, relSign M z y ≠ 0 → IsBasisTuple M z :=
      fun z hz ↦ by_contra fun hn ↦ hz (relSign_eq_zero_of_not hn)
    chirotope_exchange_of_signedMatroid hME hy
      (hnz x (left_ne_zero_of_mul hxy)) (hnz y₀ (right_ne_zero_of_mul hxy)) i₀
  { toFun := fun x ↦ relSign M x y
    not_all_zero := ⟨y, relSign_ne_zero hME hy hy⟩
    alternating := halt
    grassmannPlucker_exchange := hex
    grassmannPlucker := fun hr a b c d γ h1 h2 ↦
      grassmannPlucker_of_exchange (fun x ↦ relSign M x y)
        halt (fun x hx ↦ relSign_eq_zero_of_not fun h ↦ hx h.1) hex hr a b c d γ h1 h2 }

private lemma chirotopeOfBasisTuple_toSignedMatroid {E : Type*} [Fintype E] [DecidableEq E]
    (M : SignedMatroid E) (hME : M.E = Set.univ) {r : ℕ} (hrank : M.toMatroid.rank = r)
    (y : Fin r → E) (hy : IsBasisTuple M y) :
    (chirotopeOfBasisTuple M hME y hy).toSignedMatroid = M := by
  classical
  set χ := chirotopeOfBasisTuple M hME y hy
  have hχ_nz : ∀ x : Fin r → E, χ x ≠ 0 ↔ IsBasisTuple M x :=
    fun x ↦ ⟨fun h ↦ by_contra fun hn ↦ h (relSign_eq_zero_of_not hn), relSign_ne_zero hME hy⟩
  have hmat : χ.underlyingMatroid = M.toMatroid := by
    refine Matroid.ext_isBase (by simp [hME]) fun B _ ↦ ?_
    rw [Chirotope.underlyingMatroid_isBase_iff]
    refine ⟨fun ⟨x, hx, hrx⟩ ↦ hrx ▸ ((hχ_nz x).mp hx).2, fun hB ↦ ?_⟩
    obtain ⟨x, hx, hrx⟩ := exists_isBasisTuple_of_isBase hrank hB; exact ⟨x, (hχ_nz x).mpr hx, hrx⟩
  have hcir_imp : ∀ C : SignedSet E, M.IsCircuit C → χ.IsCircuitSignedSet C := fun C hC ↦ by
    rw [Chirotope.isCircuitSignedSet_def, hmat]
    refine ⟨hC.toMatroid_isCircuit, fun x i f hx _ hsub hxi ↦ ?_⟩
    have hxB := (hχ_nz x).mp hx
    have hf_not : f ∉ Set.range x := fun hf_in ↦ hC.toMatroid_isCircuit.not_indep
      (hxB.2.indep.subset fun z hz ↦ (Set.mem_insert_iff.mp (hsub hz)).elim (· ▸ hf_in) id)
    have hD := afc_spec hME hxB hf_not
    have hCD := isCircuit_eq_or_neg_anchoredFundCircuit hME hxB hf_not hC hsub
    have hupd : IsBasisTuple M (Function.update x i f) := (isBasisTuple_update_iff hME hxB i f).mpr
      (Or.inr ⟨hf_not, (support_eq_of_eq_or_eq_neg hCD).symm ▸ hxi⟩)
    rw [mul_eq_of_eq_or_eq_neg hCD (x i) f, SignedSet.toSignFun_apply_of_mem_neg hD.2.2,
      mul_neg, mul_one, ← stepSign_of_notMem M i hf_not, ← relSign_step_mul hME hy hxB i f hupd]
    rfl
  ext C
  · simp [hME]
  · rw [χ.toSignedMatroid_isCircuit_iff]; refine ⟨fun hC ↦ ?_, hcir_imp C⟩
    obtain ⟨C₀, hC₀, hC₀supp⟩ :=
      M.toMatroid_isCircuit_iff.mp (hmat ▸ (χ.isCircuitSignedSet_def C).mp hC |>.1)
    rcases χ.toSignedMatroid.eq_or_eq_neg_of_support_eq ((χ.toSignedMatroid_isCircuit_iff C).mpr hC)
      ((χ.toSignedMatroid_isCircuit_iff C₀).mpr (hcir_imp C₀ hC₀)) hC₀supp.symm with rfl | rfl
    exacts [hC₀, M.isCircuit_neg hC₀]

/-- Every finite signed-circuit oriented matroid `M : SignedMatroid E` with `M.E = Set.univ`
and `M.toMatroid.rank = r` arises from a rank-`r` chirotope `χ : Chirotope E r` via
`χ.toSignedMatroid = M`. -/
theorem SignedMatroid.exists_chirotope {E : Type*} [Fintype E] [DecidableEq E]
    (M : SignedMatroid E) (hME : M.E = Set.univ) {r : ℕ} (hrank : M.toMatroid.rank = r) :
    ∃ χ : Chirotope E r, χ.toSignedMatroid = M :=
  let ⟨y, hy⟩ := exists_isBasisTuple_of_rank_eq M hrank
  ⟨chirotopeOfBasisTuple M hME y hy, chirotopeOfBasisTuple_toSignedMatroid M hME hrank y hy⟩

/-- Canonical rank-`r` chirotope `M.toChirotope hME hrank` associated to a finite
signed-circuit oriented matroid `M : SignedMatroid E` with `M.E = Set.univ` and
`M.toMatroid.rank = r`. -/
noncomputable def SignedMatroid.toChirotope {E : Type*} [Fintype E] [DecidableEq E]
    (M : SignedMatroid E) (hME : M.E = Set.univ) {r : ℕ} (hrank : M.toMatroid.rank = r) :
    Chirotope E r := Classical.choose (M.exists_chirotope hME hrank)

/-- Definitional unfolding of `OrientedMatroid.SignedMatroid.toChirotope`. -/
theorem SignedMatroid.toChirotope_def {E : Type*} [Fintype E] [DecidableEq E]
    (M : SignedMatroid E) (hME : M.E = Set.univ) {r : ℕ} (hrank : M.toMatroid.rank = r) :
    M.toChirotope hME hrank = Classical.choose (M.exists_chirotope hME hrank) := by
  rw [SignedMatroid.toChirotope]

/-- Round-trip cryptomorphism (signed matroid → chirotope → signed matroid):
`(M.toChirotope hME hrank).toSignedMatroid = M`. -/
@[simp, grind =]
theorem SignedMatroid.toChirotope_toSignedMatroid {E : Type*} [Fintype E] [DecidableEq E]
    (M : SignedMatroid E) (hME : M.E = Set.univ) {r : ℕ} (hrank : M.toMatroid.rank = r) :
    (M.toChirotope hME hrank).toSignedMatroid = M := by
  rw [SignedMatroid.toChirotope_def]; exact Classical.choose_spec (M.exists_chirotope hME hrank)

/-- The underlying unoriented matroid of `M.toChirotope hME hrank` equals `M.toMatroid`. -/
@[simp, grind =]
theorem SignedMatroid.toChirotope_underlyingMatroid_eq {E : Type*} [Fintype E] [DecidableEq E]
    (M : SignedMatroid E) (hME : M.E = Set.univ) {r : ℕ} (hrank : M.toMatroid.rank = r) :
    (M.toChirotope hME hrank).underlyingMatroid = M.toMatroid := by
  rw [← Chirotope.toSignedMatroid_toMatroid_eq, SignedMatroid.toChirotope_toSignedMatroid]

private lemma injective_of_chirotope_ne_zero {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    {χ : Chirotope E r} {x : Fin r → E} (hx : χ x ≠ 0) : Function.Injective x :=
  by_contra fun hn ↦ hx (χ.toFun_eq_zero_of_not_injective hn)

/-- Uniqueness up to global sign reversal: if two rank-`r` chirotopes `χ₁, χ₂ : Chirotope E r`
induce the same signed-circuit oriented matroid, then `χ₁ = χ₂` or `χ₁ = -χ₂`. -/
theorem Chirotope.eq_or_eq_neg_of_toSignedMatroid_eq {E : Type*} [Fintype E] [DecidableEq E]
    {r : ℕ} {χ₁ χ₂ : Chirotope E r} (h : χ₁.toSignedMatroid = χ₂.toSignedMatroid) :
    χ₁ = χ₂ ∨ χ₁ = -χ₂ := by
  classical
  have hmat : χ₁.underlyingMatroid = χ₂.underlyingMatroid := by
    rw [← Chirotope.toSignedMatroid_toMatroid_eq, ← Chirotope.toSignedMatroid_toMatroid_eq, h]
  have hnz_iff : ∀ x : Fin r → E, χ₁ x ≠ 0 ↔ χ₂ x ≠ 0 := by
    have hswap : ∀ (a b : Chirotope E r), a.underlyingMatroid = b.underlyingMatroid →
        ∀ x, a x ≠ 0 → b x ≠ 0 := fun a b hab x hax ↦ by
      obtain ⟨y, hy, hrange⟩ := (b.underlyingMatroid_isBase_iff _).mp
        (hab ▸ (a.underlyingMatroid_isBase_iff _).mpr ⟨x, hax, rfl⟩)
      obtain ⟨σ, rfl⟩ := exists_perm_eq_comp_of_range_eq
        (injective_of_chirotope_ne_zero hy) (injective_of_chirotope_ne_zero hax) hrange
      rw [b.alternating σ y]; exact mul_ne_zero (signType_perm_sign_ne_zero σ) hy
    exact fun x ↦ ⟨hswap χ₁ χ₂ hmat x, hswap χ₂ χ₁ hmat.symm x⟩
  obtain ⟨y, hy₁⟩ := χ₁.not_all_zero
  have hy₂ : χ₂ y ≠ 0 := (hnz_iff y).mp hy₁
  let s : SignType := χ₁ y * χ₂ y
  have hagree : ∀ (n : ℕ) (x : Fin r → E),
      χ₁ x ≠ 0 → diffCard x y = n → χ₁ x = s * χ₂ x := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
    intro x hx₁ hcard
    have hx₂ : χ₂ x ≠ 0 := (hnz_iff x).mp hx₁
    have hxin := injective_of_chirotope_ne_zero hx₁
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hrange := ((χ₁.underlyingMatroid_isBase_iff _).mpr ⟨x, hx₁, rfl⟩).eq_of_subset_indep
        ((χ₁.underlyingMatroid_isBase_iff _).mpr ⟨y, hy₁, rfl⟩).indep
        (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp hcard))
      obtain ⟨σ, rfl⟩ :=
        exists_perm_eq_comp_of_range_eq (injective_of_chirotope_ne_zero hy₁) hxin hrange.symm
      rw [χ₁.alternating σ y, χ₂.alternating σ y, show s * (SignType.sign (Equiv.Perm.sign σ : ℤ)
          * χ₂ y) = SignType.sign (Equiv.Perm.sign σ : ℤ) * (χ₁ y * (χ₂ y * χ₂ y)) by
          dsimp [s]; ac_rfl, signType_mul_self_of_ne_zero hy₂, mul_one]
    · obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < diffCard x y by omega)
      obtain ⟨l, rfl⟩ := hu.1; obtain ⟨k, hxk₁, _⟩ := χ₁.hasBasisExchange hx₁ hy₁ l
      have hx'₂ : χ₂ (Function.update x l (y k)) ≠ 0 := (hnz_iff _).mp hxk₁
      have hfk_not : y k ∉ Set.range x := notMem_range_of_update_injective
        (injective_of_chirotope_ne_zero hxk₁) fun heq ↦ hu.2 (heq ▸ Set.mem_range_self k)
      have hx'_eq := ih _ (by have := diffCard_update_dec hxin hu.2 ⟨k, rfl⟩; omega) _ hxk₁ rfl
      have hB_x : χ₁.toSignedMatroid.toMatroid.IsBase (Set.range x) :=
        χ₁.toSignedMatroid_toMatroid_eq ▸
          (χ₁.underlyingMatroid_isBase_iff _).mpr ⟨x, hx₁, rfl⟩
      let C := χ₁.toSignedMatroid.anchoredFundCircuit (y k) (Set.range x)
      have hC := χ₁.toSignedMatroid.anchoredFundCircuit_spec hB_x
        ⟨χ₁.toSignedMatroid_ground ▸ Set.mem_univ _, hfk_not⟩
      have hC₁ := (χ₁.isCircuitSignedSet_def C).mp ((χ₁.toSignedMatroid_isCircuit_iff C).mp hC.1)
      have hC₂ :=
        (χ₂.isCircuitSignedSet_def C).mp ((χ₂.toSignedMatroid_isCircuit_iff C).mp (h ▸ hC.1))
      have hxl_C : x l ∈ C.support := by_contra fun hnot ↦ by
        have hB' : χ₁.toSignedMatroid.toMatroid.IsBase (Set.range (Function.update x l (y k))) :=
          χ₁.toSignedMatroid_toMatroid_eq ▸ (χ₁.underlyingMatroid_isBase_iff _).mpr ⟨_, hxk₁, rfl⟩
        refine hC.1.toMatroid_isCircuit.not_indep (hB'.indep.subset fun z hz ↦ ?_)
        rw [range_update_of_injective hxin l (y k)]
        exact (Set.mem_insert_iff.mp (hC.2.1 hz)).elim (· ▸ Set.mem_insert _ _)
          fun hzx ↦ Set.mem_insert_of_mem _ ⟨hzx, fun heq ↦ hnot (heq ▸ hz)⟩
      have hyk_C : y k ∈ C.support := SignedSet.neg_subset_support _ hC.2.2
      have hmul_step := congrArg (· * χ₁ (Function.update x l (y k)))
        (show χ₁ x * χ₁ (Function.update x l (y k)) = χ₂ x * χ₂ (Function.update x l (y k)) by
          simpa using congrArg Neg.neg ((hC₁.2 x l (y k) hx₁ hyk_C hC.2.1 hxl_C).symm.trans
            (hC₂.2 x l (y k) hx₂ hyk_C hC.2.1 hxl_C)))
      rwa [mul_assoc, signType_mul_self_of_ne_zero hxk₁, mul_one, hx'_eq, show χ₂ x *
          χ₂ (Function.update x l (y k)) * (s * χ₂ (Function.update x l (y k))) = s * χ₂ x *
          (χ₂ (Function.update x l (y k)) * χ₂ (Function.update x l (y k))) by ac_rfl,
        signType_mul_self_of_ne_zero hx'₂, mul_one] at hmul_step
  have hall : ∀ x : Fin r → E, χ₁ x = s * χ₂ x := fun x ↦ by
    by_cases hx₁ : χ₁ x = 0
    · rw [hx₁, not_not.mp ((hnz_iff x).not.mp (not_not.mpr hx₁)), mul_zero]
    · exact hagree _ x hx₁ rfl
  rcases SignType.trichotomy s with hs | hs | hs
  · exact Or.inr <| Chirotope.ext <| funext fun x ↦ by rw [Chirotope.neg_apply, hall x, hs]; simp
  · exact (mul_ne_zero hy₁ hy₂ hs).elim
  · exact Or.inl <| Chirotope.ext <| funext fun x ↦ by rw [hall x, hs, one_mul]

/-- Round-trip cryptomorphism (chirotope → signed matroid → chirotope): up to global sign
reversal `±1`, `χ.toSignedMatroid.toChirotope` recovers `χ`. -/
theorem Chirotope.toSignedMatroid_toChirotope {E : Type*} [Fintype E] [DecidableEq E]
    {r : ℕ} (χ : Chirotope E r) :
    χ.toSignedMatroid.toChirotope χ.toSignedMatroid_ground χ.toSignedMatroid_rank = χ ∨
      χ.toSignedMatroid.toChirotope χ.toSignedMatroid_ground χ.toSignedMatroid_rank = -χ :=
  Chirotope.eq_or_eq_neg_of_toSignedMatroid_eq (SignedMatroid.toChirotope_toSignedMatroid _ _ _)

end SignedMatroidToChirotope

section RankTwoWitnesses

private lemma triangleChirotope_val (a b : Fin 3) : triangleChirotope ![a, b] =
    if a = b then 0 else if (a.val + 1) % 3 = b.val then 1 else -1 := by
  have htcm : ∀ (i : Fin 2) (j : Fin 3),
      triangleConfigMatrix i j = ![![(1 : ℚ), 0, -1], ![0, 1, -1]] i j := fun _ _ ↦ rfl
  rw [show triangleChirotope =
      vectorChirotope triangleConfigMatrix rank_triangleConfigMatrix from rfl,
    vectorChirotope_apply, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, htcm]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma triangleChirotope_ne_zero_iff (x : Fin 2 → Fin 3) :
    triangleChirotope x ≠ 0 ↔ x 0 ≠ x 1 := by
  rw [show triangleChirotope x = triangleChirotope ![x 0, x 1] from
    congrArg _ (funext fun k ↦ by fin_cases k <;> rfl), triangleChirotope_val]
  by_cases h : x 0 = x 1
  · simp [h]
  · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, iff_true]; split_ifs <;> decide

private lemma uniformTwoThreeCircuit_toSignFun (z : Fin 3) :
    uniformTwoThreeCircuit.toSignFun z = if z = 2 then -1 else 1 := by
  fin_cases z <;> first
  | exact SignedSet.toSignFun_apply_of_mem_pos (by simp [uniformTwoThreeCircuit_pos])
  | exact SignedSet.toSignFun_apply_of_mem_neg (by simp [uniformTwoThreeCircuit_neg])

/-- The underlying unoriented matroid of `OrientedMatroid.triangleChirotope` is `Matroid.unif 2 3`.
-/
theorem triangleChirotope_underlyingMatroid_eq :
    triangleChirotope.underlyingMatroid = Matroid.unif 2 3 := by
  refine Matroid.ext_isBase (by simp [Matroid.unif_ground]) fun B _ ↦ ?_
  rw [Chirotope.underlyingMatroid_isBase_iff, Matroid.unif_isBase_iff (by omega : 2 ≤ 3)]
  refine ⟨fun ⟨x, hx, hrx⟩ ↦ ?_, fun hB ↦ ?_⟩
  · have hne := (triangleChirotope_ne_zero_iff x).mp hx
    have hinj : Function.Injective x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
    rw [← hrx, ← Set.image_univ, hinj.encard_image]; simp
  · obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.mp hB
    refine ⟨![a, b], (triangleChirotope_ne_zero_iff ![a, b]).mpr hab, ?_⟩
    ext z; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
      Set.mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_one]; tauto

/-- Reorienting `OrientedMatroid.triangleChirotope` at element `2` yields a chirotope whose
associated signed-circuit oriented matroid equals `OrientedMatroid.uniformTwoThreeSignedMatroid`.
-/
theorem triangleChirotope_reorientSigns_toSignedMatroid_eq :
    (triangleChirotope.reorientSigns (fun i : Fin 3 ↦ if i = 2 then -1 else 1)
      (by intro i; fin_cases i <;> decide)).toSignedMatroid = uniformTwoThreeSignedMatroid := by
  let χ₀ := triangleChirotope.reorientSigns (fun i : Fin 3 ↦ if i = 2 then -1 else 1)
    (by intro i; fin_cases i <;> decide)
  have hmat : χ₀.underlyingMatroid = Matroid.unif 2 3 := by
    rw [Chirotope.reorientSigns_underlyingMatroid_eq, triangleChirotope_underlyingMatroid_eq]
  have hC₀ : χ₀.IsCircuitSignedSet uniformTwoThreeCircuit := by
    rw [Chirotope.isCircuitSignedSet_def, hmat]
    refine ⟨Matroid.unif_isCircuit_iff.mpr (by
      rw [uniformTwoThreeCircuit_support, Set.encard_univ, ENat.card_eq_coe_natCard,
        Nat.card_fin]; rfl), fun x i f hx _ hsub _ ↦ ?_⟩
    rw [show x = ![x 0, x 1] from funext fun k ↦ by fin_cases k <;> rfl] at hx hsub ⊢
    generalize x 0 = a at hx hsub ⊢; generalize x 1 = b at hx hsub ⊢
    have ha_ne_b : a ≠ b := fun h ↦
      hx (χ₀.toFun_eq_zero_of_not_injective fun hinj ↦ zero_ne_one (hinj (by simp [h])))
    have h3 : ∀ z : Fin 3, z = f ∨ z = a ∨ z = b := fun z ↦
      (hsub (by rw [uniformTwoThreeCircuit_support]; trivial)).elim Or.inl
        fun ⟨k, hk⟩ ↦ by right; fin_cases k <;> [exact Or.inl hk.symm; exact Or.inr hk.symm]
    obtain ⟨w, hwa, hwb⟩ := (by decide : ∀ u v : Fin 3, ∃ z : Fin 3, z ≠ u ∧ z ≠ v) a b
    have hfa : f ≠ a := fun h ↦ (h3 w).elim (fun hw ↦ hwa (hw.trans h)) (·.elim hwa hwb)
    have hfb : f ≠ b := fun h ↦ (h3 w).elim (fun hw ↦ hwb (hw.trans h)) (·.elim hwa hwb)
    have hval (g : Fin 2 → Fin 3) : χ₀ g = (if g 0 = 2 then -1 else 1) *
        (if g 1 = 2 then -1 else 1) * (if g 0 = g 1 then 0 else
          if ((g 0).val + 1) % 3 = (g 1).val then 1 else -1) := by
      have hg : g = ![g 0, g 1] := funext fun k ↦ by fin_cases k <;> rfl
      rw [Chirotope.reorientSigns_apply, Fin.prod_univ_two, ← triangleChirotope_val (g 0) (g 1),
        ← hg]
    rw [uniformTwoThreeCircuit_toSignFun, uniformTwoThreeCircuit_toSignFun, hval, hval]
    fin_cases a <;> fin_cases b <;> try exact absurd rfl ha_ne_b
    all_goals fin_cases f <;> try exact absurd rfl hfa
    all_goals try exact absurd rfl hfb
    all_goals fin_cases i <;> decide
  ext C
  · change C ∈ χ₀.toSignedMatroid.E ↔ C ∈ uniformTwoThreeSignedMatroid.E
    rw [Chirotope.toSignedMatroid_ground]; rfl
  · rw [χ₀.toSignedMatroid_isCircuit_iff]; refine ⟨fun hC ↦ ?_, ?_⟩
    · have hcard : C.support.encard = 3 :=
        Matroid.unif_isCircuit_iff.mp (hmat ▸ (χ₀.isCircuitSignedSet_def C).mp hC |>.1)
      have hncard : C.support.ncard = Nat.card (Fin 3) := by
        simpa using
          Nat.cast_injective (R := ℕ∞) ((Set.toFinite C.support).cast_ncard_eq.trans hcard)
      exact χ₀.toSignedMatroid.eq_or_eq_neg_of_support_eq
        ((χ₀.toSignedMatroid_isCircuit_iff C).mpr hC)
        ((χ₀.toSignedMatroid_isCircuit_iff uniformTwoThreeCircuit).mpr hC₀)
        ((Set.eq_univ_iff_ncard _).mpr hncard |>.trans uniformTwoThreeCircuit_support.symm)
    · rintro (rfl | rfl)
      · exact hC₀
      · exact (χ₀.toSignedMatroid_isCircuit_iff (-uniformTwoThreeCircuit)).mp
          (χ₀.toSignedMatroid.isCircuit_neg
            ((χ₀.toSignedMatroid_isCircuit_iff uniformTwoThreeCircuit).mpr hC₀))

/-- Under `SignedMatroid.toChirotope`, `OrientedMatroid.uniformTwoThreeSignedMatroid` corresponds
up to global sign reversal `±1` to the reorientation of `OrientedMatroid.triangleChirotope` at
element `2`. -/
theorem uniformTwoThreeSignedMatroid_toChirotope :
    let χ₀ := triangleChirotope.reorientSigns (fun i : Fin 3 ↦ if i = 2 then -1 else 1)
      (by intro i; fin_cases i <;> decide)
    uniformTwoThreeSignedMatroid.toChirotope rfl uniformTwoThreeSignedMatroid_rank = χ₀ ∨
      uniformTwoThreeSignedMatroid.toChirotope rfl uniformTwoThreeSignedMatroid_rank = -χ₀ := by
  intro χ₀; exact Chirotope.eq_or_eq_neg_of_toSignedMatroid_eq
    ((SignedMatroid.toChirotope_toSignedMatroid _ rfl uniformTwoThreeSignedMatroid_rank).trans
      triangleChirotope_reorientSigns_toSignedMatroid_eq.symm)

end RankTwoWitnesses

end OrientedMatroid
