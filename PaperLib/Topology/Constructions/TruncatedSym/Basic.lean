module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Homotopy.Contractible

import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Mod-2 Truncated Symmetric Powers (`PaperLib.Topology.Constructions.TruncatedSym.Basic`)

Unpointed and pointed mod-2 truncated symmetric powers `PaperLib.TruncatedSym α m` and
`PaperLib.PointedTruncatedSym α a₀ m`.

## Main declarations

- `PaperLib.modTwoTupleCycle`, `PaperLib.pointedModTwoTupleCycle`, support/sum bounds, permutation
  invariance, pair cancellation, pushforward,
  `PaperLib.modTwoTupleCycle_eq_iff_pointedModTwoTupleCycle_eq_of_even`.
- `PaperLib.TruncatedSym`, `PaperLib.PointedTruncatedSym`, `PaperLib.TruncatedSym.mk`,
  `PaperLib.PointedTruncatedSym.base`, `PaperLib.TruncatedSym.toFinsupp`,
  `PaperLib.TruncatedSym.support`, `PaperLib.TruncatedSym.isQuotientMap_mk`,
  `PaperLib.TruncatedSym.equivFinset`, `PaperLib.TruncatedSym.map`,
  `PaperLib.TruncatedSym.continuous_map`, `PaperLib.TruncatedSym.homeomorphCongr`,
  `PaperLib.TruncatedSym.instCompactSpace`, `PaperLib.TruncatedSym.isClosedMap_mk`,
  `PaperLib.isClosed_ker_modTwoTupleCycle`, `PaperLib.isClosed_ker_pointedModTwoTupleCycle`,
  `PaperLib.TruncatedSym.instT2Space`, `PaperLib.PointedTruncatedSym.instT2Space`.
- `PaperLib.TruncatedSym.evenHomeomorphPointed`, `PaperLib.TruncatedSym.zeroHomeomorph`,
  `PaperLib.TruncatedSym.oneHomeomorph`, `PaperLib.TruncatedSym.homotopyMap`,
  `PaperLib.TruncatedSym.instContractibleSpace`,
  `PaperLib.TruncatedSym.strongDeformationRetract_singleton`,
  `PaperLib.PointedTruncatedSym.strongDeformationRetract_base`,
  `PaperLib.PointedTruncatedSym.contractibleSpace_of_homotopyRel`,
  `PaperLib.TruncatedSym.unitInterval_strongDeformationRetract`,
  `PaperLib.PointedTruncatedSym.unitInterval_strongDeformationRetract`.

## References

- C.-F. Bödigheimer, F. R. Cohen, and R. J. Milgram,
  *Truncated symmetric products and configuration spaces*, Math. Z. **214** (1993), 179–216,
  DOI: 10.1007/bf02572399.
- K. Borsuk and S. Ulam, *On symmetric products of topological spaces*,
  Bull. Amer. Math. Soc. **37** (1931), 875–882, DOI: 10.1090/s0002-9904-1931-05290-3.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN: 0-521-79540-0.
-/

public section

open Set Topology

namespace PaperLib

/-! ### Mod-2 parity cycle maps on tuples -/

section CycleMaps
variable {α β : Type*} {m : ℕ}

/-- The mod-2 tuple cycle `νₘ(f) : α →₀ ZMod 2` of an ordered `m`-tuple `f : Fin m → α`. -/
noncomputable def modTwoTupleCycle (f : Fin m → α) : α →₀ ZMod 2 := by
  classical exact ∑ i : Fin m, Finsupp.single (f i) 1

/-- Definitional unfolding of `modTwoTupleCycle`. -/
theorem modTwoTupleCycle_def (f : Fin m → α) :
    modTwoTupleCycle f = by classical exact ∑ i : Fin m, Finsupp.single (f i) 1 := by rfl

/-- The pointed mod-2 tuple cycle `νₘ,ₐ₀(f) : α →₀ ZMod 2` relative to `a₀ : α`. -/
noncomputable def pointedModTwoTupleCycle (a₀ : α) (f : Fin m → α) : α →₀ ZMod 2 := by
  classical exact (modTwoTupleCycle f).filter (· ≠ a₀)

/-- Definitional unfolding of `pointedModTwoTupleCycle`. -/
theorem pointedModTwoTupleCycle_def (a₀ : α) (f : Fin m → α) :
    pointedModTwoTupleCycle a₀ f = by classical exact (modTwoTupleCycle f).filter (· ≠ a₀) := by
  rfl

theorem modTwoTupleCycle_apply (f : Fin m → α) (x : α) :
    modTwoTupleCycle f x =
      by classical exact ∑ i : Fin m, if f i = x then (1 : ZMod 2) else 0 := by
  classical simp only [modTwoTupleCycle_def, Finsupp.finsetSum_apply, Finsupp.single_apply]

@[simp] theorem pointedModTwoTupleCycle_apply_base (a₀ : α) (f : Fin m → α) :
    pointedModTwoTupleCycle a₀ f a₀ = 0 := by classical simp [pointedModTwoTupleCycle_def]

theorem pointedModTwoTupleCycle_apply_of_ne {a₀ x : α} (hx : x ≠ a₀) (f : Fin m → α) :
    pointedModTwoTupleCycle a₀ f x = modTwoTupleCycle f x := by
  classical simp [pointedModTwoTupleCycle_def, hx]

theorem pointedModTwoTupleCycle_apply (a₀ : α) (f : Fin m → α) (x : α) :
    pointedModTwoTupleCycle a₀ f x =
      by classical exact if x = a₀ then 0 else modTwoTupleCycle f x := by
  classical by_cases hx : x = a₀ <;> simp [pointedModTwoTupleCycle_def, hx]

private lemma zmod_two_eq_zero_or_one : ∀ c : ZMod 2, c = 0 ∨ c = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

theorem mem_support_modTwoTupleCycle_iff (f : Fin m → α) (x : α) :
    x ∈ (modTwoTupleCycle f).support ↔ modTwoTupleCycle f x = 1 := by
  rw [Finsupp.mem_support_iff]
  rcases zmod_two_eq_zero_or_one (modTwoTupleCycle f x) with h | h <;> simp [h]

/-- The support of `modTwoTupleCycle f` has cardinality at most `m`. -/
theorem card_support_modTwoTupleCycle_le (f : Fin m → α) :
    (modTwoTupleCycle f).support.card ≤ m := by
  classical
  have hsub : (modTwoTupleCycle f).support ⊆ Finset.univ.image f := fun x hx ↦ by
    rw [Finsupp.mem_support_iff, modTwoTupleCycle_apply] at hx; by_contra h; apply hx
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hfi ↦
      False.elim (h (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hfi⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_fin m).le)

theorem notMem_support_pointedModTwoTupleCycle_base (a₀ : α) (f : Fin m → α) :
    a₀ ∉ (pointedModTwoTupleCycle a₀ f).support := by simp [Finsupp.mem_support_iff]

/-- The support of `pointedModTwoTupleCycle a₀ f` has cardinality at most `m`. -/
theorem card_support_pointedModTwoTupleCycle_le (a₀ : α) (f : Fin m → α) :
    (pointedModTwoTupleCycle a₀ f).support.card ≤ m := by
  classical
  refine (Finset.card_le_card ?_).trans (card_support_modTwoTupleCycle_le f)
  rw [pointedModTwoTupleCycle_def, Finsupp.support_filter]; exact Finset.filter_subset _ _

private lemma finsupp_zmod_two_ext_support {c₁ c₂ : α →₀ ZMod 2}
    (h : c₁.support = c₂.support) : c₁ = c₂ := by
  ext a; by_cases ha : a ∈ c₁.support
  · have hb : a ∈ c₂.support := h ▸ ha; rw [Finsupp.mem_support_iff] at ha hb
    rcases zmod_two_eq_zero_or_one (c₁ a) with h₁ | h₁ <;>
      rcases zmod_two_eq_zero_or_one (c₂ a) with h₂ | h₂ <;> simp_all
  · have hb : a ∉ c₂.support := h ▸ ha; rw [Finsupp.notMem_support_iff] at ha hb; rw [ha, hb]

private lemma support_sum_single_zmod_two (s : Finset α) :
    (∑ x ∈ s, Finsupp.single x (1 : ZMod 2)).support = s := by
  classical ext a; rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
  by_cases ha : a ∈ s
  · rw [Finset.sum_eq_single a (fun z _ hza ↦ by simp [hza]) (fun hna ↦ False.elim (hna ha))]
    simp [ha]
  · rw [Finset.sum_eq_zero fun z hz ↦ by simp [show z ≠ a from fun h ↦ ha (h ▸ hz)]]; simp [ha]

private lemma modTwoTupleCycle_finsetPad (s : Finset α) (p : α) {m : ℕ} (hm : s.card ≤ m) :
    modTwoTupleCycle (fun i : Fin m ↦ (Fin.addCases (motive := fun _ ↦ α)
      (fun j : Fin s.card ↦ ((Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm j : α))
      (fun _ : Fin (m - s.card) ↦ p)) (finCongr (Nat.add_sub_of_le hm).symm i)) =
      (∑ x ∈ s, Finsupp.single x (1 : ZMod 2)) +
        ((m - s.card : ℕ) : ZMod 2) • Finsupp.single p (1 : ZMod 2) := by
  classical let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  rw [modTwoTupleCycle_def, Equiv.sum_comp (finCongr (Nat.add_sub_of_le hm).symm)
    (fun j ↦ Finsupp.single (Fin.addCases (motive := fun _ ↦ α) (fun k ↦ (e.symm k : α))
      (fun _ : Fin (m - s.card) ↦ p) j) (1 : ZMod 2)), Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul (ZMod 2)]
  congr 1; rw [Equiv.sum_comp e.symm (fun a : s ↦ Finsupp.single (a : α) (1 : ZMod 2))]
  exact Finset.sum_attach s (fun x ↦ Finsupp.single x (1 : ZMod 2))

/-- The total mod-2 coefficient sum of `modTwoTupleCycle f` equals `(m : ZMod 2)`. -/
theorem sum_modTwoTupleCycle (f : Fin m → α) :
    (modTwoTupleCycle f).sum (fun _ c ↦ c) = (m : ZMod 2) := by
  classical
  rw [modTwoTupleCycle_def, Finsupp.sum_finsetSum _ _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  simp only [Finsupp.sum_single_index, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

/-- The support cardinality of `modTwoTupleCycle f` is congruent to `m` modulo `2`. -/
theorem card_support_modTwoTupleCycle_modTwo (f : Fin m → α) :
    ((modTwoTupleCycle f).support.card : ZMod 2) = (m : ZMod 2) := by
  rw [← sum_modTwoTupleCycle f, show (modTwoTupleCycle f).sum (fun _ c ↦ c) =
      ∑ _x ∈ (modTwoTupleCycle f).support, (1 : ZMod 2) from
    Finset.sum_congr rfl fun x hx ↦ (mem_support_modTwoTupleCycle_iff f x).mp hx,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Permutation invariance of `modTwoTupleCycle`. -/
theorem modTwoTupleCycle_comp_perm (σ : Equiv.Perm (Fin m)) (f : Fin m → α) :
    modTwoTupleCycle (f ∘ σ) = modTwoTupleCycle f := by
  classical simp only [modTwoTupleCycle_def, Function.comp_apply]
  exact Equiv.sum_comp σ fun i ↦ Finsupp.single (f i) (1 : ZMod 2)

/-- Permutation invariance of `pointedModTwoTupleCycle`. -/
theorem pointedModTwoTupleCycle_comp_perm (σ : Equiv.Perm (Fin m)) (a₀ : α) (f : Fin m → α) :
    pointedModTwoTupleCycle a₀ (f ∘ σ) = pointedModTwoTupleCycle a₀ f := by
  classical simp only [pointedModTwoTupleCycle_def, modTwoTupleCycle_comp_perm]

/-- Pair cancellation `(x, x) ~ (y, y)` for `modTwoTupleCycle`. -/
theorem modTwoTupleCycle_eq_of_pair_cancel {f g : Fin m → α} {i j : Fin m} (hij : i ≠ j)
    (hf : f i = f j) (hg : g i = g j) (hrest : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    modTwoTupleCycle f = modTwoTupleCycle g := by
  classical
  have hsplit (u : Fin m → α) (hu : u i = u j) :
      modTwoTupleCycle u = ∑ k ∈ (Finset.univ.erase i).erase j, Finsupp.single (u k) 1 := by
    rw [modTwoTupleCycle_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ← add_assoc, hu, ← Finsupp.single_add, show (1 : ZMod 2) + 1 = 0 by decide,
      Finsupp.single_zero, zero_add]
  rw [hsplit f hf, hsplit g hg]; exact Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at hk; rw [hrest k hk.2.1 hk.1]

/-- Pair cancellation `(x, x) ~ (y, y)` for `pointedModTwoTupleCycle`. -/
theorem pointedModTwoTupleCycle_eq_of_pair_cancel {a₀ : α} {f g : Fin m → α} {i j : Fin m}
    (hij : i ≠ j) (hf : f i = f j) (hg : g i = g j) (hrest : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    pointedModTwoTupleCycle a₀ f = pointedModTwoTupleCycle a₀ g := by
  classical
  simp only [pointedModTwoTupleCycle_def, modTwoTupleCycle_eq_of_pair_cancel hij hf hg hrest]

/-- Functorial pushforward for `modTwoTupleCycle` under `h : α → β`. -/
theorem modTwoTupleCycle_comp (h : α → β) (f : Fin m → α) :
    modTwoTupleCycle (h ∘ f) = (modTwoTupleCycle f).mapDomain h := by
  classical simp only [modTwoTupleCycle_def, Function.comp_apply]
  change ∑ i : Fin m, Finsupp.single (h (f i)) (1 : ZMod 2) =
    Finsupp.mapDomain.addMonoidHom h (∑ i : Fin m, Finsupp.single (f i) (1 : ZMod 2))
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Finsupp.mapDomain.addMonoidHom]

/-- Functorial pushforward for `pointedModTwoTupleCycle` under a pointed map `h a₀ = b₀`. -/
theorem pointedModTwoTupleCycle_comp {h : α → β} {a₀ : α} {b₀ : β} (hab : h a₀ = b₀)
    (f : Fin m → α) :
    pointedModTwoTupleCycle b₀ (h ∘ f) =
      by classical exact ((pointedModTwoTupleCycle a₀ f).mapDomain h).filter (· ≠ b₀) := by
  classical
  have hd : modTwoTupleCycle f =
      pointedModTwoTupleCycle a₀ f + Finsupp.single a₀ (modTwoTupleCycle f a₀) := by
    ext x; by_cases hx : x = a₀ <;> simp [pointedModTwoTupleCycle_apply, hx]
  rw [pointedModTwoTupleCycle_def, modTwoTupleCycle_comp, hd, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single, hab, Finsupp.filter_add,
    show (Finsupp.single b₀ (modTwoTupleCycle f a₀)).filter (· ≠ b₀) = 0 from
      Finsupp.ext fun y ↦ by by_cases hy : y = b₀ <;> simp [hy], add_zero]

/-- In even degree `m`, two tuples have equal unpointed mod-2 cycles iff their pointed mod-2
cycles coincide relative to any basepoint `a₀ : α`. -/
theorem modTwoTupleCycle_eq_iff_pointedModTwoTupleCycle_eq_of_even {m : ℕ} (hm : Even m)
    (a₀ : α) (f g : Fin m → α) :
    modTwoTupleCycle f = modTwoTupleCycle g ↔
      pointedModTwoTupleCycle a₀ f = pointedModTwoTupleCycle a₀ g := by
  classical refine ⟨fun h ↦ by simp only [pointedModTwoTupleCycle_def, h], fun h ↦ ?_⟩
  have hsum (u : Fin m → α) :
      (pointedModTwoTupleCycle a₀ u).sum (fun _ c ↦ c) + modTwoTupleCycle u a₀ = 0 := by
    have hd : pointedModTwoTupleCycle a₀ u + Finsupp.single a₀ (modTwoTupleCycle u a₀) =
        modTwoTupleCycle u := by
      ext x; by_cases hx : x = a₀ <;> simp [pointedModTwoTupleCycle_apply, hx]
    have h1 := Finsupp.sum_add_index' (f := pointedModTwoTupleCycle a₀ u)
      (g := Finsupp.single a₀ (modTwoTupleCycle u a₀)) (h := fun _ c ↦ c)
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    rw [hd, sum_modTwoTupleCycle, (ZMod.natCast_eq_zero_iff_even).mpr hm,
      Finsupp.sum_single_index rfl] at h1
    exact h1.symm
  have hf0 := hsum f; rw [h] at hf0
  have ha₀ := add_left_cancel (hf0.trans (hsum g).symm)
  ext x; by_cases hx : x = a₀
  · subst hx; exact ha₀
  · simpa [pointedModTwoTupleCycle_apply_of_ne hx] using congrArg (fun c : α →₀ ZMod 2 ↦ c x) h
end CycleMaps

/-! ### Unpointed and pointed mod-2 truncated symmetric powers -/

/-- The `m`-th mod-2 truncated symmetric power of `α`. -/
def TruncatedSym (α : Type*) (m : ℕ) : Type _ :=
  Quotient (Setoid.ker (modTwoTupleCycle (α := α) (m := m)))

/-- The `m`-th pointed mod-2 truncated symmetric power of `(α, a₀)`. -/
def PointedTruncatedSym (α : Type*) (a₀ : α) (m : ℕ) : Type _ :=
  Quotient (Setoid.ker (pointedModTwoTupleCycle (α := α) (m := m) a₀))

namespace TruncatedSym
section Basic
variable {α β γ : Type*} {m : ℕ}
/-- Quotient projection `(Fin m → α) → TruncatedSym α m`. -/
noncomputable def mk (f : Fin m → α) : TruncatedSym α m :=
  Quotient.mk (Setoid.ker (modTwoTupleCycle (α := α) (m := m))) f

/-- `TruncatedSym.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (α := α) (m := m)) := Quotient.mk_surjective

@[elab_as_elim] protected theorem ind {P : TruncatedSym α m → Prop} (h : ∀ f, P (mk f))
    (x : TruncatedSym α m) : P x := Quotient.ind h x

/-- The underlying `α →₀ ZMod 2` parity cycle of an element of `TruncatedSym α m`. -/
noncomputable def toFinsupp (x : TruncatedSym α m) : α →₀ ZMod 2 :=
  Quotient.lift modTwoTupleCycle (fun _ _ h ↦ h) x

@[simp] theorem toFinsupp_mk (f : Fin m → α) : (mk f).toFinsupp = modTwoTupleCycle f := by rfl

@[simp] theorem mk_eq_mk_iff {f g : Fin m → α} :
    mk f = mk g ↔ modTwoTupleCycle f = modTwoTupleCycle g := Quotient.eq'

/-- `TruncatedSym.toFinsupp` is injective. -/
theorem toFinsupp_injective : Function.Injective (toFinsupp (α := α) (m := m)) := by
  rintro ⟨f⟩ ⟨g⟩ h; exact Quotient.sound h

/-- The finite support `Finset α` of an element of `TruncatedSym α m`. -/
noncomputable def support (x : TruncatedSym α m) : Finset α := x.toFinsupp.support

@[simp] theorem support_mk (f : Fin m → α) :
    (mk f).support = (modTwoTupleCycle f).support := by rfl

@[ext] theorem ext {x y : TruncatedSym α m} (h : x.support = y.support) : x = y :=
  toFinsupp_injective (finsupp_zmod_two_ext_support h)

/-- Support cardinality of an element of `TruncatedSym α m` is at most `m`. -/
theorem card_support_le (x : TruncatedSym α m) : x.support.card ≤ m := by
  induction x using TruncatedSym.ind with | h f => exact card_support_modTwoTupleCycle_le f

/-- Support cardinality of an element of `TruncatedSym α m` is congruent to `m` modulo `2`. -/
theorem card_support_modTwo (x : TruncatedSym α m) : (x.support.card : ZMod 2) = (m : ZMod 2) := by
  induction x using TruncatedSym.ind with | h f => exact card_support_modTwoTupleCycle_modTwo f

/-- Total mod-2 sum of `x.toFinsupp` equals `(m : ZMod 2)`. -/
theorem sum_toFinsupp (x : TruncatedSym α m) : x.toFinsupp.sum (fun _ c ↦ c) = (m : ZMod 2) := by
  induction x using TruncatedSym.ind with | h f => exact sum_modTwoTupleCycle f

/-- Canonical bijection between `TruncatedSym α m` (for nonempty `α`) and finite subsets of `α`
of cardinality at most `m` and congruent to `m` modulo `2`. -/
noncomputable def equivFinset [Nonempty α] :
    TruncatedSym α m ≃ {s : Finset α // s.card ≤ m ∧ (s.card : ZMod 2) = (m : ZMod 2)} where
  toFun x := ⟨x.support, x.card_support_le, x.card_support_modTwo⟩
  invFun s := mk fun i : Fin m ↦ (Fin.addCases (motive := fun _ ↦ α)
    (fun j : Fin s.1.card ↦ ((Fintype.equivFinOfCardEq (Fintype.card_coe s.1)).symm j : α))
    (fun _ : Fin (m - s.1.card) ↦ Classical.arbitrary α))
    (finCongr (Nat.add_sub_of_le s.2.1).symm i)
  left_inv x := by
    ext1; dsimp only; rw [support_mk, modTwoTupleCycle_finsetPad _ _ x.card_support_le,
      Nat.cast_sub x.card_support_le, x.card_support_modTwo, sub_self, zero_smul, add_zero,
      support_sum_single_zmod_two]
  right_inv s := by
    rcases s with ⟨s, hcard, hmod⟩; ext1; dsimp only; rw [support_mk,
      modTwoTupleCycle_finsetPad s _ hcard, Nat.cast_sub hcard, hmod, sub_self, zero_smul,
      add_zero, support_sum_single_zmod_two]

/-- Functorial map on `TruncatedSym` induced by `h : α → β`. -/
noncomputable def map (h : α → β) : TruncatedSym α m → TruncatedSym β m :=
  Quotient.map (fun f ↦ h ∘ f) fun f g hfg ↦ by
    change modTwoTupleCycle (h ∘ f) = modTwoTupleCycle (h ∘ g)
    rw [modTwoTupleCycle_comp, modTwoTupleCycle_comp, show modTwoTupleCycle f = _ from hfg]

@[simp] theorem map_mk (h : α → β) (f : Fin m → α) : map h (mk f) = mk (h ∘ f) := by rfl

@[simp] theorem map_id : map (id : α → α) = (id : TruncatedSym α m → TruncatedSym α m) := by
  ext1 ⟨f⟩; rfl

theorem map_comp (h₁ : α → β) (h₂ : β → γ) :
    map (h₂ ∘ h₁) = (map h₂ ∘ map h₁ : TruncatedSym α m → TruncatedSym γ m) := by ext1 ⟨f⟩; rfl
end Basic

section Topology
variable {α β γ : Type*} {m : ℕ} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
/-- Quotient topology on `TruncatedSym α m` coinduced along `TruncatedSym.mk`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (TruncatedSym α m) :=
  TopologicalSpace.coinduced mk inferInstance

/-- `TruncatedSym.mk` is a topological quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk (α := α) (m := m)) := by
  exact isQuotientMap_quotient_mk'

@[continuity, fun_prop] theorem continuous_mk : Continuous (mk (α := α) (m := m)) := by
  exact continuous_quotient_mk'

@[continuity, fun_prop] theorem continuous_map {h : α → β} (hh : Continuous h) :
    Continuous (map h : TruncatedSym α m → TruncatedSym β m) :=
  isQuotientMap_mk.continuous_iff.mpr
    (continuous_mk.comp (continuous_pi fun i ↦ hh.comp (continuous_apply i)))

/-- Homeomorphism of `TruncatedSym` induced by `e : α ≃ₜ β`. -/
noncomputable def homeomorphCongr (e : α ≃ₜ β) : TruncatedSym α m ≃ₜ TruncatedSym β m where
  toFun := map e; invFun := map e.symm
  left_inv x := by induction x using TruncatedSym.ind with | h f => simp [Function.comp_def]
  right_inv y := by induction y using TruncatedSym.ind with | h f => simp [Function.comp_def]
  continuous_toFun := continuous_map e.continuous
  continuous_invFun := continuous_map e.symm.continuous

@[simp] theorem homeomorphCongr_apply (e : α ≃ₜ β) (x : TruncatedSym α m) :
    homeomorphCongr e x = map e x := by rfl

@[simp] theorem homeomorphCongr_symm (e : α ≃ₜ β) :
    (homeomorphCongr (m := m) e).symm = homeomorphCongr e.symm := by rfl

@[simp] theorem homeomorphCongr_refl :
    homeomorphCongr (Homeomorph.refl α) = Homeomorph.refl (TruncatedSym α m) := by ext1 x; simp

@[simp] theorem homeomorphCongr_trans (e₁ : α ≃ₜ β) (e₂ : β ≃ₜ γ) :
    homeomorphCongr (e₁.trans e₂) = (homeomorphCongr (m := m) e₁).trans (homeomorphCongr e₂) := by
  ext1 x; induction x using TruncatedSym.ind with | h f => simp [Function.comp_def]

instance instCompactSpace [CompactSpace α] : CompactSpace (TruncatedSym α m) := by
  exact Quotient.compactSpace
end Topology
end TruncatedSym

namespace PointedTruncatedSym
section Basic
variable {α β γ : Type*} {a₀ : α} {b₀ : β} {c₀ : γ} {m : ℕ}
/-- Quotient projection `(Fin m → α) → PointedTruncatedSym α a₀ m`. -/
noncomputable def mk (a₀ : α) (f : Fin m → α) : PointedTruncatedSym α a₀ m :=
  Quotient.mk (Setoid.ker (pointedModTwoTupleCycle (α := α) (m := m) a₀)) f

/-- `PointedTruncatedSym.mk a₀` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (α := α) (m := m) a₀) := Quotient.mk_surjective

@[elab_as_elim] protected theorem ind {P : PointedTruncatedSym α a₀ m → Prop}
    (h : ∀ f, P (mk a₀ f)) (x : PointedTruncatedSym α a₀ m) : P x := Quotient.ind h x

/-- Distinguished basepoint of `PointedTruncatedSym α a₀ m`. -/
noncomputable def base (a₀ : α) (m : ℕ) : PointedTruncatedSym α a₀ m := mk a₀ (fun _ ↦ a₀)

noncomputable instance : Inhabited (PointedTruncatedSym α a₀ m) := ⟨base a₀ m⟩

/-- The underlying `α →₀ ZMod 2` cycle of an element of `PointedTruncatedSym α a₀ m`. -/
noncomputable def toFinsupp (x : PointedTruncatedSym α a₀ m) : α →₀ ZMod 2 :=
  Quotient.lift (pointedModTwoTupleCycle a₀) (fun _ _ h ↦ h) x

@[simp] theorem toFinsupp_mk (f : Fin m → α) :
    (mk a₀ f).toFinsupp = pointedModTwoTupleCycle a₀ f := by rfl

@[simp] theorem toFinsupp_base : (base a₀ m).toFinsupp = 0 := by
  ext x; by_cases hx : x = a₀
  · subst hx; simp [base]
  · simp [base, pointedModTwoTupleCycle_apply_of_ne hx, modTwoTupleCycle_apply, Ne.symm hx]

@[simp] theorem mk_eq_mk_iff {f g : Fin m → α} :
    mk a₀ f = mk a₀ g ↔ pointedModTwoTupleCycle a₀ f = pointedModTwoTupleCycle a₀ g :=
  Quotient.eq'

/-- `PointedTruncatedSym.toFinsupp` is injective. -/
theorem toFinsupp_injective :
    Function.Injective (toFinsupp (α := α) (a₀ := a₀) (m := m)) := by
  rintro ⟨f⟩ ⟨g⟩ h; exact Quotient.sound h

/-- The finite support `Finset α` of an element of `PointedTruncatedSym α a₀ m`. -/
noncomputable def support (x : PointedTruncatedSym α a₀ m) : Finset α := x.toFinsupp.support

@[simp] theorem support_mk (f : Fin m → α) :
    (mk a₀ f).support = (pointedModTwoTupleCycle a₀ f).support := by rfl

@[simp] theorem support_base : (base a₀ m).support = ∅ := by simp [support]

@[ext] theorem ext {x y : PointedTruncatedSym α a₀ m} (h : x.support = y.support) : x = y :=
  toFinsupp_injective (finsupp_zmod_two_ext_support h)

@[simp] theorem notMem_support_base (x : PointedTruncatedSym α a₀ m) : a₀ ∉ x.support := by
  induction x using PointedTruncatedSym.ind with | h f => simp

/-- Support cardinality of an element of `PointedTruncatedSym α a₀ m` is at most `m`. -/
theorem card_support_le (x : PointedTruncatedSym α a₀ m) : x.support.card ≤ m := by
  induction x using PointedTruncatedSym.ind with
  | h f => exact card_support_pointedModTwoTupleCycle_le a₀ f

private lemma pointedModTwoTupleCycle_finsetPad {s : Finset α} (ha₀ : a₀ ∉ s) (hm : s.card ≤ m) :
    pointedModTwoTupleCycle a₀ (fun i : Fin m ↦ (Fin.addCases (motive := fun _ ↦ α)
      (fun j : Fin s.card ↦ ((Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm j : α))
      (fun _ : Fin (m - s.card) ↦ a₀)) (finCongr (Nat.add_sub_of_le hm).symm i)) =
      ∑ x ∈ s, Finsupp.single x (1 : ZMod 2) := by
  classical
  rw [pointedModTwoTupleCycle_def, modTwoTupleCycle_finsetPad s a₀ hm, Finsupp.filter_add]
  ext y; by_cases hy : y = a₀
  · subst hy; simp only [Finsupp.add_apply, Finsupp.filter_apply, ne_eq, not_true_eq_false,
      ↓reduceIte, add_zero, Finsupp.finsetSum_apply]
    exact (Finset.sum_eq_zero fun z hz ↦ by simp [show z ≠ y from fun h ↦ ha₀ (h ▸ hz)]).symm
  · simp [hy]

/-- Canonical bijection between `PointedTruncatedSym α a₀ m` and finite subsets of `α \ {a₀}`
of cardinality at most `m`. -/
noncomputable def equivFinset :
    PointedTruncatedSym α a₀ m ≃ {s : Finset α // a₀ ∉ s ∧ s.card ≤ m} where
  toFun x := ⟨x.support, x.notMem_support_base, x.card_support_le⟩
  invFun s := mk a₀ fun i : Fin m ↦ (Fin.addCases (motive := fun _ ↦ α)
    (fun j : Fin s.1.card ↦ ((Fintype.equivFinOfCardEq (Fintype.card_coe s.1)).symm j : α))
    (fun _ : Fin (m - s.1.card) ↦ a₀)) (finCongr (Nat.add_sub_of_le s.2.2).symm i)
  left_inv x := by
    ext1; dsimp only; rw [support_mk, pointedModTwoTupleCycle_finsetPad x.notMem_support_base
      x.card_support_le, support_sum_single_zmod_two]
  right_inv s := by
    rcases s with ⟨s, ha₀, hcard⟩; ext1; dsimp only; rw [support_mk,
      pointedModTwoTupleCycle_finsetPad ha₀ hcard, support_sum_single_zmod_two]

/-- Functorial map on `PointedTruncatedSym` induced by a pointed function `h a₀ = b₀`. -/
noncomputable def map {h : α → β} (hab : h a₀ = b₀) :
    PointedTruncatedSym α a₀ m → PointedTruncatedSym β b₀ m :=
  Quotient.map (fun f ↦ h ∘ f) fun f g hfg ↦ by
    change pointedModTwoTupleCycle b₀ (h ∘ f) = pointedModTwoTupleCycle b₀ (h ∘ g)
    rw [pointedModTwoTupleCycle_comp hab, pointedModTwoTupleCycle_comp hab,
      show pointedModTwoTupleCycle a₀ f = pointedModTwoTupleCycle a₀ g from hfg]

@[simp] theorem map_mk {h : α → β} (hab : h a₀ = b₀) (f : Fin m → α) :
    map hab (mk a₀ f) = mk b₀ (h ∘ f) := by rfl

@[simp] theorem map_base {h : α → β} (hab : h a₀ = b₀) :
    map (m := m) hab (base a₀ m) = base b₀ m := by simp [base, Function.comp_def, hab]

@[simp] theorem map_id :
    map (m := m) (rfl : (id : α → α) a₀ = a₀) =
      (id : PointedTruncatedSym α a₀ m → PointedTruncatedSym α a₀ m) := by ext1 ⟨f⟩; rfl

theorem map_comp {h₁ : α → β} {h₂ : β → γ} (h₁₂ : h₁ a₀ = b₀) (h₂₃ : h₂ b₀ = c₀) :
    map (m := m) (show (h₂ ∘ h₁) a₀ = c₀ by simp [h₁₂, h₂₃]) = map h₂₃ ∘ map h₁₂ := by
  ext1 ⟨f⟩; rfl
end Basic

section Topology
variable {α β γ : Type*} {a₀ : α} {b₀ : β} {c₀ : γ} {m : ℕ}
variable [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
/-- Quotient topology on `PointedTruncatedSym α a₀ m` coinduced along `PointedTruncatedSym.mk`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (PointedTruncatedSym α a₀ m) :=
  TopologicalSpace.coinduced (mk a₀) inferInstance

/-- `PointedTruncatedSym.mk a₀` is a topological quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk (α := α) (m := m) a₀) := by
  exact isQuotientMap_quotient_mk'

@[continuity, fun_prop] theorem continuous_mk : Continuous (mk (α := α) (m := m) a₀) := by
  exact continuous_quotient_mk'

@[continuity, fun_prop] theorem continuous_map {h : α → β} (hab : h a₀ = b₀) (hh : Continuous h) :
    Continuous (map (m := m) hab) :=
  isQuotientMap_mk.continuous_iff.mpr
    (continuous_mk.comp (continuous_pi fun i ↦ hh.comp (continuous_apply i)))

/-- Homeomorphism of `PointedTruncatedSym` induced by a pointed homeomorphism `e a₀ = b₀`. -/
noncomputable def homeomorphCongr {e : α ≃ₜ β} (hab : e a₀ = b₀) :
    PointedTruncatedSym α a₀ m ≃ₜ PointedTruncatedSym β b₀ m where
  toFun := map hab; invFun := map (e.symm_apply_eq.mpr hab.symm)
  left_inv x := by induction x using PointedTruncatedSym.ind with | h f => simp [Function.comp_def]
  right_inv y := by induction y using PointedTruncatedSym.ind with | h f => simp [Function.comp_def]
  continuous_toFun := continuous_map hab e.continuous
  continuous_invFun := continuous_map _ e.symm.continuous

@[simp] theorem homeomorphCongr_apply {e : α ≃ₜ β} (hab : e a₀ = b₀)
    (x : PointedTruncatedSym α a₀ m) : homeomorphCongr hab x = map hab x := by rfl

@[simp] theorem homeomorphCongr_symm {e : α ≃ₜ β} (hab : e a₀ = b₀) :
    (homeomorphCongr (m := m) hab).symm = homeomorphCongr (e.symm_apply_eq.mpr hab.symm) := by rfl

@[simp] theorem homeomorphCongr_refl :
    homeomorphCongr (m := m) (rfl : Homeomorph.refl α a₀ = a₀) =
      Homeomorph.refl (PointedTruncatedSym α a₀ m) := by ext1 ⟨f⟩; rfl

@[simp] theorem homeomorphCongr_trans {e₁ : α ≃ₜ β} {e₂ : β ≃ₜ γ}
    (h₁₂ : e₁ a₀ = b₀) (h₂₃ : e₂ b₀ = c₀) :
    homeomorphCongr (m := m) (show (e₁.trans e₂) a₀ = c₀ by simp [h₁₂, h₂₃]) =
      (homeomorphCongr (m := m) h₁₂).trans (homeomorphCongr h₂₃) := by
  ext1 x; induction x using PointedTruncatedSym.ind with | h f => simp [Function.comp_def]

instance instCompactSpace [CompactSpace α] : CompactSpace (PointedTruncatedSym α a₀ m) := by
  exact Quotient.compactSpace
end Topology
end PointedTruncatedSym

/-! ### Closedness of parity kernels and compact Hausdorff separation -/

section Separation
private lemma sum_filter_modTwoTupleCycle {α : Type*} {m : ℕ} (P : α → Prop)
    [DecidablePred P] (f : Fin m → α) :
    ((modTwoTupleCycle f).filter P).sum (fun _ c ↦ c) =
      ∑ i : Fin m, if P (f i) then (1 : ZMod 2) else 0 := by
  classical
  rw [show (modTwoTupleCycle f).filter P =
      ∑ i : Fin m, (Finsupp.single (f i) (1 : ZMod 2)).filter P from by
    rw [modTwoTupleCycle_def]; ext x; by_cases hx : P x <;> simp [hx, Finsupp.finsetSum_apply],
    Finsupp.sum_finsetSum _ _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : P (f i) <;> simp [show (Finsupp.single (f i) (1 : ZMod 2)).filter P =
    if P (f i) then Finsupp.single (f i) 1 else 0 from
      Finsupp.ext fun x ↦ by by_cases hx : x = f i <;> simp [hx, hi], hi]

private lemma isClosed_ker_filter_finset {α : Type*} [TopologicalSpace α] [T2Space α]
    [DecidableEq α] {m : ℕ} (A : Finset α) :
    IsClosed {p : (Fin m → α) × (Fin m → α) |
      (modTwoTupleCycle p.1).filter (· ∉ A) = (modTwoTupleCycle p.2).filter (· ∉ A)} := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; rintro ⟨f, g⟩ hne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : α,
      (modTwoTupleCycle f).filter (· ∉ A) x₀ ≠ (modTwoTupleCycle g).filter (· ∉ A) x₀ := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  have hx₀A : x₀ ∉ A := fun hmem ↦ hx₀ (by simp [hmem])
  obtain ⟨U, V, hU, hV, hxU, hSV, hUV⟩ := SeparatedNhds.of_singleton_finset
    (Finset.notMem_erase x₀ _ : x₀ ∉ (A ∪ Finset.univ.image f ∪ Finset.univ.image g).erase x₀)
  refine ⟨(Set.pi Set.univ fun i ↦ if f i = x₀ then U else V) ×ˢ
      (Set.pi Set.univ fun j ↦ if g j = x₀ then U else V), ?_,
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ by split_ifs <;> assumption).prod
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ by split_ifs <;> assumption),
    ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩⟩
  · rintro ⟨f', g'⟩ ⟨hf', hg'⟩ heq; apply hx₀
    have hdrop (u : Fin m → α) : ((modTwoTupleCycle u).filter (· ∉ A)).filter (· ∈ U) =
        (modTwoTupleCycle u).filter (· ∈ U) := by
      ext y; by_cases hy : y ∈ U
      · simp [hy, show y ∉ A from fun hA ↦ Set.disjoint_left.mp hUV hy (hSV (Finset.mem_coe.mpr
          (Finset.mem_erase.mpr ⟨fun h ↦ hx₀A (h ▸ hA),
            Finset.mem_union_left _ (Finset.mem_union_left _ hA)⟩)))]
      · simp [hy]
    have hsum_eq := congrArg (fun c : α →₀ ZMod 2 ↦ (c.filter (· ∈ U)).sum fun _ v ↦ v) heq
    dsimp only at hsum_eq
    rw [hdrop f', hdrop g', sum_filter_modTwoTupleCycle, sum_filter_modTwoTupleCycle] at hsum_eq
    have miff (u u' : Fin m → α) (hu : ∀ k ∈ Set.univ, u' k ∈ if u k = x₀ then U else V)
        (k : Fin m) : u' k ∈ U ↔ u k = x₀ := by
      have hm := hu k (Set.mem_univ k); by_cases huk : u k = x₀
      · simp only [huk, ↓reduceIte] at hm; exact iff_of_true hm huk
      · simp only [huk, ↓reduceIte] at hm; exact iff_of_false (Set.disjoint_right.mp hUV hm) huk
    simp_rw [miff f f' hf', miff g g' hg'] at hsum_eq
    simp only [Finsupp.filter_apply, hx₀A, not_false_eq_true, ↓reduceIte, modTwoTupleCycle_apply]
    convert hsum_eq
  · by_cases hfi : f i = x₀ <;> simp only [hfi, ↓reduceIte]
    · exact hxU rfl
    · exact hSV <| Finset.mem_coe.mpr <| Finset.mem_erase.mpr ⟨hfi, Finset.mem_union_left _ <|
        Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩
  · by_cases hgj : g j = x₀ <;> simp only [hgj, ↓reduceIte]
    · exact hxU rfl
    · exact hSV <| Finset.mem_coe.mpr <| Finset.mem_erase.mpr ⟨hgj, Finset.mem_union_right _ <|
        Finset.mem_image_of_mem g (Finset.mem_univ j)⟩

/-- Over a Hausdorff space `α`, the kernel equivalence relation of `modTwoTupleCycle` is closed
in `(Fin m → α) × (Fin m → α)`. -/
theorem isClosed_ker_modTwoTupleCycle {α : Type*} [TopologicalSpace α] [T2Space α] {m : ℕ} :
    IsClosed {p : (Fin m → α) × (Fin m → α) | modTwoTupleCycle p.1 = modTwoTupleCycle p.2} := by
  classical
  convert isClosed_ker_filter_finset (α := α) (m := m) ∅ using 2; simp [Finsupp.ext_iff]

/-- Over a Hausdorff space `α`, the kernel equivalence relation of `pointedModTwoTupleCycle a₀`
is closed in `(Fin m → α) × (Fin m → α)`. -/
theorem isClosed_ker_pointedModTwoTupleCycle {α : Type*} [TopologicalSpace α] [T2Space α]
    {a₀ : α} {m : ℕ} :
    IsClosed {p : (Fin m → α) × (Fin m → α) |
      pointedModTwoTupleCycle a₀ p.1 = pointedModTwoTupleCycle a₀ p.2} := by
  classical
  convert isClosed_ker_filter_finset (α := α) (m := m) {a₀} using 2
  simp [pointedModTwoTupleCycle_def]

private lemma isClosedMap_quotientMk_of_isClosed_rel {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (s : Setoid X) (hs : IsClosed {p : X × X | s p.1 p.2}) :
    IsClosedMap (Quotient.mk s) := by
  intro C hC; rw [← (isQuotientMap_quotient_mk' (s := s)).isClosed_preimage]
  rw [show Quotient.mk' ⁻¹' (Quotient.mk s '' C) =
      Prod.snd '' ({p : X × X | s p.1 p.2} ∩ (C ×ˢ Set.univ)) from by
    ext y; simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_prod, Set.mem_univ, and_true, Prod.exists]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, y, ⟨Quotient.exact hxy, hx⟩, rfl⟩,
      fun ⟨x, _, ⟨hxy', hx⟩, h⟩ ↦ ⟨x, hx, h ▸ Quotient.sound hxy'⟩⟩]
  exact ((hs.inter (hC.prod isClosed_univ)).isCompact.image continuous_snd).isClosed

private lemma t2Space_quotient_of_isClosed_rel {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (s : Setoid X) (hs : IsClosed {p : X × X | s p.1 p.2}) :
    T2Space (Quotient s) := by
  have hclosed := isClosedMap_quotientMk_of_isClosed_rel s hs; rw [t2Space_iff]; rintro ⟨x⟩ ⟨y⟩ hxy
  obtain ⟨W₁, W₂, hW₁, hW₂, hFW₁, hFW₂, hWdisj⟩ := normal_separation
    (hs.preimage (continuous_const.prodMk continuous_id))
    (hs.preimage (continuous_const.prodMk continuous_id))
    (Set.disjoint_iff.mpr fun _ ⟨hz₁, hz₂⟩ ↦ hxy (Quotient.sound (s.trans hz₁ (s.symm hz₂))))
  refine ⟨(Quotient.mk s '' W₁ᶜ)ᶜ, (Quotient.mk s '' W₂ᶜ)ᶜ,
    (hclosed _ hW₁.isClosed_compl).isOpen_compl, (hclosed _ hW₂.isClosed_compl).isOpen_compl,
    fun ⟨z, hz, hzx⟩ ↦ hz (hFW₁ (Quotient.exact hzx.symm)),
    fun ⟨z, hz, hzy⟩ ↦ hz (hFW₂ (Quotient.exact hzy.symm)), Set.disjoint_iff.mpr ?_⟩
  refine Quotient.ind fun z hz ↦ Set.disjoint_left.mp hWdisj
    (by by_contra h; exact hz.1 ⟨z, h, rfl⟩) (by by_contra h; exact hz.2 ⟨z, h, rfl⟩)

/-- Over a compact Hausdorff space `α`, `TruncatedSym.mk` is a closed quotient map. -/
theorem TruncatedSym.isClosedMap_mk {α : Type*} [TopologicalSpace α] [CompactSpace α] [T2Space α]
    {m : ℕ} : IsClosedMap (TruncatedSym.mk (α := α) (m := m)) := by
  exact isClosedMap_quotientMk_of_isClosed_rel _ isClosed_ker_modTwoTupleCycle

/-- Over a compact Hausdorff space `α`, `PointedTruncatedSym.mk a₀` is a closed quotient map. -/
theorem PointedTruncatedSym.isClosedMap_mk {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [T2Space α] {a₀ : α} {m : ℕ} : IsClosedMap (PointedTruncatedSym.mk (α := α) (m := m) a₀) := by
  exact isClosedMap_quotientMk_of_isClosed_rel _ isClosed_ker_pointedModTwoTupleCycle

/-- Over a compact Hausdorff space `α`, `TruncatedSym α m` is Hausdorff. -/
noncomputable instance TruncatedSym.instT2Space {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [T2Space α] {m : ℕ} : T2Space (TruncatedSym α m) := by
  exact t2Space_quotient_of_isClosed_rel _ isClosed_ker_modTwoTupleCycle

/-- Over a compact Hausdorff space `α`, `PointedTruncatedSym α a₀ m` is Hausdorff. -/
noncomputable instance PointedTruncatedSym.instT2Space {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [T2Space α] {a₀ : α} {m : ℕ} : T2Space (PointedTruncatedSym α a₀ m) := by
  exact t2Space_quotient_of_isClosed_rel _ isClosed_ker_pointedModTwoTupleCycle
end Separation

/-! ### Even-degree pointed equivalence and low-degree homeomorphisms -/

section EvenAndLowDegree
/-- Canonical homeomorphism `TruncatedSym α (2 * k) ≃ₜ PointedTruncatedSym α a₀ (2 * k)` in even
degree, induced by the identity on `Fin (2 * k) → α`. -/
noncomputable def TruncatedSym.evenHomeomorphPointed (α : Type*) [TopologicalSpace α] (a₀ : α)
    (k : ℕ) : TruncatedSym α (2 * k) ≃ₜ PointedTruncatedSym α a₀ (2 * k) where
  toFun := Quotient.lift (PointedTruncatedSym.mk a₀) fun f g h ↦ Quotient.sound
    ((modTwoTupleCycle_eq_iff_pointedModTwoTupleCycle_eq_of_even (even_two_mul k) a₀ f g).mp h)
  invFun := Quotient.lift TruncatedSym.mk fun f g h ↦ Quotient.sound
    ((modTwoTupleCycle_eq_iff_pointedModTwoTupleCycle_eq_of_even (even_two_mul k) a₀ f g).mpr h)
  left_inv x := by induction x using TruncatedSym.ind with | h f => rfl
  right_inv y := by induction y using PointedTruncatedSym.ind with | h f => rfl
  continuous_toFun := (TruncatedSym.isQuotientMap_mk (α := α) (m := 2 * k)).continuous_iff.mpr
    PointedTruncatedSym.continuous_mk
  continuous_invFun := (PointedTruncatedSym.isQuotientMap_mk (α := α) (a₀ := a₀)
    (m := 2 * k)).continuous_iff.mpr TruncatedSym.continuous_mk

@[simp] theorem TruncatedSym.evenHomeomorphPointed_mk {α : Type*} [TopologicalSpace α] (a₀ : α)
    (k : ℕ) (f : Fin (2 * k) → α) :
    TruncatedSym.evenHomeomorphPointed α a₀ k (TruncatedSym.mk f) =
      PointedTruncatedSym.mk a₀ f := by rfl

@[simp] theorem TruncatedSym.evenHomeomorphPointed_symm_mk {α : Type*} [TopologicalSpace α]
    (a₀ : α) (k : ℕ) (f : Fin (2 * k) → α) :
    (TruncatedSym.evenHomeomorphPointed α a₀ k).symm (PointedTruncatedSym.mk a₀ f) =
      TruncatedSym.mk f := by rfl

/-- Canonical homeomorphism `TruncatedSym α 0 ≃ₜ PUnit`. -/
noncomputable def TruncatedSym.zeroHomeomorph (α : Type*) [TopologicalSpace α] :
    TruncatedSym α 0 ≃ₜ PUnit where
  toFun _ := PUnit.unit; invFun _ := TruncatedSym.mk Fin.elim0
  left_inv x := by induction x using TruncatedSym.ind with
    | h f => dsimp only; congr 1; funext i; exact Fin.elim0 i
  right_inv _ := rfl; continuous_toFun := continuous_const; continuous_invFun := continuous_const

@[simp] theorem TruncatedSym.zeroHomeomorph_apply {α : Type*} [TopologicalSpace α]
    (x : TruncatedSym α 0) : TruncatedSym.zeroHomeomorph α x = PUnit.unit := by rfl

@[simp] theorem TruncatedSym.zeroHomeomorph_symm_apply {α : Type*} [TopologicalSpace α]
    (u : PUnit) : (TruncatedSym.zeroHomeomorph α).symm u = TruncatedSym.mk Fin.elim0 := by rfl

/-- Canonical homeomorphism `TruncatedSym α 1 ≃ α` (`α ≃ₜ TruncatedSym α 1`). -/
noncomputable def TruncatedSym.oneHomeomorph (α : Type*) [TopologicalSpace α] :
    α ≃ₜ TruncatedSym α 1 where
  toFun a := TruncatedSym.mk (fun _ ↦ a)
  invFun := Quotient.lift (fun f ↦ f 0) fun f g h ↦ by
    by_contra hne; have h0 := congrArg (fun c : α →₀ ZMod 2 ↦ c (f 0)) h.symm
    classical
    rw [modTwoTupleCycle_apply, modTwoTupleCycle_apply, Fin.sum_univ_one, Fin.sum_univ_one] at h0
    simp [Ne.symm hne] at h0
  left_inv _ := rfl
  right_inv x := by induction x using TruncatedSym.ind with
    | h f => dsimp only; congr 1; funext i; rw [Fin.fin_one_eq_zero i]; rfl
  continuous_toFun := TruncatedSym.continuous_mk.comp (continuous_pi fun _ ↦ continuous_id)
  continuous_invFun :=
    (TruncatedSym.isQuotientMap_mk (α := α) (m := 1)).continuous_iff.mpr (continuous_apply 0)

@[simp] theorem TruncatedSym.oneHomeomorph_apply {α : Type*} [TopologicalSpace α] (a : α) :
    TruncatedSym.oneHomeomorph α a = TruncatedSym.mk (fun _ ↦ a) := by rfl

@[simp] theorem TruncatedSym.oneHomeomorph_symm_mk {α : Type*} [TopologicalSpace α]
    (f : Fin 1 → α) : (TruncatedSym.oneHomeomorph α).symm (TruncatedSym.mk f) = f 0 := by rfl

/-- Canonical homeomorphism `PointedTruncatedSym α a₀ 0 ≃ₜ PUnit`. -/
noncomputable def PointedTruncatedSym.zeroHomeomorph (α : Type*) [TopologicalSpace α] (a₀ : α) :
    PointedTruncatedSym α a₀ 0 ≃ₜ PUnit :=
  (TruncatedSym.evenHomeomorphPointed α a₀ 0).symm.trans (TruncatedSym.zeroHomeomorph α)

@[simp] theorem PointedTruncatedSym.zeroHomeomorph_apply {α : Type*} [TopologicalSpace α]
    (a₀ : α) (x : PointedTruncatedSym α a₀ 0) :
    PointedTruncatedSym.zeroHomeomorph α a₀ x = PUnit.unit := by rfl

@[simp] theorem PointedTruncatedSym.zeroHomeomorph_symm_apply {α : Type*} [TopologicalSpace α]
    (a₀ : α) (u : PUnit) :
    (PointedTruncatedSym.zeroHomeomorph α a₀).symm u = PointedTruncatedSym.base a₀ 0 := by
  change PointedTruncatedSym.mk a₀ Fin.elim0 = PointedTruncatedSym.mk a₀ (fun _ ↦ a₀)
  congr 1; funext i; exact Fin.elim0 i

/-- Canonical homeomorphism `α ≃ₜ PointedTruncatedSym α a₀ 1`. -/
noncomputable def PointedTruncatedSym.oneHomeomorph (α : Type*) [TopologicalSpace α] (a₀ : α) :
    α ≃ₜ PointedTruncatedSym α a₀ 1 where
  toFun a := PointedTruncatedSym.mk a₀ (fun _ ↦ a)
  invFun := Quotient.lift (fun f ↦ f 0) fun f g h ↦ by
    by_contra hne; have hc : pointedModTwoTupleCycle a₀ f = pointedModTwoTupleCycle a₀ g := h
    by_cases hf : f 0 = a₀
    · have hg : g 0 ≠ a₀ := fun hg ↦ hne (hf.trans hg.symm)
      have h0 := congrArg (fun c : α →₀ ZMod 2 ↦ c (g 0)) hc; classical
      rw [pointedModTwoTupleCycle_apply_of_ne hg, pointedModTwoTupleCycle_apply_of_ne hg,
        modTwoTupleCycle_apply, modTwoTupleCycle_apply, Fin.sum_univ_one, Fin.sum_univ_one] at h0
      simp [hf, Ne.symm hg] at h0
    · have h0 := congrArg (fun c : α →₀ ZMod 2 ↦ c (f 0)) hc; classical
      rw [pointedModTwoTupleCycle_apply_of_ne hf, pointedModTwoTupleCycle_apply_of_ne hf,
        modTwoTupleCycle_apply, modTwoTupleCycle_apply, Fin.sum_univ_one, Fin.sum_univ_one] at h0
      simp [Ne.symm hne] at h0
  left_inv _ := rfl
  right_inv x := by induction x using PointedTruncatedSym.ind with
    | h f => dsimp only; congr 1; funext i; rw [Fin.fin_one_eq_zero i]; rfl
  continuous_toFun := PointedTruncatedSym.continuous_mk.comp (continuous_pi fun _ ↦ continuous_id)
  continuous_invFun := (PointedTruncatedSym.isQuotientMap_mk (α := α) (a₀ := a₀)
    (m := 1)).continuous_iff.mpr (continuous_apply 0)

@[simp] theorem PointedTruncatedSym.oneHomeomorph_apply {α : Type*} [TopologicalSpace α]
    (a₀ a : α) : PointedTruncatedSym.oneHomeomorph α a₀ a =
      PointedTruncatedSym.mk a₀ (fun _ ↦ a) := by
  rfl

@[simp] theorem PointedTruncatedSym.oneHomeomorph_symm_mk {α : Type*} [TopologicalSpace α]
    (a₀ : α) (f : Fin 1 → α) :
    (PointedTruncatedSym.oneHomeomorph α a₀).symm (PointedTruncatedSym.mk a₀ f) = f 0 := by rfl
end EvenAndLowDegree

/-! ### Functorial homotopies, contractibility, and strong deformation retractions -/

section HomotopyAndDeformationRetract
variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {m : ℕ}

/-- Lift `H : C(unitInterval × α, β)` to `C(unitInterval × TruncatedSym α m, TruncatedSym β m)`.
-/
noncomputable def TruncatedSym.homotopyMap (H : C(unitInterval × α, β)) :
    C(unitInterval × TruncatedSym α m, TruncatedSym β m) where
  toFun p := TruncatedSym.map (fun a ↦ H (p.1, a)) p.2
  continuous_toFun := TruncatedSym.isQuotientMap_mk.continuous_lift_prod_right
    (TruncatedSym.continuous_mk.comp (continuous_pi fun i ↦ H.continuous.comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))))

@[simp] theorem TruncatedSym.homotopyMap_apply (H : C(unitInterval × α, β)) (t : unitInterval)
    (f : Fin m → α) :
    TruncatedSym.homotopyMap H (t, TruncatedSym.mk f) =
      TruncatedSym.mk (fun i ↦ H (t, f i)) := by rfl

/-- Lift a pointed homotopy `H : C(unitInterval × α, β)` (`∀ t, H (t, a₀) = b₀`) to
`C(unitInterval × PointedTruncatedSym α a₀ m, PointedTruncatedSym β b₀ m)`. -/
noncomputable def PointedTruncatedSym.homotopyMap {a₀ : α} {b₀ : β} (H : C(unitInterval × α, β))
    (hH : ∀ t : unitInterval, H (t, a₀) = b₀) :
    C(unitInterval × PointedTruncatedSym α a₀ m, PointedTruncatedSym β b₀ m) where
  toFun p := PointedTruncatedSym.map (h := fun a ↦ H (p.1, a)) (hH p.1) p.2
  continuous_toFun := PointedTruncatedSym.isQuotientMap_mk.continuous_lift_prod_right
    (PointedTruncatedSym.continuous_mk.comp (continuous_pi fun i ↦ H.continuous.comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))))

@[simp] theorem PointedTruncatedSym.homotopyMap_apply {a₀ : α} {b₀ : β}
    (H : C(unitInterval × α, β)) (hH : ∀ t : unitInterval, H (t, a₀) = b₀) (t : unitInterval)
    (f : Fin m → α) : PointedTruncatedSym.homotopyMap H hH (t, PointedTruncatedSym.mk a₀ f) =
      PointedTruncatedSym.mk b₀ (fun i ↦ H (t, f i)) := by rfl

/-- If `α` is contractible, then `TruncatedSym α m` is contractible for every `m : ℕ`. -/
instance TruncatedSym.instContractibleSpace [ContractibleSpace α] :
    ContractibleSpace (TruncatedSym α m) := by
  obtain ⟨a₀, ⟨H⟩⟩ := id_nullhomotopic α; rw [contractible_iff_id_nullhomotopic]
  exact ⟨TruncatedSym.mk (fun _ ↦ a₀), ⟨{
    toContinuousMap := TruncatedSym.homotopyMap H.toContinuousMap
    map_zero_left x := by induction x using TruncatedSym.ind with | h f => simp [H.apply_zero]
    map_one_left x := by induction x using TruncatedSym.ind with | h f => simp [H.apply_one] }⟩⟩

/-- If `α` admits a strong deformation retraction onto `{a₀}`, then `TruncatedSym α m` strongly
deformation retracts onto `{TruncatedSym.mk (fun _ ↦ a₀)}`. -/
theorem TruncatedSym.strongDeformationRetract_singleton {a₀ : α}
    (H : (ContinuousMap.id α).HomotopyRel (.const α a₀) {a₀}) :
    ∃ r : C(TruncatedSym α m, ({TruncatedSym.mk (fun _ ↦ a₀)} : Set (TruncatedSym α m))),
      (∀ x : ({TruncatedSym.mk (fun _ ↦ a₀)} : Set (TruncatedSym α m)), r x = x) ∧
        Nonempty ((ContinuousMap.id (TruncatedSym α m)).HomotopyRel
          ((ContinuousMap.subtypeVal _).comp r) {TruncatedSym.mk (fun _ ↦ a₀)}) :=
  let G : (ContinuousMap.id (TruncatedSym α m)).HomotopyRel
      (.const (TruncatedSym α m) (TruncatedSym.mk (fun _ ↦ a₀)))
      {TruncatedSym.mk (fun _ ↦ a₀)} := {
    toContinuousMap := TruncatedSym.homotopyMap H.toContinuousMap
    map_zero_left := fun x ↦ by induction x using TruncatedSym.ind with | h f => simp
    map_one_left := fun x ↦ by induction x using TruncatedSym.ind with | h f => simp
    prop' := fun t x hx ↦ by
      rw [Set.mem_singleton_iff] at hx; subst hx
      exact congrArg TruncatedSym.mk (funext fun _ ↦ H.eq_fst t (Set.mem_singleton a₀)) }
  _root_.TauCeti.exists_strong_deformation_retraction_of_homotopy G.continuous
    G.map_zero_left (fun x ↦ by simpa using G.apply_one x) (fun t x hx ↦ G.eq_fst t hx)

/-- Lift `(ContinuousMap.id α).HomotopyRel (.const α a₀) {a₀}` to `PointedTruncatedSym α a₀ m`.
-/
noncomputable def PointedTruncatedSym.homotopyRelBase {a₀ : α}
    (H : (ContinuousMap.id α).HomotopyRel (.const α a₀) {a₀}) :
    (ContinuousMap.id (PointedTruncatedSym α a₀ m)).HomotopyRel
      (.const (PointedTruncatedSym α a₀ m) (PointedTruncatedSym.base a₀ m))
      {PointedTruncatedSym.base a₀ m} where
  toContinuousMap :=
    PointedTruncatedSym.homotopyMap H.toContinuousMap fun t ↦ H.eq_fst t (Set.mem_singleton a₀)
  map_zero_left x := by induction x using PointedTruncatedSym.ind with
    | h f => exact congrArg (PointedTruncatedSym.mk a₀) (funext fun i ↦ H.apply_zero (f i))
  map_one_left x := by induction x using PointedTruncatedSym.ind with
    | h f => exact congrArg (PointedTruncatedSym.mk a₀) (funext fun i ↦ H.apply_one (f i))
  prop' t x hx := by
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact congrArg (PointedTruncatedSym.mk a₀) (funext fun _ ↦ H.eq_fst t (Set.mem_singleton a₀))

/-- If `α` admits a strong deformation retraction onto `{a₀}`, then `PointedTruncatedSym α a₀ m`
strongly deformation retracts onto `{PointedTruncatedSym.base a₀ m}`. -/
theorem PointedTruncatedSym.strongDeformationRetract_base {a₀ : α}
    (H : (ContinuousMap.id α).HomotopyRel (.const α a₀) {a₀}) :
    ∃ r : C(PointedTruncatedSym α a₀ m,
        ({PointedTruncatedSym.base a₀ m} : Set (PointedTruncatedSym α a₀ m))),
      (∀ x : ({PointedTruncatedSym.base a₀ m} : Set (PointedTruncatedSym α a₀ m)), r x = x) ∧
        Nonempty ((ContinuousMap.id (PointedTruncatedSym α a₀ m)).HomotopyRel
          ((ContinuousMap.subtypeVal _).comp r) {PointedTruncatedSym.base a₀ m}) :=
  let G := PointedTruncatedSym.homotopyRelBase (m := m) H
  _root_.TauCeti.exists_strong_deformation_retraction_of_homotopy G.continuous
    G.map_zero_left (fun x ↦ by simpa using G.apply_one x) (fun t x hx ↦ G.eq_fst t hx)

/-- If `α` admits a strong deformation retraction onto `{a₀}`, then `PointedTruncatedSym α a₀ m`
is contractible for every `m : ℕ`. -/
theorem PointedTruncatedSym.contractibleSpace_of_homotopyRel {a₀ : α}
    (H : Nonempty ((ContinuousMap.id α).HomotopyRel (.const α a₀) {a₀})) :
    ContractibleSpace (PointedTruncatedSym α a₀ m) := by
  obtain ⟨h⟩ := H; rw [contractible_iff_id_nullhomotopic]
  exact ⟨PointedTruncatedSym.base a₀ m,
    ⟨(PointedTruncatedSym.homotopyRelBase (m := m) h).toHomotopy⟩⟩

/-- Straight-line strong deformation retraction `H(t, s) = (1 - t) * s` of `unitInterval`
onto `{0}`. -/
def unitInterval.homotopyRelZero :
    (ContinuousMap.id unitInterval).HomotopyRel (.const unitInterval 0) {0} where
  toFun p := unitInterval.symm p.1 * p.2
  continuous_toFun := continuous_induced_rng.mpr ((continuous_subtype_val.comp
    (unitInterval.continuous_symm.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd))
  map_zero_left _ := by ext; simp
  map_one_left _ := by ext; simp
  prop' t s hs := by rw [Set.mem_singleton_iff] at hs; subst hs; ext; simp

/-- `TruncatedSym unitInterval m` strongly deformation retracts onto `{mk (fun _ ↦ 0)}`. -/
theorem TruncatedSym.unitInterval_strongDeformationRetract (m : ℕ) :
    ∃ r : C(TruncatedSym unitInterval m, ({TruncatedSym.mk (fun _ ↦ (0 : unitInterval))} :
        Set (TruncatedSym unitInterval m))),
      (∀ x : ({TruncatedSym.mk (fun _ ↦ (0 : unitInterval))} :
          Set (TruncatedSym unitInterval m)), r x = x) ∧
        Nonempty ((ContinuousMap.id (TruncatedSym unitInterval m)).HomotopyRel
          ((ContinuousMap.subtypeVal _).comp r) {TruncatedSym.mk (fun _ ↦ (0 : unitInterval))}) :=
  TruncatedSym.strongDeformationRetract_singleton unitInterval.homotopyRelZero

/-- `PointedTruncatedSym unitInterval 0 m` strongly deformation retracts onto `{base 0 m}`. -/
theorem PointedTruncatedSym.unitInterval_strongDeformationRetract (m : ℕ) :
    ∃ r : C(PointedTruncatedSym unitInterval 0 m, ({PointedTruncatedSym.base (0 : unitInterval) m} :
        Set (PointedTruncatedSym unitInterval 0 m))),
      (∀ x : ({PointedTruncatedSym.base (0 : unitInterval) m} :
          Set (PointedTruncatedSym unitInterval 0 m)), r x = x) ∧
        Nonempty ((ContinuousMap.id (PointedTruncatedSym unitInterval 0 m)).HomotopyRel
          ((ContinuousMap.subtypeVal _).comp r) {PointedTruncatedSym.base (0 : unitInterval) m}) :=
  PointedTruncatedSym.strongDeformationRetract_base unitInterval.homotopyRelZero

/-- `PointedTruncatedSym unitInterval 0 m` is contractible for every `m : ℕ`. -/
noncomputable instance PointedTruncatedSym.instContractibleSpaceUnitInterval (m : ℕ) :
    ContractibleSpace (PointedTruncatedSym unitInterval 0 m) :=
  PointedTruncatedSym.contractibleSpace_of_homotopyRel ⟨unitInterval.homotopyRelZero⟩
end HomotopyAndDeformationRetract

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
/-- Whenever `α` is nontrivial, `TruncatedSym α 1` is nontrivial. -/
instance instNontrivialTruncatedSymOne {α : Type*} [Nontrivial α] :
    Nontrivial (TruncatedSym α 1) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨⟨TruncatedSym.mk (fun _ ↦ a), TruncatedSym.mk (fun _ ↦ b), fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun c : α →₀ ZMod 2 ↦ c a) (TruncatedSym.mk_eq_mk_iff.mp h)
  classical simp [modTwoTupleCycle_apply, hab.symm] at h0

/-- Whenever `α` is nontrivial, `TruncatedSym α 2` is nontrivial. -/
instance instNontrivialTruncatedSymTwo {α : Type*} [Nontrivial α] :
    Nontrivial (TruncatedSym α 2) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨⟨TruncatedSym.mk ![a, b], TruncatedSym.mk ![a, a], fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun c : α →₀ ZMod 2 ↦ c b) (TruncatedSym.mk_eq_mk_iff.mp h)
  classical rw [modTwoTupleCycle_apply, modTwoTupleCycle_apply, Fin.sum_univ_two,
    Fin.sum_univ_two] at h0; simp [hab] at h0

/-- Whenever `α` is nontrivial and `m ≠ 0`, `PointedTruncatedSym α a₀ m` is nontrivial. -/
instance instNontrivialPointedTruncatedSymPos {α : Type*} [Nontrivial α] (a₀ : α) (m : ℕ)
    [NeZero m] : Nontrivial (PointedTruncatedSym α a₀ m) := by
  obtain ⟨b, hb⟩ := exists_ne a₀; let f : Fin m → α := fun i ↦ if i = 0 then b else a₀
  refine ⟨⟨PointedTruncatedSym.mk a₀ f, PointedTruncatedSym.base a₀ m, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun c : α →₀ ZMod 2 ↦ c b) (PointedTruncatedSym.mk_eq_mk_iff.mp h)
  classical
  rw [pointedModTwoTupleCycle_apply_of_ne hb, pointedModTwoTupleCycle_apply_of_ne hb,
    modTwoTupleCycle_apply, modTwoTupleCycle_apply,
    Finset.sum_eq_single (0 : Fin m) (fun i _ hi ↦ by simp [f, hi, hb.symm])
      (fun hm' ↦ False.elim (hm' (Finset.mem_univ _)))] at h0
  simp [f, hb.symm] at h0

/-- Explicit parity-support witness on `Bool`. -/
private theorem truncatedSym_bool_triple_witness :
    (TruncatedSym.mk (![true, true, false] : Fin 3 → Bool)).support = {false} ∧
      PointedTruncatedSym.mk false (![true, true, false] : Fin 3 → Bool) =
        PointedTruncatedSym.base false 3 := by
  classical constructor
  · rw [TruncatedSym.support_mk]; ext b
    rw [Finsupp.mem_support_iff, modTwoTupleCycle_apply, Fin.sum_univ_three]
    cases b <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]
  · rw [PointedTruncatedSym.base, PointedTruncatedSym.mk_eq_mk_iff]; ext b
    rw [pointedModTwoTupleCycle_apply, pointedModTwoTupleCycle_apply, modTwoTupleCycle_apply,
      modTwoTupleCycle_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    cases b <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]

/-- Sharpness witness for `[Nonempty α]` in `TruncatedSym.equivFinset`. -/
theorem TruncatedSym.not_equivFinset_empty_two :
    IsEmpty (TruncatedSym Empty 2 ≃
      {s : Finset Empty // s.card ≤ 2 ∧ (s.card : ZMod 2) = (2 : ZMod 2)}) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨f, _⟩ := TruncatedSym.mk_surjective (e.symm ⟨∅, by decide⟩); exact Empty.elim (f 0)
end Witnesses

end PaperLib
