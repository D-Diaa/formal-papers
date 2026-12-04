module

public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.Arithmetic
public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.TorsionFreeBenign

import PaperLib.GroupTheory.GraphOfGroups.TorsionFree
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import Mathlib.NumberTheory.SumFourSquares

/-!
# Arithmetic of Torsion-Free Benign Sets for Higman's Embedding Theorem

Refinement of benign-set arithmetic on `Fin m → ℤ` inside
`HigmanBase m := Multiplicative ℤ ∗ (Fin m → Multiplicative ℤ)` preserving `IsMulTorsionFree`.
Since `HigmanBase m` is torsion-free (`HigmanEmbedding.isMulTorsionFree_higmanBase`), every
set-theoretic and arithmetic closure operation used in Higman's construction preserves
`HigmanEmbedding.IsBenignSetTorsionFree`, yielding torsion-free benignness of multiplication,
squaring, coordinate non-negativity, strict positivity, and affine hyperplanes.

## Main declarations

* `HigmanEmbedding.isMulTorsionFree_higmanBase`: `HigmanBase m` is torsion-free for every `m : ℕ`.
* `HigmanEmbedding.IsBenignSetTorsionFree`, `HigmanEmbedding.isBenignSetTorsionFree_def`,
  `HigmanEmbedding.isBenignSetTorsionFree_iff`.
* `HigmanEmbedding.IsBenignSetTorsionFree.{empty,singleton,of_finite,union,inter,image_addEquiv,
  preimage_addEquiv,translate,add_zsmul,snoc_zero,of_snoc_zero,cylinder,exists_last,univ}`.
* `HigmanEmbedding.isBenignSetTorsionFree_mul`, `HigmanEmbedding.isBenignSetTorsionFree_sq`,
  `HigmanEmbedding.isBenignSetTorsionFree_nonneg_one`,
  `HigmanEmbedding.IsBenignSetTorsionFree.{coord_nonneg,coord_pos,coord_eq}`.
-/

public section

open scoped Monoid.Coprod

namespace HigmanEmbedding

section TorsionFreeBase

private lemma isMulTorsionFree_pi_mint (m : ℕ) :
    IsMulTorsionFree (Fin m → Multiplicative ℤ) :=
  IsMulTorsionFree.of_not_isOfFinOrder fun f hne hfin ↦ by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact hne (funext fun i ↦ (pow_eq_one_iff_left hn.ne').mp (congrFun hpow i))

/-- `HigmanBase m = Multiplicative ℤ ∗ (Fin m → Multiplicative ℤ)` is torsion-free for every
`m : ℕ`. -/
theorem isMulTorsionFree_higmanBase (m : ℕ) : IsMulTorsionFree (HigmanBase m) := by
  have : IsMulTorsionFree (Fin m → Multiplicative ℤ) := isMulTorsionFree_pi_mint m
  exact Monoid.Coprod.isMulTorsionFree

end TorsionFreeBase

section BenignSetTFDef

/-- A subset `X ⊆ (Fin m → ℤ)` is **torsion-free benign** if `conjSubgroup m X` is
torsion-free benign in `HigmanBase m`. -/
@[expose] def IsBenignSetTorsionFree {m : ℕ} (X : Set (Fin m → ℤ)) : Prop :=
  (conjSubgroup m X).IsBenignTorsionFree

/-- Definitional unfolding of `HigmanEmbedding.IsBenignSetTorsionFree`. -/
lemma isBenignSetTorsionFree_def {m : ℕ} (X : Set (Fin m → ℤ)) :
    IsBenignSetTorsionFree X = (conjSubgroup m X).IsBenignTorsionFree := rfl

/-- Characterization of `HigmanEmbedding.IsBenignSetTorsionFree`. -/
@[simp, grind =]
lemma isBenignSetTorsionFree_iff {m : ℕ} (X : Set (Fin m → ℤ)) :
    IsBenignSetTorsionFree X ↔ (conjSubgroup m X).IsBenignTorsionFree := Iff.rfl

end BenignSetTFDef

section BenignSetTFAlgebra

private lemma conjSubgroup_map_eq_tf {m n : ℕ} (f : HigmanBase m →* HigmanBase n)
    (g : (Fin m → ℤ) → (Fin n → ℤ)) (h : ∀ v, f (conjC m v) = conjC n (g v))
    (X : Set (Fin m → ℤ)) : (conjSubgroup m X).map f = conjSubgroup n (g '' X) := by
  rw [conjSubgroup_def, conjSubgroup_def, MonoidHom.map_closure, ← Set.image_comp,
    ← Set.image_comp]
  congr 1; exact Set.image_congr fun v _ ↦ h v

private lemma translateAut_zpow_conjC_tf (m : ℕ) (v₀ : Fin m → ℤ) :
    ∀ (k : ℤ) (v : Fin m → ℤ),
      ((translateAut m v₀) ^ k) (conjC m v) = conjC m (v + k • v₀) := by
  intro k; induction k using Int.induction_on with
  | zero => intro v; simp
  | succ n ih =>
    intro v
    rw [zpow_add_one, MulAut.mul_apply, translateAut_conjC, ih]
    congr 1; ext i; simp; ring
  | pred n ih =>
    intro v; apply (translateAut m v₀).injective
    have h1 : (translateAut m v₀) (((translateAut m v₀) ^ (-(n : ℤ) - 1)) (conjC m v)) =
        ((translateAut m v₀) ^ (-(n : ℤ))) (conjC m v) := by
      rw [← MulAut.mul_apply, ← zpow_one_add]
      congr 2; omega
    rw [h1, ih, translateAut_conjC]; congr 1
    ext i; simp [sub_eq_add_neg]; ring

namespace IsBenignSetTorsionFree

/-- The empty set is torsion-free benign. -/
theorem empty (m : ℕ) : IsBenignSetTorsionFree (∅ : Set (Fin m → ℤ)) := by
  have : IsMulTorsionFree (HigmanBase m) := isMulTorsionFree_higmanBase m
  rw [isBenignSetTorsionFree_iff, conjSubgroup_def, Set.image_empty, Subgroup.closure_empty]
  exact Subgroup.IsBenignTorsionFree.bot

/-- Every singleton set `{v}` is torsion-free benign. -/
theorem singleton {m : ℕ} (v : Fin m → ℤ) : IsBenignSetTorsionFree ({v} : Set (Fin m → ℤ)) := by
  have : IsMulTorsionFree (HigmanBase m) := isMulTorsionFree_higmanBase m
  rw [isBenignSetTorsionFree_iff, conjSubgroup_def, Set.image_singleton]
  exact Subgroup.IsBenignTorsionFree.of_fg

/-- Every finite subset of `Fin m → ℤ` is torsion-free benign. -/
theorem of_finite {m : ℕ} {X : Set (Fin m → ℤ)} (hX : X.Finite) : IsBenignSetTorsionFree X := by
  have : IsMulTorsionFree (HigmanBase m) := isMulTorsionFree_higmanBase m
  have : Finite (conjC m '' X) := (hX.image (conjC m)).to_subtype
  rw [isBenignSetTorsionFree_iff, conjSubgroup_def]
  exact Subgroup.IsBenignTorsionFree.of_fg

/-- The union of two torsion-free benign sets is torsion-free benign. -/
theorem union {m : ℕ} {X Y : Set (Fin m → ℤ)}
    (hX : IsBenignSetTorsionFree X) (hY : IsBenignSetTorsionFree Y) :
    IsBenignSetTorsionFree (X ∪ Y) := by
  rw [isBenignSetTorsionFree_iff, conjSubgroup_union]; exact hX.sup hY

/-- The intersection of two torsion-free benign sets is torsion-free benign. -/
theorem inter {m : ℕ} {X Y : Set (Fin m → ℤ)}
    (hX : IsBenignSetTorsionFree X) (hY : IsBenignSetTorsionFree Y) :
    IsBenignSetTorsionFree (X ∩ Y) := by
  rw [isBenignSetTorsionFree_iff, conjSubgroup_inter]; exact hX.inf hY

/-- Images of torsion-free benign sets under `AddEquiv`s of `Fin m → ℤ` are torsion-free benign.
-/
theorem image_addEquiv {m : ℕ} {X : Set (Fin m → ℤ)} (hX : IsBenignSetTorsionFree X)
    (e : (Fin m → ℤ) ≃+ (Fin m → ℤ)) : IsBenignSetTorsionFree (e '' X) := by
  rw [isBenignSetTorsionFree_iff,
    ← conjSubgroup_map_eq_tf (linearAut m e).toMonoidHom e (linearAut_conjC m e)]
  exact hX.of_mulEquiv (linearAut m e)

/-- Preimages of torsion-free benign sets under `AddEquiv`s of `Fin m → ℤ` are torsion-free
benign. -/
theorem preimage_addEquiv {m : ℕ} {X : Set (Fin m → ℤ)} (hX : IsBenignSetTorsionFree X)
    (e : (Fin m → ℤ) ≃+ (Fin m → ℤ)) : IsBenignSetTorsionFree (e ⁻¹' X) := by
  have hpre : e ⁻¹' X = e.symm '' X := by
    ext v; exact ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, by rintro ⟨u, hu, rfl⟩; simpa using hu⟩
  rw [hpre]; exact hX.image_addEquiv e.symm

/-- Translates of torsion-free benign sets by a fixed vector `v₀` are torsion-free benign. -/
theorem translate {m : ℕ} {X : Set (Fin m → ℤ)} (hX : IsBenignSetTorsionFree X) (v₀ : Fin m → ℤ) :
    IsBenignSetTorsionFree ((· + v₀) '' X) := by
  rw [isBenignSetTorsionFree_iff,
    ← conjSubgroup_map_eq_tf (translateAut m v₀).toMonoidHom (· + v₀) (translateAut_conjC m v₀)]
  exact hX.of_mulEquiv (translateAut m v₀)

/-- Translating a torsion-free benign set by all integer multiples `k • v₀` yields a
torsion-free benign set. -/
theorem add_zsmul {m : ℕ} {X : Set (Fin m → ℤ)} (hX : IsBenignSetTorsionFree X) (v₀ : Fin m → ℤ) :
    IsBenignSetTorsionFree {w : Fin m → ℤ | ∃ v ∈ X, ∃ k : ℤ, w = v + k • v₀} := by
  have : IsMulTorsionFree (HigmanBase m) := isMulTorsionFree_higmanBase m
  rw [isBenignSetTorsionFree_iff]
  have hset : {w : Fin m → ℤ | ∃ v ∈ X, ∃ k : ℤ, w = v + k • v₀} =
      ⋃ k : ℤ, (· + k • v₀) '' X := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    exact ⟨fun ⟨v, hv, k, h⟩ ↦ ⟨k, v, hv, h.symm⟩, fun ⟨k, v, hv, h⟩ ↦ ⟨v, hv, k, h.symm⟩⟩
  rw [hset, conjSubgroup_iUnion]
  simp_rw [show ∀ k : ℤ, conjSubgroup m ((· + k • v₀) '' X) =
      (conjSubgroup m X).map ((translateAut m v₀) ^ k).toMonoidHom from fun k ↦
    (conjSubgroup_map_eq_tf ((translateAut m v₀) ^ k).toMonoidHom
      (· + k • v₀) (translateAut_zpow_conjC_tf m v₀ k) X).symm]
  exact hX.iSup_mulAut_zpow (translateAut m v₀)

/-- Appending a trailing zero coordinate preserves torsion-free benignness. -/
theorem snoc_zero {m : ℕ} {X : Set (Fin m → ℤ)} (hX : IsBenignSetTorsionFree X) :
    IsBenignSetTorsionFree ((fun v ↦ Fin.snoc v 0) '' X) := by
  have : IsMulTorsionFree (HigmanBase (m + 1)) := isMulTorsionFree_higmanBase (m + 1)
  rw [isBenignSetTorsionFree_iff]; have := Group.IsFinitelyPresented.fg (HigmanBase m)
  rw [← conjSubgroup_map_eq_tf (inclSnoc m) (fun v ↦ Fin.snoc v 0) (inclSnoc_conjC m)]
  exact hX.map_of_injective (inclSnoc_injective m)

/-- Slicing a torsion-free benign set at last coordinate `0` yields a torsion-free benign set. -/
theorem of_snoc_zero {m : ℕ} {X : Set (Fin (m + 1) → ℤ)} (hX : IsBenignSetTorsionFree X) :
    IsBenignSetTorsionFree {v : Fin m → ℤ | Fin.snoc v 0 ∈ X} := by
  rw [isBenignSetTorsionFree_iff, ← conjSubgroup_comap_inclSnoc]
  exact hX.comap_of_injective (inclSnoc_injective m)

/-- Taking the cylinder `{v : Fin (m + 1) → ℤ | Fin.init v ∈ X}` preserves torsion-free
benignness. -/
theorem cylinder {m : ℕ} {X : Set (Fin m → ℤ)} (hX : IsBenignSetTorsionFree X) :
    IsBenignSetTorsionFree {v : Fin (m + 1) → ℤ | Fin.init v ∈ X} := by
  have hEq : {v : Fin (m + 1) → ℤ | Fin.init v ∈ X} =
      {w : Fin (m + 1) → ℤ | ∃ u ∈ (fun v ↦ Fin.snoc v 0) '' X, ∃ k : ℤ,
        w = u + k • Pi.single (Fin.last m) (1 : ℤ)} := by
    ext w; refine ⟨fun hw ↦ ⟨Fin.snoc (Fin.init w) 0, ⟨Fin.init w, hw, rfl⟩, w (Fin.last m), ?_⟩,
      ?_⟩
    · ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) i
    · rintro ⟨_, ⟨v, hv, rfl⟩, k, rfl⟩
      have hinit : Fin.init ((Fin.snoc v 0 + k • Pi.single (Fin.last m) 1 : Fin (m + 1) → ℤ)) =
          v := by ext j; simp [Fin.init]
      change Fin.init ((Fin.snoc v 0 + k • Pi.single (Fin.last m) 1 : Fin (m + 1) → ℤ)) ∈ X
      rw [hinit]; exact hv
  rw [hEq]; exact (hX.snoc_zero).add_zsmul (Pi.single (Fin.last m) 1)

/-- Existential projection of the last coordinate preserves torsion-free benignness. -/
theorem exists_last {m : ℕ} {X : Set (Fin (m + 1) → ℤ)} (hX : IsBenignSetTorsionFree X) :
    IsBenignSetTorsionFree {v : Fin m → ℤ | ∃ y : ℤ, Fin.snoc v y ∈ X} := by
  have hEq : {v : Fin m → ℤ | ∃ y : ℤ, Fin.snoc v y ∈ X} =
      {v : Fin m → ℤ | Fin.snoc v 0 ∈ {w : Fin (m + 1) → ℤ | ∃ u ∈ X, ∃ k : ℤ,
        w = u + k • Pi.single (Fin.last m) (1 : ℤ)}} := by
    ext v; constructor
    · rintro ⟨y, hy⟩; refine ⟨Fin.snoc v y, hy, -y, ?_⟩
      ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
    · rintro ⟨u, hu, k, heq⟩; refine ⟨-k, ?_⟩
      have hu_eq : Fin.snoc v (-k) = u := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have h := congrFun heq (Fin.last m); simp only [Fin.snoc_last, Pi.add_apply,
            Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h ⊢; omega
        · have h := congrFun heq j.castSucc; simp only [Fin.snoc_castSucc, Pi.add_apply,
            Pi.smul_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last j), smul_zero,
            add_zero] at h ⊢; exact h
      exact hu_eq ▸ hu
  rw [hEq]; exact (hX.add_zsmul (Pi.single (Fin.last m) 1)).of_snoc_zero

/-- The universal set `Set.univ : Set (Fin m → ℤ)` is torsion-free benign for every `m : ℕ`. -/
theorem univ : ∀ m : ℕ, IsBenignSetTorsionFree (Set.univ : Set (Fin m → ℤ))
  | 0 => of_finite (Set.toFinite _)
  | m + 1 => by
    have hEq : (Set.univ : Set (Fin (m + 1) → ℤ)) =
        {v : Fin (m + 1) → ℤ | Fin.init v ∈ (Set.univ : Set (Fin m → ℤ))} := by ext; simp
    rw [hEq]; exact (univ m).cylinder

end IsBenignSetTorsionFree

end BenignSetTFAlgebra

section ArithmeticSetsTF

private def permAddEquiv_tf {m : ℕ} (σ : Fin m ≃ Fin m) : (Fin m → ℤ) ≃+ (Fin m → ℤ) where
  toFun v i := v (σ i); invFun v i := v (σ.symm i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl

private lemma isBenignSetTorsionFree_pad_right {m : ℕ} {X : Set (Fin m → ℤ)}
    (hX : IsBenignSetTorsionFree X) :
    ∀ k : ℕ, IsBenignSetTorsionFree {v : Fin (m + k) → ℤ | (fun i ↦ v (Fin.castAdd k i)) ∈ X}
  | 0 => by
    rw [show {v : Fin (m + 0) → ℤ | (fun i ↦ v (Fin.castAdd 0 i)) ∈ X} = X by ext v; simp]
    exact hX
  | k + 1 => (isBenignSetTorsionFree_pad_right hX k).cylinder

private lemma isBenignSetTorsionFree_exists_tail {m : ℕ} :
    ∀ {k : ℕ} {X : Set (Fin (m + k) → ℤ)}, IsBenignSetTorsionFree X →
      IsBenignSetTorsionFree
        {v : Fin m → ℤ | ∃ u ∈ X, ∀ i : Fin m, u (Fin.castAdd k i) = v i}
  | 0, X, hX => by
    rw [show {v : Fin m → ℤ | ∃ u ∈ X, ∀ i : Fin m, u (Fin.castAdd 0 i) = v i} = X by
      ext v; simp [← funext_iff]]; exact hX
  | k + 1, X, hX => by
    rw [show {v : Fin m → ℤ | ∃ u ∈ X, ∀ i : Fin m, u (Fin.castAdd (k + 1) i) = v i} =
        {v : Fin m → ℤ | ∃ w ∈ {u : Fin (m + k) → ℤ | ∃ y : ℤ, Fin.snoc u y ∈ X},
          ∀ i : Fin m, w (Fin.castAdd k i) = v i} by
      ext v; refine ⟨fun ⟨u, huX, huv⟩ ↦ ⟨Fin.init u, ⟨u (Fin.last (m + k)), by simpa using huX⟩,
        fun i ↦ huv i⟩, fun ⟨w, ⟨y, hwy⟩, hwv⟩ ↦ ⟨Fin.snoc w y, hwy, fun i ↦ ?_⟩⟩
      change Fin.snoc (α := fun _ ↦ ℤ) w y (Fin.castSucc (Fin.castAdd k i)) = v i
      rw [Fin.snoc_castSucc]; exact hwv i]
    exact isBenignSetTorsionFree_exists_tail (m := m) (k := k) hX.exists_last

private def mulShearLin_tf : (Fin 3 → ℤ) ≃+ (Fin 3 → ℤ) where
  toFun v := ![v 0, v 1, v 2 + v 1]; invFun v := ![v 0, v 1, v 2 - v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp; ring

private def mulShearFun_tf (k : ℤ) (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![v 0 + k, v 1, v 2 + k * v 1]

/-- The multiplication graph `{(x, y, x * y)}` in `Fin 3 → ℤ` is torsion-free benign. -/
theorem isBenignSetTorsionFree_mul :
    IsBenignSetTorsionFree {v : Fin 3 → ℤ | v 2 = v 0 * v 1} := by
  have : IsMulTorsionFree (HigmanBase 3) := isMulTorsionFree_higmanBase 3
  let X₀ : Set (Fin 3 → ℤ) := {v : Fin 3 → ℤ | v 0 = 0 ∧ v 2 = 0}
  have hX₀ : IsBenignSetTorsionFree X₀ := by
    rw [show X₀ = {w : Fin 3 → ℤ | ∃ v ∈ ({0} : Set (Fin 3 → ℤ)), ∃ k : ℤ,
        w = v + k • ![0, 1, 0]} by
      ext w; refine ⟨fun ⟨h0, h2⟩ ↦ ⟨0, rfl, w 1, by ext i; fin_cases i <;> simp [h0, h2]⟩, ?_⟩
      rintro ⟨_, rfl, k, rfl⟩; exact ⟨by simp, by simp⟩]
    exact (IsBenignSetTorsionFree.singleton 0).add_zsmul ![0, 1, 0]
  let σ : MulAut (HigmanBase 3) := translateAut 3 ![1, 0, 0] * linearAut 3 mulShearLin_tf
  have hσ_one : ∀ v, σ (conjC 3 v) = conjC 3 (mulShearFun_tf 1 v) := fun v ↦ by
    change translateAut 3 ![1, 0, 0] (linearAut 3 mulShearLin_tf (conjC 3 v)) = _
    rw [linearAut_conjC, translateAut_conjC]; congr 1
    ext i; fin_cases i <;> simp [mulShearLin_tf, mulShearFun_tf]
  have hσ_inv : ∀ v, σ⁻¹ (conjC 3 v) = conjC 3 (mulShearFun_tf (-1) v) := fun v ↦
    σ.injective (by
      rw [MulAut.apply_inv_self, hσ_one]; congr 1
      ext i; fin_cases i <;> simp [mulShearFun_tf])
  have hσ_zpow : ∀ (k : ℤ) (v : Fin 3 → ℤ), (σ ^ k) (conjC 3 v) = conjC 3 (mulShearFun_tf k v) := by
    intro k; induction k using Int.induction_on with
    | zero =>
      intro v; rw [zpow_zero, MulAut.one_apply]; congr 1
      ext i; fin_cases i <;> simp [mulShearFun_tf]
    | succ n ih =>
      intro v; rw [zpow_add, zpow_one, MulAut.mul_apply, hσ_one, ih]; congr 1
      ext i; fin_cases i <;> simp [mulShearFun_tf] <;> ring
    | pred n ih =>
      intro v; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, MulAut.mul_apply, hσ_inv, ih]; congr 1
      ext i; fin_cases i <;> simp [mulShearFun_tf] <;> ring
  rw [isBenignSetTorsionFree_iff,
    show {v : Fin 3 → ℤ | v 2 = v 0 * v 1} = ⋃ k : ℤ, mulShearFun_tf k '' X₀ by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
      exact ⟨fun hv ↦ ⟨v 0, ![0, v 1, 0], ⟨rfl, rfl⟩,
          by ext i; fin_cases i <;> simp [mulShearFun_tf, hv]⟩,
        by rintro ⟨k, u, ⟨hu0, hu2⟩, rfl⟩; simp [mulShearFun_tf, hu0, hu2]⟩,
    conjSubgroup_iUnion]
  simp_rw [show ∀ k : ℤ, conjSubgroup 3 (mulShearFun_tf k '' X₀) =
      (conjSubgroup 3 X₀).map (σ ^ k).toMonoidHom from fun k ↦
    (conjSubgroup_map_eq_tf (σ ^ k).toMonoidHom (mulShearFun_tf k) (hσ_zpow k) X₀).symm]
  exact hX₀.iSup_mulAut_zpow σ

/-- The squaring graph `{(x, x * x)}` in `Fin 2 → ℤ` is torsion-free benign. -/
theorem isBenignSetTorsionFree_sq :
    IsBenignSetTorsionFree {v : Fin 2 → ℤ | v 1 = v 0 * v 0} := by
  let eEq : (Fin 3 → ℤ) ≃+ (Fin 3 → ℤ) :=
    { toFun := fun v ↦ ![v 0, v 2, v 1 - v 0], invFun := fun v ↦ ![v 0, v 2 + v 0, v 1]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring }
  have hdiag : IsBenignSetTorsionFree {v : Fin 3 → ℤ | v 0 = v 1} := by
    rw [show {v : Fin 3 → ℤ | v 0 = v 1} = eEq ⁻¹' ((fun u ↦ Fin.snoc u 0) '' Set.univ) by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and]
      refine ⟨fun h01 ↦ ⟨![v 0, v 2], by ext i; fin_cases i <;> simp [eEq, h01]⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      have h2 := congrFun hu (Fin.last 2); rw [Fin.snoc_last] at h2
      have : (0 : ℤ) = v 1 - v 0 := by simpa [eEq] using h2
      omega]
    exact ((IsBenignSetTorsionFree.univ 2).snoc_zero).preimage_addEquiv eEq
  let eSwap : (Fin 3 → ℤ) ≃+ (Fin 3 → ℤ) := permAddEquiv_tf (Equiv.swap 1 2)
  rw [show {v : Fin 2 → ℤ | v 1 = v 0 * v 0} = {v : Fin 2 → ℤ | ∃ y : ℤ, Fin.snoc v y ∈ eSwap ⁻¹'
        ({w : Fin 3 → ℤ | w 2 = w 0 * w 1} ∩ {w : Fin 3 → ℤ | w 0 = w 1})} by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff]
    have hsw0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have hsn0 : ∀ y : ℤ, Fin.snoc (α := fun _ ↦ ℤ) v y 0 = v 0 := fun y ↦
      Fin.snoc_castSucc (α := fun _ ↦ ℤ) y v 0
    have hsn1 : ∀ y : ℤ, Fin.snoc (α := fun _ ↦ ℤ) v y 1 = v 1 := fun y ↦
      Fin.snoc_castSucc (α := fun _ ↦ ℤ) y v 1
    have hsn2 : ∀ y : ℤ, Fin.snoc (α := fun _ ↦ ℤ) v y 2 = y := fun y ↦
      Fin.snoc_last (α := fun _ ↦ ℤ) y v
    refine ⟨fun hv ↦ ⟨v 0, by simp [eSwap, permAddEquiv_tf, hsw0, hsn0, hsn1, hsn2, hv],
      by simp [eSwap, permAddEquiv_tf, hsw0, hsn0, hsn2]⟩, fun ⟨y, h1, h2⟩ ↦ ?_⟩
    simp only [eSwap, permAddEquiv_tf, AddEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hsw0, hsn0, hsn1, hsn2] at h1 h2; rw [h1, h2]]
  exact ((isBenignSetTorsionFree_mul.inter hdiag).preimage_addEquiv eSwap).exists_last

private lemma isBenignSetTorsionFree_sq_coords {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    IsBenignSetTorsionFree {v : Fin m → ℤ | v j = v i * v i} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le
    (show 2 ≤ m by by_contra h; exact hij (Fin.ext (by omega)))
  let i0 : Fin (2 + k) := ⟨0, by omega⟩; let i1 : Fin (2 + k) := ⟨1, by omega⟩
  let σ₁ := Equiv.swap i0 i; let σ := σ₁.trans (Equiv.swap (σ₁ i1) j)
  have hσ0 : σ i0 = i := by
    change Equiv.swap (σ₁ i1) j (σ₁ i0) = i; have h1 : σ₁ i0 = i := Equiv.swap_apply_left i0 i
    rw [h1]; refine Equiv.swap_apply_of_ne_of_ne (fun hEq ↦ ?_) hij
    exact (show i0.1 ≠ i1.1 by simp [i0, i1]) (congrArg Fin.val (σ₁.injective (h1.trans hEq)))
  have hσ1 : σ i1 = j := Equiv.swap_apply_left (σ₁ i1) j
  rw [show {v : Fin (2 + k) → ℤ | v j = v i * v i} =
      permAddEquiv_tf σ ⁻¹' {v : Fin (2 + k) → ℤ | v i1 = v i0 * v i0} by
    ext v; simp [permAddEquiv_tf, hσ0, hσ1]]
  exact (isBenignSetTorsionFree_pad_right isBenignSetTorsionFree_sq k).preimage_addEquiv
    (permAddEquiv_tf σ)

/-- The set `{v : Fin 1 → ℤ | 0 ≤ v 0}` is torsion-free benign (via Lagrange's four-square
theorem). -/
theorem isBenignSetTorsionFree_nonneg_one :
    IsBenignSetTorsionFree {v : Fin 1 → ℤ | 0 ≤ v 0} := by
  let eSum : (Fin 9 → ℤ) ≃+ (Fin 9 → ℤ) :=
    { toFun := fun v ↦ ![v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 0 - (v 5 + v 6 + v 7 + v 8)]
      invFun := fun v ↦ ![v 8 + (v 4 + v 5 + v 6 + v 7), v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring }
  have hlin : IsBenignSetTorsionFree {v : Fin 9 → ℤ | v 0 = v 5 + v 6 + v 7 + v 8} := by
    rw [show {v : Fin 9 → ℤ | v 0 = v 5 + v 6 + v 7 + v 8} =
        eSum ⁻¹' ((fun u ↦ Fin.snoc u 0) '' Set.univ) by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and]
      refine ⟨fun hv ↦ ⟨Fin.init (eSum v), by
        ext i; refine Fin.lastCases ?_ (fun j ↦ by simp [Fin.init]) i
        rw [Fin.snoc_last]; simp [eSum, hv]⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      have h8 := congrFun hu (Fin.last 8); rw [Fin.snoc_last] at h8
      have : (0 : ℤ) = v 0 - (v 5 + v 6 + v 7 + v 8) := by simpa [eSum] using h8
      omega]
    exact ((IsBenignSetTorsionFree.univ 8).snoc_zero).preimage_addEquiv eSum
  have hall : IsBenignSetTorsionFree {v : Fin (1 + 8) → ℤ |
      v 5 = v 1 * v 1 ∧ v 6 = v 2 * v 2 ∧ v 7 = v 3 * v 3 ∧
      v 8 = v 4 * v 4 ∧ v 0 = v 5 + v 6 + v 7 + v 8} := by
    simpa only [Set.inter_def, Set.mem_ofPred_eq, and_assoc] using
      (isBenignSetTorsionFree_sq_coords (m := 9) 1 5 (by decide)).inter
        ((isBenignSetTorsionFree_sq_coords (m := 9) 2 6 (by decide)).inter
          ((isBenignSetTorsionFree_sq_coords (m := 9) 3 7 (by decide)).inter
            ((isBenignSetTorsionFree_sq_coords (m := 9) 4 8 (by decide)).inter hlin)))
  rw [show {v : Fin 1 → ℤ | 0 ≤ v 0} = {v : Fin 1 → ℤ | ∃ u ∈ {u : Fin (1 + 8) → ℤ |
        u 5 = u 1 * u 1 ∧ u 6 = u 2 * u 2 ∧ u 7 = u 3 * u 3 ∧
        u 8 = u 4 * u 4 ∧ u 0 = u 5 + u 6 + u 7 + u 8},
        ∀ i : Fin 1, u (Fin.castAdd 8 i) = v i} by
    ext v; simp only [Set.mem_ofPred_eq]; constructor
    · intro hv; obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hv
      obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
      refine ⟨![v 0, (a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ),
          (a : ℤ) * a, (b : ℤ) * b, (c : ℤ) * c, (d : ℤ) * d],
        ⟨rfl, rfl, rfl, rfl, ?_⟩, fun i ↦ by fin_cases i; rfl⟩
      have hcast : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (n : ℤ) := by
        exact_mod_cast habcd
      change v 0 = (a : ℤ) * a + (b : ℤ) * b + (c : ℤ) * c + (d : ℤ) * d
      nlinarith
    · rintro ⟨u, ⟨h5, h6, h7, h8, h0⟩, huv⟩
      have hv0 : u 0 = v 0 := huv 0; rw [← hv0, h0, h5, h6, h7, h8]
      linarith [mul_self_nonneg (u 1), mul_self_nonneg (u 2),
        mul_self_nonneg (u 3), mul_self_nonneg (u 4)]]
  exact isBenignSetTorsionFree_exists_tail (m := 1) (k := 8) hall

namespace IsBenignSetTorsionFree

/-- The half-space `{v : Fin m → ℤ | 0 ≤ v i}` is torsion-free benign. -/
theorem coord_nonneg (m : ℕ) (i : Fin m) :
    IsBenignSetTorsionFree {v : Fin m → ℤ | 0 ≤ v i} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i))
  let i0 : Fin (1 + k) := ⟨0, by omega⟩
  rw [show {v : Fin (1 + k) → ℤ | 0 ≤ v i} =
      permAddEquiv_tf (Equiv.swap i0 i) ⁻¹' {v : Fin (1 + k) → ℤ | 0 ≤ v i0} by
    ext v; simp [permAddEquiv_tf]]
  exact (isBenignSetTorsionFree_pad_right isBenignSetTorsionFree_nonneg_one k).preimage_addEquiv
    (permAddEquiv_tf (Equiv.swap i0 i))

/-- The strict half-space `{v : Fin m → ℤ | 1 ≤ v i}` is torsion-free benign. -/
theorem coord_pos (m : ℕ) (i : Fin m) : IsBenignSetTorsionFree {v : Fin m → ℤ | 1 ≤ v i} := by
  rw [show {v : Fin m → ℤ | 1 ≤ v i} = (· + Pi.single i (1 : ℤ)) '' {v : Fin m → ℤ | 0 ≤ v i} by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hv ↦ ⟨v - Pi.single i 1, by simp only [Pi.sub_apply, Pi.single_eq_same]; omega,
      sub_add_cancel v _⟩, by
      rintro ⟨u, hu, rfl⟩; simp only [Pi.add_apply, Pi.single_eq_same]; omega⟩]
  exact (coord_nonneg m i).translate (Pi.single i 1)

/-- The affine hyperplane `{v : Fin m → ℤ | v i = c}` is torsion-free benign. -/
theorem coord_eq (m : ℕ) (i : Fin m) (c : ℤ) :
    IsBenignSetTorsionFree {v : Fin m → ℤ | v i = c} := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ k =>
    have hzero : IsBenignSetTorsionFree {v : Fin (k + 1) → ℤ | v (Fin.last k) = 0} := by
      rw [show {v : Fin (k + 1) → ℤ | v (Fin.last k) = 0} =
          (fun u ↦ Fin.snoc u 0) '' (Set.univ : Set (Fin k → ℤ)) by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
        exact ⟨fun h0 ↦ ⟨Fin.init v, by rw [← h0]; exact Fin.snoc_init_self v⟩,
          by rintro ⟨u, rfl⟩; simp⟩]
      exact (univ k).snoc_zero
    have hswap : IsBenignSetTorsionFree {v : Fin (k + 1) → ℤ | v i = 0} := by
      rw [show {v : Fin (k + 1) → ℤ | v i = 0} = permAddEquiv_tf (Equiv.swap (Fin.last k) i) ⁻¹'
          {v : Fin (k + 1) → ℤ | v (Fin.last k) = 0} by ext v; simp [permAddEquiv_tf]]
      exact hzero.preimage_addEquiv (permAddEquiv_tf (Equiv.swap (Fin.last k) i))
    rw [show {v : Fin (k + 1) → ℤ | v i = c} =
        (· + Pi.single i c) '' {v : Fin (k + 1) → ℤ | v i = 0} by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun hv ↦ ⟨v - Pi.single i c, by simp [hv], sub_add_cancel v _⟩,
        by rintro ⟨u, hu, rfl⟩; simp [hu]⟩]
    exact hswap.translate (Pi.single i c)

end IsBenignSetTorsionFree

end ArithmeticSetsTF

end HigmanEmbedding
