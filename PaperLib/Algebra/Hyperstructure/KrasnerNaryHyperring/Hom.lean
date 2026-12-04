module

public import PaperLib.Algebra.Hyperstructure.KrasnerNaryHyperring.Hyperideal

import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# Homomorphisms, Hyperideal Pullbacks and Pushforwards, and Quotients

This module develops good homomorphisms, hyperideal functoriality, and quotient structures for
commutative Krasner $(m, n)$-hyperrings ($m, n \ge 2$) on top of
`PaperLib.Algebra.Hyperstructure.KrasnerNaryHyperring.Hyperideal`,
working under standard Lean axioms:

1. **Good homomorphisms (`KrasnerNaryHom`)**: structure-preserving maps preserving `0`, `1`,
   exact $m$-ary hyperaddition (`f '' haddN x = haddN (f ∘ x)`), and $n$-ary multiplication
   (`f (mulN x) = mulN (f ∘ x)`), together with `FunLike`, `id`, `comp`, preservation of
   negation, binary hypersums, `mul₂`, `listProd₂`, `mul₂Pow`, and `mulNIter`, and canonical
   subhyperring inclusions `NarySubhyperring.subtype`.
2. **Hyperideal `comap`, `ker`, and `map` (`NaryHyperideal`)**: pullback, kernel, and pushforward
   along a `KrasnerNaryHom`, injectivity via trivial kernel (`ker f = ⊥ ↔ Function.Injective f`),
   Galois connection `(map f, comap f)`, surjective pushforward and lattice correspondence lemmas,
   and exact radical/nilradical pullback transport
   (`comap f (radical I₂) = radical (comap f I₂)`).
3. **Quotient Krasner $(m, n)$-hyperrings (`H ⧸ J`, `NaryHyperideal.mkQ`)**: coset congruence
   `NaryAddSubhypergroup.quotientRel` with explicit equivalence to coset equality
   `pairSumSet N {x} = pairSumSet N {y}`, canonical quotient `CanonicalNaryHypergroup m (H ⧸ N)`
   and `CommKrasnerNaryHyperring m n (H ⧸ J)` instances, canonical projection
   `NaryHyperideal.mkQ`, and nilradical transfer for `J ≤ nilradical m n H`.
4. **Non-vacuity witness**: nontrivial genuinely multivalued quotient hyperring over
   `NaryKrasner 3 2 NatSignHyper`.

## Main declarations

- `KrasnerNaryHom`, `KrasnerNaryHom.id`, `KrasnerNaryHom.comp`, `NarySubhyperring.subtype`:
  unital good homomorphisms of commutative Krasner $(m, n)$-hyperrings and subhyperring
  inclusions.
- `NaryHyperideal.comap`, `NaryHyperideal.ker`, `NaryHyperideal.ker_eq_bot_iff`,
  `NaryHyperideal.map`, `NaryHyperideal.gc_map_comap`, `NaryHyperideal.comap_radical`:
  hyperideal pullback, kernel, pushforward, correspondence, and radical transport.
- `NaryAddSubhypergroup.quotientRel`, `NaryAddSubhypergroup.quotientRel_iff_coset_eq`,
  `NaryAddSubhypergroup.instCanonicalNaryHypergroupQuotient`,
  `NaryHyperideal.instCommKrasnerNaryHyperringQuotient`, `NaryHyperideal.mkQ`,
  `NaryHyperideal.mem_nilradical_quotient_iff`: coset congruence, quotient Krasner
  $(m, n)$-hyperrings, quotient projection, and nilradical correspondence.
- `NaryHyperideal.exists_multivalued_nontrivial_quotient`: concrete non-vacuity witness.

## References

- S. Mirvakili, B. Davvaz, "Relations on Krasner $(m, n)$-hyperrings",
  *Eur. J. Combin.* **31** (2010), 790–802 (`10.1016/j.ejc.2009.07.006`).
- B. Davvaz, *Polygroup Theory and Related Systems*, World Scientific (2012) (`10.1142/8593`).
- P. Corsini, V. Leoreanu, *Applications of Hyperstructure Theory*, Springer (2003)
  (`10.1007/978-1-4757-3714-1`).
-/

public section

namespace PaperLib.KrasnerNaryHyperring

open NaryHyperop

/-! ### Section 1: Good Homomorphisms `KrasnerNaryHom` -/

/-- A unital good homomorphism between commutative Krasner $(m, n)$-hyperrings, preserving `0`,
`1`, exact $m$-ary hyperaddition, and $n$-ary multiplication. -/
@[ext] structure KrasnerNaryHom (m n : ℕ) (H₁ H₂ : Type*)
    [Zero H₁] [Neg H₁] [One H₁] [Zero H₂] [Neg H₂] [One H₂]
    [CommKrasnerNaryHyperring m n H₁] [CommKrasnerNaryHyperring m n H₂] where
  /-- Underlying function on carriers. -/
  toFun : H₁ → H₂
  /-- Preservation of the additive identity `0`. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of the multiplicative scalar identity `1`. -/
  map_one' : toFun 1 = 1
  /-- Exact preservation of $m$-ary hyperaddition. -/
  map_haddN' : ∀ x : Fin m → H₁, toFun '' HyperAddN.haddN x = HyperAddN.haddN (toFun ∘ x)
  /-- Preservation of $n$-ary multiplication. -/
  map_mulN' : ∀ x : Fin n → H₁, toFun (HyperMulN.mulN x) = HyperMulN.mulN (toFun ∘ x)

namespace KrasnerNaryHom
open CanonicalNaryHypergroup CommKrasnerNaryHyperring
variable {m n : ℕ} {H₁ H₂ H₃ : Type*}
  [Zero H₁] [Neg H₁] [One H₁] [Zero H₂] [Neg H₂] [One H₂] [Zero H₃] [Neg H₃] [One H₃]
  [CommKrasnerNaryHyperring m n H₁] [CommKrasnerNaryHyperring m n H₂]
  [CommKrasnerNaryHyperring m n H₃]

/-- `FunLike` instance equipping `KrasnerNaryHom m n H₁ H₂` with function coercion. -/
instance instFunLike : FunLike (KrasnerNaryHom m n H₁ H₂) H₁ H₂ where
  coe := KrasnerNaryHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : KrasnerNaryHom m n H₁ H₂) : f.toFun = f := rfl

@[simp, grind =] theorem map_zero (f : KrasnerNaryHom m n H₁ H₂) : f 0 = 0 := f.map_zero'

@[simp, grind =] theorem map_one (f : KrasnerNaryHom m n H₁ H₂) : f 1 = 1 := f.map_one'

@[simp, grind =] theorem image_haddN (f : KrasnerNaryHom m n H₁ H₂) (x : Fin m → H₁) :
    f '' HyperAddN.haddN x = HyperAddN.haddN (f ∘ x) := f.map_haddN' x

@[simp, grind =] theorem map_mulN (f : KrasnerNaryHom m n H₁ H₂) (x : Fin n → H₁) :
    f (HyperMulN.mulN x) = HyperMulN.mulN (f ∘ x) := f.map_mulN' x

/-- Identity good homomorphism on a commutative Krasner $(m, n)$-hyperring. -/
def id (m n : ℕ) (H : Type*) [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H] :
    KrasnerNaryHom m n H H where
  toFun := _root_.id
  map_zero' := rfl
  map_one' := rfl
  map_haddN' _ := Set.image_id _
  map_mulN' _ := rfl

theorem id_def (m n : ℕ) (H : Type*) [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H] :
    ⇑(KrasnerNaryHom.id m n H) = _root_.id := by rfl

@[simp, grind =] theorem id_apply (x : H₁) : KrasnerNaryHom.id m n H₁ x = x := by rfl

/-- Composition of good homomorphisms of commutative Krasner $(m, n)$-hyperrings. -/
def comp (g : KrasnerNaryHom m n H₂ H₃) (f : KrasnerNaryHom m n H₁ H₂) :
    KrasnerNaryHom m n H₁ H₃ where
  toFun := g ∘ f
  map_zero' := by simp
  map_one' := by simp
  map_haddN' x := by rw [Set.image_comp, f.image_haddN, g.image_haddN]; rfl
  map_mulN' x := by simp only [Function.comp_apply, f.map_mulN, g.map_mulN]; rfl

theorem comp_def (g : KrasnerNaryHom m n H₂ H₃) (f : KrasnerNaryHom m n H₁ H₂) :
    ⇑(g.comp f) = g ∘ f := by rfl

@[simp, grind =] theorem comp_apply (g : KrasnerNaryHom m n H₂ H₃)
    (f : KrasnerNaryHom m n H₁ H₂) (x : H₁) : g.comp f x = g (f x) := by rfl

@[simp] theorem comp_id (f : KrasnerNaryHom m n H₁ H₂) :
    f.comp (KrasnerNaryHom.id m n H₁) = f := by ext x; simp

@[simp] theorem id_comp (f : KrasnerNaryHom m n H₁ H₂) :
    (KrasnerNaryHom.id m n H₂).comp f = f := by ext x; simp

theorem comp_assoc {H₄ : Type*} [Zero H₄] [Neg H₄] [One H₄] [CommKrasnerNaryHyperring m n H₄]
    (h : KrasnerNaryHom m n H₃ H₄) (g : KrasnerNaryHom m n H₂ H₃)
    (f : KrasnerNaryHom m n H₁ H₂) : (h.comp g).comp f = h.comp (g.comp f) := by
  ext x; simp

/-- Exact preservation of the induced binary hypersum `pairSum`. -/
@[simp, grind =] theorem image_pairSum (f : KrasnerNaryHom m n H₁ H₂) (a b : H₁) :
    f '' pairSum a b = pairSum (f a) (f b) := by
  rw [pairSum_def, f.image_haddN, pairSum_def]
  congr 1; ext i; simp only [Function.comp_apply, pairTuple_apply]; split_ifs <;> simp

/-- Every good homomorphism preserves additive inverses: `f (-a) = -(f a)`. -/
@[simp, grind =] theorem map_neg (f : KrasnerNaryHom m n H₁ H₂) (a : H₁) :
    f (-a) = -(f a) := by
  have h0 : (0 : H₂) ∈ pairSum (f a) (f (-a)) := by
    rw [← f.image_pairSum]; exact ⟨0, zero_mem_pairSum_iff.mpr rfl, f.map_zero⟩
  exact zero_mem_pairSum_iff.mp h0

/-- Exact preservation of setwise binary hypersums `pairSumSet`. -/
@[simp, grind =] theorem image_pairSumSet (f : KrasnerNaryHom m n H₁ H₂) (A B : Set H₁) :
    f '' pairSumSet A B = pairSumSet (f '' A) (f '' B) := by
  ext w; simp only [Set.mem_image, mem_pairSumSet_iff]; constructor
  · rintro ⟨z, ⟨a, ha, b, hb, hzab⟩, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, f.image_pairSum a b ▸ ⟨z, hzab, rfl⟩⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hw⟩
    rw [← f.image_pairSum] at hw; rcases hw with ⟨z, hzab, rfl⟩
    exact ⟨z, ⟨a, ha, b, hb, hzab⟩, rfl⟩

/-- Exact preservation of finite-list binary hypersums `pairSumList`. -/
@[simp, grind =] theorem image_pairSumList (f : KrasnerNaryHom m n H₁ H₂) (l : List H₁) :
    f '' pairSumList l = pairSumList (l.map f) :=
  match l with
  | [] => by simp
  | x :: xs => by
    rw [pairSumList_cons, ← pairSumSet_singleton_left, f.image_pairSumSet,
      Set.image_singleton, f.image_pairSumList xs, List.map_cons, pairSumList_cons,
      ← pairSumSet_singleton_left]

/-- Preservation of the induced binary multiplication `mul₂`. -/
@[simp, grind =] theorem map_mul₂ (f : KrasnerNaryHom m n H₁ H₂) (a b : H₁) :
    f (mul₂ a b) = mul₂ (f a) (f b) := by
  rw [mul₂_def, f.map_mulN, mul₂_def]
  congr 1; ext i; simp only [Function.comp_apply, pairTuple_apply]; split_ifs <;> simp

/-- Preservation of finite-list `mul₂`-products `listProd₂`. -/
@[simp, grind =] theorem map_listProd₂ (f : KrasnerNaryHom m n H₁ H₂) (l : List H₁) :
    f (listProd₂ l) = listProd₂ (l.map f) := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Preservation of binary powers `mul₂Pow`. -/
@[simp, grind =] theorem map_mul₂Pow (f : KrasnerNaryHom m n H₁ H₂) (a : H₁) (t : ℕ) :
    f (mul₂Pow a t) = mul₂Pow (f a) t := by
  induction t with | zero => simp | succ _ ih => simp [ih]

/-- Preservation of iterated `(l * (n - 1) + 1)`-ary multiplication `mulNIter`. -/
@[simp, grind =] theorem map_mulNIter (f : KrasnerNaryHom m n H₁ H₂) (l : ℕ)
    (x : Fin (l * (n - 1) + 1) → H₁) :
    f (mulNIter (n := n) l x) = mulNIter (n := n) l (f ∘ x) := by
  rw [mulNIter_eq_listProd, f.map_listProd₂, mulNIter_eq_listProd, List.map_ofFn]

end KrasnerNaryHom

namespace NarySubhyperring
variable {m n : ℕ} {H : Type*} [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H]

/-- Canonical injective good homomorphism embedding a subhyperring `S` into `H`. -/
def subtype (S : NarySubhyperring m n H) : KrasnerNaryHom m n S H where
  toFun := Subtype.val
  map_zero' := rfl
  map_one' := rfl
  map_haddN' x := by
    ext w; simp only [Set.mem_image, mem_haddN_subtype_iff]
    exact ⟨fun ⟨_, hz, hzw⟩ ↦ hzw ▸ hz,
      fun hw ↦ ⟨⟨w, S.haddN_subset (fun i ↦ (x i).2) hw⟩, hw, rfl⟩⟩
  map_mulN' _ := rfl

theorem subtype_def (S : NarySubhyperring m n H) : ⇑S.subtype = Subtype.val := by rfl

@[simp, grind =] theorem subtype_apply (S : NarySubhyperring m n H) (x : S) :
    S.subtype x = x.1 := by rfl

/-- The subhyperring inclusion `S.subtype` is injective. -/
theorem subtype_injective (S : NarySubhyperring m n H) : Function.Injective S.subtype :=
  Subtype.val_injective

end NarySubhyperring

/-! ### Section 2: Hyperideal Pullback (`comap`), Kernel (`ker`), and Pushforward (`map`) -/

namespace NaryHyperideal
open CanonicalNaryHypergroup CommKrasnerNaryHyperring
variable {m n : ℕ} {H₁ H₂ H₃ : Type*}
  [Zero H₁] [Neg H₁] [One H₁] [Zero H₂] [Neg H₂] [One H₂] [Zero H₃] [Neg H₃] [One H₃]
  [CommKrasnerNaryHyperring m n H₁] [CommKrasnerNaryHyperring m n H₂]
  [CommKrasnerNaryHyperring m n H₃]

/-- Pullback (preimage) of a hyperideal `I₂` along a good homomorphism `f`. -/
def comap (f : KrasnerNaryHom m n H₁ H₂) (I₂ : NaryHyperideal m n H₂) :
    NaryHyperideal m n H₁ where
  carrier := f ⁻¹' (I₂ : Set H₂)
  zero_mem' := by change f 0 ∈ I₂; rw [f.map_zero]; exact I₂.zero_mem
  haddN_subset' {x} hx z hz := by
    change f z ∈ I₂
    have hmem : f z ∈ f '' HyperAddN.haddN x := ⟨z, hz, rfl⟩
    rw [f.image_haddN] at hmem; exact I₂.haddN_subset (fun i ↦ hx i) hmem
  neg_mem' {a} ha := by change f (-a) ∈ I₂; rw [f.map_neg]; exact I₂.neg_mem ha
  mulN_mem' i {a} ha := by
    change f (HyperMulN.mulN a) ∈ I₂; rw [f.map_mulN]; exact I₂.mulN_mem i ha

@[simp] theorem coe_comap (f : KrasnerNaryHom m n H₁ H₂) (I₂ : NaryHyperideal m n H₂) :
    (comap f I₂ : Set H₁) = f ⁻¹' (I₂ : Set H₂) := by rfl

@[simp, grind =] theorem mem_comap {f : KrasnerNaryHom m n H₁ H₂}
    {I₂ : NaryHyperideal m n H₂} {x : H₁} : x ∈ comap f I₂ ↔ f x ∈ I₂ := by rfl

@[simp] theorem comap_id (I : NaryHyperideal m n H₁) :
    comap (KrasnerNaryHom.id m n H₁) I = I := SetLike.ext fun _ ↦ by simp

theorem comap_comp (g : KrasnerNaryHom m n H₂ H₃) (f : KrasnerNaryHom m n H₁ H₂)
    (I₃ : NaryHyperideal m n H₃) : comap (g.comp f) I₃ = comap f (comap g I₃) :=
  SetLike.ext fun _ ↦ by simp

theorem comap_mono {f : KrasnerNaryHom m n H₁ H₂} {I J : NaryHyperideal m n H₂} (h : I ≤ J) :
    comap f I ≤ comap f J := fun _ hx ↦ h hx

@[simp] theorem comap_top (f : KrasnerNaryHom m n H₁ H₂) :
    comap f (⊤ : NaryHyperideal m n H₂) = ⊤ := SetLike.ext fun _ ↦ by simp

@[simp] theorem comap_inf (f : KrasnerNaryHom m n H₁ H₂) (I J : NaryHyperideal m n H₂) :
    comap f (I ⊓ J) = comap f I ⊓ comap f J := SetLike.ext fun _ ↦ by simp

/-- Kernel hyperideal `ker f = comap f ⊥` of a good homomorphism `f`. -/
def ker (f : KrasnerNaryHom m n H₁ H₂) : NaryHyperideal m n H₁ := comap f ⊥

theorem ker_def (f : KrasnerNaryHom m n H₁ H₂) : ker f = comap f ⊥ := by rfl

@[simp, grind =] theorem mem_ker {f : KrasnerNaryHom m n H₁ H₂} {x : H₁} :
    x ∈ ker f ↔ f x = 0 := by rfl

/-- A good homomorphism is injective if and only if its kernel is `⊥`. -/
theorem ker_eq_bot_iff {f : KrasnerNaryHom m n H₁ H₂} :
    ker f = ⊥ ↔ Function.Injective f := by
  constructor
  · intro hker x y hxy
    have h0 : (0 : H₂) ∈ f '' pairSum x (-y) := by
      rw [f.image_pairSum, f.map_neg, hxy]; exact zero_mem_pairSum_iff.mpr rfl
    rcases h0 with ⟨z, hz, hfz⟩
    have hz0 : z = 0 := by
      have hzker : z ∈ ker f := mem_ker.mpr hfz
      rwa [hker, mem_bot] at hzker
    rw [hz0, zero_mem_pairSum_iff] at hz
    simpa only [CanonicalNaryHypergroup.neg_neg] using (congrArg (- ·) hz).symm
  · intro hinj
    refine SetLike.ext fun x ↦ ?_
    rw [mem_ker, mem_bot]
    exact ⟨fun hx ↦ hinj (hx.trans f.map_zero.symm), fun hx ↦ hx ▸ f.map_zero⟩

/-- Pushforward hyperideal `map f I₁ = span (f '' I₁)` along a good homomorphism `f`. -/
def map (f : KrasnerNaryHom m n H₁ H₂) (I₁ : NaryHyperideal m n H₁) :
    NaryHyperideal m n H₂ := span (f '' (I₁ : Set H₁))

theorem map_def (f : KrasnerNaryHom m n H₁ H₂) (I₁ : NaryHyperideal m n H₁) :
    map f I₁ = span (f '' (I₁ : Set H₁)) := by rfl

/-- `(map f, comap f)` forms a Galois connection between hyperideal lattices. -/
theorem gc_map_comap (f : KrasnerNaryHom m n H₁ H₂) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ span_le.trans Set.image_subset_iff

theorem map_mono {f : KrasnerNaryHom m n H₁ H₂} {I J : NaryHyperideal m n H₁} (h : I ≤ J) :
    map f I ≤ map f J := (gc_map_comap f).monotone_l h

/-- When `f` is surjective, the carrier of `map f I₁` is the direct image `f '' I₁`. -/
theorem coe_map_of_surjective {f : KrasnerNaryHom m n H₁ H₂} (hf : Function.Surjective f)
    (I₁ : NaryHyperideal m n H₁) : (map f I₁ : Set H₂) = f '' (I₁ : Set H₁) := by
  classical
  let J : NaryHyperideal m n H₂ :=
    { carrier := f '' (I₁ : Set H₁)
      zero_mem' := ⟨0, I₁.zero_mem, f.map_zero⟩
      haddN_subset' := fun {y} hy z hz ↦ by
        choose x hxI hfx using hy
        have hyfun : y = f ∘ x := funext fun i ↦ (hfx i).symm
        rw [hyfun, ← f.image_haddN] at hz
        rcases hz with ⟨w, hw, rfl⟩
        exact ⟨w, I₁.haddN_subset hxI hw, rfl⟩
      neg_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, I₁.neg_mem ha, f.map_neg a⟩
      mulN_mem' := fun i {b} hb ↦ by
        rcases hb with ⟨a, haI, hfa⟩
        choose pre hpre using fun j : Fin n ↦ hf (b j)
        let x : Fin n → H₁ := Function.update pre i a
        have hfx : f ∘ x = b := funext fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp [x, hfa]
          · simp [x, hj, hpre j]
        have hxi : x i ∈ I₁ := by simpa [x] using haI
        exact ⟨HyperMulN.mulN x, I₁.mulN_mem i hxi, by rw [f.map_mulN, hfx]⟩ }
  exact Set.Subset.antisymm (span_le.mpr (Set.Subset.refl (J : Set H₂))) subset_span

theorem mem_map_of_surjective {f : KrasnerNaryHom m n H₁ H₂} (hf : Function.Surjective f)
    {I₁ : NaryHyperideal m n H₁} {y : H₂} : y ∈ map f I₁ ↔ ∃ x ∈ I₁, f x = y := by
  rw [← SetLike.mem_coe, coe_map_of_surjective hf]; rfl

/-- For a surjective good homomorphism `f` and `ker f ≤ I₁`, `comap f (map f I₁) = I₁`. -/
theorem comap_map_of_ker_le {f : KrasnerNaryHom m n H₁ H₂} (hf : Function.Surjective f)
    {I₁ : NaryHyperideal m n H₁} (hker : ker f ≤ I₁) : comap f (map f I₁) = I₁ := by
  refine le_antisymm (fun x hx ↦ ?_) ((gc_map_comap f).le_u_l I₁)
  rcases (mem_map_of_surjective hf).mp hx with ⟨a, ha, hax⟩
  have h0 : (0 : H₂) ∈ f '' pairSum x (-a) := by
    rw [f.image_pairSum, f.map_neg, ← hax]; exact zero_mem_pairSum_iff.mpr rfl
  rcases h0 with ⟨k, hk, hfk⟩
  exact I₁.pairSum_subset (hker (mem_ker.mpr hfk)) ha
    (by simpa only [CanonicalNaryHypergroup.neg_neg] using (mem_pairSum_rev hk).1)

/-- For a surjective good homomorphism `f`, `map f (comap f I₂) = I₂`. -/
theorem map_comap_of_surjective {f : KrasnerNaryHom m n H₁ H₂} (hf : Function.Surjective f)
    (I₂ : NaryHyperideal m n H₂) : map f (comap f I₂) = I₂ := by
  refine le_antisymm ((gc_map_comap f).l_u_le I₂) (fun y hy ↦ ?_)
  obtain ⟨x, rfl⟩ := hf y
  exact (mem_map_of_surjective hf).mpr ⟨x, hy, rfl⟩

/-- Under a surjective `f` with `ker f ≤ I₁`, `map f I₁ = ⊤` if and only if `I₁ = ⊤`. -/
theorem map_eq_top_iff_of_ker_le {f : KrasnerNaryHom m n H₁ H₂} (hf : Function.Surjective f)
    {I₁ : NaryHyperideal m n H₁} (hker : ker f ≤ I₁) : map f I₁ = ⊤ ↔ I₁ = ⊤ := by
  constructor
  · intro htop; rw [← comap_map_of_ker_le hf hker, htop, comap_top]
  · intro htop
    rw [htop, eq_top_iff_one_mem, mem_map_of_surjective hf]
    exact ⟨1, trivial, f.map_one⟩

/-- Exact pullback of radicals along any good homomorphism:
`comap f (radical I₂) = radical (comap f I₂)`. -/
@[simp] theorem comap_radical (f : KrasnerNaryHom m n H₁ H₂) (I₂ : NaryHyperideal m n H₂) :
    comap f (radical I₂) = radical (comap f I₂) := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_comap, mem_radical_iff_mul₂Pow, mem_radical_iff_mul₂Pow]
  simp only [mem_comap, ← f.map_mul₂Pow]

/-- Pullback of the nilradical equals the radical of the kernel. -/
theorem comap_nilradical (f : KrasnerNaryHom m n H₁ H₂) :
    comap f (nilradical m n H₂) = radical (ker f) :=
  comap_radical f ⊥

/-- Any good homomorphism maps nilpotent elements to nilpotent elements. -/
theorem map_mem_nilradical (f : KrasnerNaryHom m n H₁ H₂) {x : H₁}
    (hx : x ∈ nilradical m n H₁) : f x ∈ nilradical m n H₂ := by
  rcases mem_nilradical_iff_mul₂Pow.mp hx with ⟨t, ht⟩
  exact mem_nilradical_iff_mul₂Pow.mpr ⟨t, by rw [← f.map_mul₂Pow, ht, f.map_zero]⟩

/-- An injective good homomorphism reflects membership in the nilradical. -/
theorem mem_nilradical_of_mem_nilradical_map {f : KrasnerNaryHom m n H₁ H₂}
    (hf : Function.Injective f) {x : H₁} :
    f x ∈ nilradical m n H₂ ↔ x ∈ nilradical m n H₁ := by
  change x ∈ comap f (nilradical m n H₂) ↔ x ∈ nilradical m n H₁
  rw [comap_nilradical, ker_eq_bot_iff.mpr hf, nilradical_def]

end NaryHyperideal

/-! ### Section 3: Coset Congruence and Quotient Krasner $(m, n)$-Hyperrings -/

namespace NaryAddSubhypergroup
open CanonicalNaryHypergroup
variable {m : ℕ} {H : Type*} [Zero H] [Neg H] [CanonicalNaryHypergroup m H]
variable {N : NaryAddSubhypergroup m H} {x y : H}

private lemma pairSum_neg_inter_nonempty_iff :
    (pairSum x (-y) ∩ (N : Set H)).Nonempty ↔ x ∈ pairSumSet (N : Set H) {y} := by
  simp only [Set.Nonempty, Set.mem_inter_iff, mem_pairSumSet_iff, Set.mem_singleton_iff,
    SetLike.mem_coe]
  exact ⟨fun ⟨a, ha, haN⟩ ↦ ⟨a, haN, y, rfl, by
      simpa only [CanonicalNaryHypergroup.neg_neg] using (mem_pairSum_rev ha).1⟩,
    fun ⟨a, haN, _, rfl, hx⟩ ↦ ⟨a, (mem_pairSum_rev hx).1, haN⟩⟩

/-- Coset congruence `Setoid H` associated to an additive subhypergroup `N`. -/
def quotientRel (N : NaryAddSubhypergroup m H) : Setoid H where
  r x y := (pairSum x (-y) ∩ (N : Set H)).Nonempty
  iseqv :=
    { refl x := ⟨0, zero_mem_pairSum_iff.mpr rfl, N.zero_mem⟩
      symm hxy := by
        rcases mem_pairSumSet_iff.mp (pairSum_neg_inter_nonempty_iff.mp hxy) with
          ⟨a, haN, _, rfl, hx⟩
        exact pairSum_neg_inter_nonempty_iff.mpr
          (mem_pairSumSet_iff.mpr ⟨-a, N.neg_mem haN, _, rfl, (mem_pairSum_rev hx).2⟩)
      trans {x _ z} hxy hyz := by
        rw [pairSum_neg_inter_nonempty_iff] at hxy hyz ⊢
        have hx : x ∈ pairSumSet (N : Set H) (pairSumSet (N : Set H) {z}) :=
          pairSumSet_mono Set.Subset.rfl (Set.singleton_subset_iff.mpr hyz) hxy
        rw [← pairSumSet_assoc] at hx
        exact pairSumSet_mono (N.pairSumSet_subset Set.Subset.rfl Set.Subset.rfl)
          Set.Subset.rfl hx }

theorem quotientRel_iff :
    N.quotientRel x y ↔ (pairSum x (-y) ∩ (N : Set H)).Nonempty := by rfl

/-- `N.quotientRel x y` holds if and only if `x` lies in the coset `pairSumSet N {y}`. -/
theorem quotientRel_iff_mem_pairSumSet :
    N.quotientRel x y ↔ x ∈ pairSumSet (N : Set H) {y} :=
  pairSum_neg_inter_nonempty_iff

/-- Two elements are congruent modulo `N` if and only if their cosets coincide:
`pairSumSet N {x} = pairSumSet N {y}`. -/
theorem quotientRel_iff_coset_eq :
    N.quotientRel x y ↔ pairSumSet (N : Set H) {x} = pairSumSet (N : Set H) {y} := by
  constructor
  · intro hxy
    have hsub : ∀ {u v : H}, N.quotientRel u v →
        pairSumSet (N : Set H) {u} ⊆ pairSumSet (N : Set H) {v} := by
      intro u v huv z hz
      have h1 : z ∈ pairSumSet (N : Set H) (pairSumSet (N : Set H) {v}) :=
        pairSumSet_mono Set.Subset.rfl
          (Set.singleton_subset_iff.mpr (quotientRel_iff_mem_pairSumSet.mp huv)) hz
      rw [← pairSumSet_assoc] at h1
      exact pairSumSet_mono (N.pairSumSet_subset Set.Subset.rfl Set.Subset.rfl) Set.Subset.rfl h1
    exact Set.Subset.antisymm (hsub hxy) (hsub (N.quotientRel.symm hxy))
  · intro hcoset
    apply quotientRel_iff_mem_pairSumSet.mpr
    rw [← hcoset]
    exact mem_pairSumSet_iff.mpr ⟨0, N.zero_mem, x, rfl, by simp⟩

/-- `HasQuotient` instance enabling `H ⧸ N` for `N : NaryAddSubhypergroup m H`. -/
instance instHasQuotient : HasQuotient H (NaryAddSubhypergroup m H) :=
  ⟨fun N ↦ _root_.Quotient N.quotientRel⟩

/-- Quotient carrier `H ⧸ N` modulo an additive subhypergroup `N`. -/
abbrev Quotient (N : NaryAddSubhypergroup m H) : Type _ := H ⧸ N

/-- Zero class on `H ⧸ N`. -/
instance instZeroQuotient (N : NaryAddSubhypergroup m H) : Zero (H ⧸ N) :=
  ⟨_root_.Quotient.mk N.quotientRel 0⟩

/-- Unary negation on `H ⧸ N`. -/
instance instNegQuotient (N : NaryAddSubhypergroup m H) : Neg (H ⧸ N) where
  neg := _root_.Quotient.map (- ·) fun x y hxy ↦ by
    rcases quotientRel_iff.mp hxy with ⟨a, ha, haN⟩
    exact quotientRel_iff.mpr ⟨-a, image_neg_pairSum x (-y) ▸ ⟨a, ha, rfl⟩, N.neg_mem haN⟩

private lemma forall₂_ofFn {α : Type*} {r : α → α → Prop} :
    ∀ {k : ℕ} {u v : Fin k → α}, (∀ i : Fin k, r (u i) (v i)) →
      List.Forall₂ r (List.ofFn u) (List.ofFn v)
  | 0, _, _, _ => List.Forall₂.nil
  | _ + 1, u, v, huv => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (huv 0) (forall₂_ofFn fun i ↦ huv i.succ)

private lemma pairSum_congr_subset {N : NaryAddSubhypergroup m H} {u₁ u₂ v₁ v₂ : H}
    (hu : N.quotientRel u₁ u₂) (hv : N.quotientRel v₁ v₂) :
    _root_.Quotient.mk N.quotientRel '' pairSum u₁ v₁ ⊆
      _root_.Quotient.mk N.quotientRel '' pairSum u₂ v₂ := by
  rintro _ ⟨z₁, hz₁, rfl⟩
  rw [quotientRel_iff_mem_pairSumSet] at hu hv
  have hz : z₁ ∈ pairSumSet (pairSumSet (N : Set H) {u₂}) (pairSumSet (N : Set H) {v₂}) := by
    rw [← pairSumSet_singleton_singleton] at hz₁
    exact pairSumSet_mono (Set.singleton_subset_iff.mpr hu)
      (Set.singleton_subset_iff.mpr hv) hz₁
  rw [pairSumSet_hadd_comm, pairSumSet_singleton_singleton] at hz
  have hz' := pairSumSet_mono (N.pairSumSet_subset Set.Subset.rfl Set.Subset.rfl)
    Set.Subset.rfl hz
  rcases mem_pairSumSet_iff.mp hz' with ⟨a, haN, z₂, hz₂, hz₁₂⟩
  exact ⟨z₂, hz₂, (_root_.Quotient.sound (quotientRel_iff_mem_pairSumSet.mpr
    (mem_pairSumSet_iff.mpr ⟨a, haN, z₂, rfl, hz₁₂⟩))).symm⟩

private lemma pairSumList_congr_subset (N : NaryAddSubhypergroup m H) :
    ∀ {l₁ l₂ : List H}, List.Forall₂ N.quotientRel l₁ l₂ →
      _root_.Quotient.mk N.quotientRel '' pairSumList l₁ ⊆
        _root_.Quotient.mk N.quotientRel '' pairSumList l₂
  | [], [], .nil => Set.Subset.rfl
  | a₁ :: l₁, a₂ :: l₂, .cons ha hl => by
    rintro _ ⟨z₁, hz₁, rfl⟩
    rw [pairSumList_cons, ← pairSumSet_singleton_left, mem_pairSumSet_iff] at hz₁
    rcases hz₁ with ⟨a', ha', u₁, hu₁, hzu⟩
    rw [Set.mem_singleton_iff.mp ha'] at hzu
    rcases pairSumList_congr_subset N hl ⟨u₁, hu₁, rfl⟩ with ⟨u₂, hu₂, hu12⟩
    rcases pairSum_congr_subset ha (_root_.Quotient.exact hu12.symm) ⟨z₁, hzu, rfl⟩ with
      ⟨z₂, hz₂, hz12⟩
    refine ⟨z₂, ?_, hz12⟩
    rw [pairSumList_cons, ← pairSumSet_singleton_left, mem_pairSumSet_iff]
    exact ⟨a₂, rfl, u₂, hu₂, hz₂⟩

private lemma image_haddN_congr {N : NaryAddSubhypergroup m H} {x y : Fin m → H}
    (hxy : ∀ i : Fin m, N.quotientRel (x i) (y i)) :
    _root_.Quotient.mk N.quotientRel '' HyperAddN.haddN x =
      _root_.Quotient.mk N.quotientRel '' HyperAddN.haddN y := by
  rw [haddN_eq_pairSumList, haddN_eq_pairSumList]
  exact Set.Subset.antisymm (pairSumList_congr_subset N (forall₂_ofFn hxy))
    (pairSumList_congr_subset N (forall₂_ofFn fun i ↦ N.quotientRel.symm (hxy i)))

/-- Quotient $m$-ary hyperaddition on `H ⧸ N`, sending `i ↦ [x i]` to `mk '' haddN x`. -/
noncomputable instance instHyperAddNQuotient (N : NaryAddSubhypergroup m H) :
    HyperAddN m (H ⧸ N) where
  haddN q := _root_.Quotient.mk N.quotientRel '' HyperAddN.haddN (fun i ↦ (q i).out)

private def mkQuot (N : NaryAddSubhypergroup m H) (x : H) : H ⧸ N :=
  _root_.Quotient.mk N.quotientRel x

private lemma quotient_mk_zero (N : NaryAddSubhypergroup m H) : mkQuot N 0 = 0 := rfl

private lemma quotient_mk_neg (N : NaryAddSubhypergroup m H) (x : H) :
    -(mkQuot N x) = mkQuot N (-x) := rfl

private lemma quotient_haddN_mk (N : NaryAddSubhypergroup m H) (x : Fin m → H) :
    HyperAddN.haddN (fun i : Fin m ↦ mkQuot N (x i)) = mkQuot N '' HyperAddN.haddN x :=
  image_haddN_congr fun _ ↦ _root_.Quotient.exact (_root_.Quotient.out_eq _)

/-- Canonical $m$-ary hypergroup structure on the quotient `H ⧸ N`. -/
noncomputable instance instCanonicalNaryHypergroupQuotient (N : NaryAddSubhypergroup m H) :
    CanonicalNaryHypergroup m (H ⧸ N) where
  toHyperAddN := instHyperAddNQuotient N
  two_le := CanonicalNaryHypergroup.two_le (m := m) (H := H)
  haddN_nonempty q := (CanonicalNaryHypergroup.haddN_nonempty _).image _
  haddN_assoc i j q := by
    have hm := CanonicalNaryHypergroup.two_le (m := m) (H := H)
    let y : Fin (m + m - 1) → H := fun s ↦ (q s).out
    have hq : q = fun s ↦ mkQuot N (y s) := funext fun s ↦ (_root_.Quotient.out_eq (q s)).symm
    have hAt : ∀ k : Fin m, haddNAt hm k q = mkQuot N '' haddNAt hm k y := fun k ↦ by
      have hin : innerSlice hm k q = fun t ↦ mkQuot N (innerSlice hm k y t) :=
        funext fun t ↦ by rw [innerSlice_apply, innerSlice_apply, hq]
      have hout : ∀ z : H, outerSlice hm k q (mkQuot N z) =
          fun s ↦ mkQuot N (outerSlice hm k y z s) := fun z ↦ funext fun s ↦ by
        simp only [outerSlice_apply]
        split_ifs <;> first | rfl | exact (_root_.Quotient.out_eq _).symm
      ext w; simp only [mem_haddNAt_iff, Set.mem_image]
      rw [hin, quotient_haddN_mk]; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, hw⟩
        rw [hout z, quotient_haddN_mk] at hw; rcases hw with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨z, hz, hu⟩, rfl⟩
      · rintro ⟨u, ⟨z, hz, hu⟩, rfl⟩
        refine ⟨mkQuot N z, ⟨z, hz, rfl⟩, ?_⟩
        rw [hout z, quotient_haddN_mk]; exact ⟨u, hu, rfl⟩
    rw [hAt i, hAt j, CanonicalNaryHypergroup.haddN_assoc i j y]
  haddN_comm σ q := by
    let x : Fin m → H := fun i ↦ (q i).out
    have hq : q = fun i ↦ mkQuot N (x i) := funext fun i ↦ (_root_.Quotient.out_eq (q i)).symm
    have hcomp : q ∘ σ = fun i ↦ mkQuot N ((x ∘ σ) i) := by rw [hq]; rfl
    rw [hcomp, quotient_haddN_mk, hq, quotient_haddN_mk, CanonicalNaryHypergroup.haddN_comm]
  haddN_zero qa := by
    obtain ⟨a, rfl⟩ := _root_.Quotient.exists_rep qa
    change HyperAddN.haddN (repPrefix (k := m) 1 (mkQuot N a) (0 : H ⧸ N)) = {mkQuot N a}
    have hrep : repPrefix (k := m) 1 (mkQuot N a) (0 : H ⧸ N) =
        fun i ↦ mkQuot N (repPrefix (k := m) 1 a 0 i) := funext fun i ↦ by
      simp only [repPrefix_apply]; split_ifs <;> rfl
    rw [hrep, quotient_haddN_mk, CanonicalNaryHypergroup.haddN_zero, Set.image_singleton]
  neg_zero' := by exact congrArg (mkQuot N) CanonicalNaryHypergroup.neg_zero
  zero_mem_haddN_neg qa := by
    obtain ⟨a, rfl⟩ := _root_.Quotient.exists_rep qa
    change mkQuot N 0 ∈ HyperAddN.haddN (pairTuple (k := m) (mkQuot N a) (-(mkQuot N a)) 0)
    have hpair : pairTuple (k := m) (mkQuot N a) (-(mkQuot N a)) (0 : H ⧸ N) =
        fun i ↦ mkQuot N (pairTuple (k := m) a (-a) 0 i) := funext fun i ↦ by
      simp only [pairTuple_apply]; split_ifs <;> rfl
    rw [hpair, quotient_haddN_mk]
    exact ⟨0, CanonicalNaryHypergroup.zero_mem_haddN_neg a, rfl⟩
  eq_neg_of_zero_mem_haddN {qa qb} h := by
    obtain ⟨a, rfl⟩ := _root_.Quotient.exists_rep qa
    obtain ⟨b, rfl⟩ := _root_.Quotient.exists_rep qb
    change mkQuot N 0 ∈ HyperAddN.haddN (pairTuple (k := m) (mkQuot N a) (mkQuot N b) 0) at h
    have hpair : pairTuple (k := m) (mkQuot N a) (mkQuot N b) (0 : H ⧸ N) =
        fun i ↦ mkQuot N (pairTuple (k := m) a b 0 i) := funext fun i ↦ by
      simp only [pairTuple_apply]; split_ifs <;> rfl
    rw [hpair, quotient_haddN_mk] at h
    rcases h with ⟨z, hz, hz0⟩
    have hzN : z ∈ N := by
      have hrel := quotientRel_iff_mem_pairSumSet.mp (_root_.Quotient.exact hz0)
      rwa [pairSumSet_zero_right] at hrel
    have hrev : b ∈ pairSum (-a) z := (mem_pairSum_rev hz).2
    change mkQuot N b = -(mkQuot N a)
    rw [quotient_mk_neg]
    exact _root_.Quotient.sound (quotientRel_iff_mem_pairSumSet.mpr
      (mem_pairSumSet_iff.mpr ⟨z, hzN, -a, rfl, by rwa [pairSum_comm]⟩))
  mem_haddN_rev {qa} {qx} hqa i := by
    obtain ⟨a, rfl⟩ := _root_.Quotient.exists_rep qa
    let x : Fin m → H := fun j ↦ (qx j).out
    have hqx : qx = fun j ↦ mkQuot N (x j) := funext fun j ↦ (_root_.Quotient.out_eq (qx j)).symm
    change mkQuot N a ∈ HyperAddN.haddN qx at hqa
    rw [hqx, quotient_haddN_mk] at hqa
    rcases hqa with ⟨z, hz, hza⟩
    have haz : a ∈ pairSumSet (N : Set H) {z} :=
      quotientRel_iff_mem_pairSumSet.mp (_root_.Quotient.exact hza.symm)
    rcases mem_pairSumSet_iff.mp haz with ⟨n, hn, z', hz', han⟩
    rw [Set.mem_singleton_iff.mp hz'] at han
    have hm := CanonicalNaryHypergroup.two_le (m := m) (H := H)
    let i₀ : Fin m := ⟨0, by omega⟩
    let σ : Equiv.Perm (Fin m) := Equiv.swap i₀ i
    have hza' : z ∈ pairSumList (List.ofFn (x ∘ σ)) := by
      rw [← haddN_eq_pairSumList, CanonicalNaryHypergroup.haddN_comm]; exact hz
    let tail : List H := List.ofFn fun j : Fin (m - 1) ↦ x (σ ⟨j.1 + 1, by omega⟩)
    have hof : List.ofFn (x ∘ σ) = x i :: tail :=
      List.ext_getElem (by simp [tail]; omega) fun k _ _ ↦ by
        rw [List.getElem_ofFn]; cases k with | zero => simp [σ, i₀] | succ k => simp [tail]
    rw [hof, pairSumList_cons, ← pairSumSet_singleton_left, mem_pairSumSet_iff] at hza'
    rcases hza' with ⟨xi', hxi', s, hs, hzs⟩
    rw [Set.mem_singleton_iff.mp hxi'] at hzs
    have has : a ∈ pairSumSet (pairSum n (x i)) {s} := by
      rw [← pairSumSet_singleton_singleton n (x i), pairSumSet_assoc,
        pairSumSet_singleton_singleton]
      exact mem_pairSumSet_iff.mpr ⟨n, rfl, z, hzs, han⟩
    rw [pairSumSet_singleton_right, Hyperop.mem_hopRight_iff] at has
    rcases has with ⟨x', hx', hax'⟩
    have hmkx : mkQuot N x' = mkQuot N (x i) :=
      _root_.Quotient.sound (quotientRel_iff_mem_pairSumSet.mpr
        (mem_pairSumSet_iff.mpr ⟨n, hn, x i, rfl, hx'⟩))
    have hrev : x' ∈ pairSum a (-s) := (mem_pairSum_rev hax').1
    have hneg_s : -s ∈ pairSumList (tail.map (- ·)) :=
      image_neg_pairSumList tail ▸ ⟨s, hs, rfl⟩
    let upd : Fin m → H := Function.update (fun j ↦ -x j) i a
    have hof2 : List.ofFn (upd ∘ σ) = a :: tail.map (- ·) :=
      List.ext_getElem (by simp [tail]; omega) fun k h1 _ ↦ by
        rw [List.getElem_ofFn]; cases k with
        | zero => simp [upd, σ, i₀]
        | succ k =>
          have hne : σ ⟨k + 1, by simp only [List.length_ofFn] at h1; exact h1⟩ ≠ i := by
            intro h
            have h0 := σ.injective (h.trans (Equiv.swap_apply_left i₀ i).symm)
            exact absurd (congrArg Fin.val h0) (by simp [i₀])
          simp [upd, tail, hne]
    have hx'mem : x' ∈ HyperAddN.haddN upd := by
      rw [← CanonicalNaryHypergroup.haddN_comm σ upd, haddN_eq_pairSumList, hof2,
        pairSumList_cons, ← pairSumSet_singleton_left, mem_pairSumSet_iff]
      exact ⟨a, rfl, -s, hneg_s, hrev⟩
    have hqupd : Function.update (fun j ↦ -qx j) i (mkQuot N a) =
        fun j ↦ mkQuot N (upd j) := funext fun j ↦ by
      rw [hqx]; by_cases hj : j = i <;> simp [upd, hj, quotient_mk_neg]
    change qx i ∈ HyperAddN.haddN (Function.update (fun j ↦ -qx j) i (mkQuot N a))
    rw [hqupd, quotient_haddN_mk, hqx]
    exact ⟨x', hx'mem, hmkx⟩

end NaryAddSubhypergroup

namespace NaryHyperideal
open CanonicalNaryHypergroup CommKrasnerNaryHyperring
variable {m n : ℕ} {H : Type*} [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H]

/-- `HasQuotient` instance enabling `H ⧸ J` for a hyperideal `J`. -/
instance instHasQuotient : HasQuotient H (NaryHyperideal m n H) :=
  ⟨fun J ↦ H ⧸ J.toNaryAddSubhypergroup⟩

/-- Quotient carrier `H ⧸ J` of a commutative Krasner $(m, n)$-hyperring modulo `J`. -/
abbrev Quotient (J : NaryHyperideal m n H) : Type _ := H ⧸ J

/-- Zero class on `H ⧸ J`, inherited from `J.toNaryAddSubhypergroup`. -/
instance instZeroQuotient (J : NaryHyperideal m n H) : Zero (H ⧸ J) :=
  NaryAddSubhypergroup.instZeroQuotient J.toNaryAddSubhypergroup

/-- Unary negation on `H ⧸ J`, inherited from `J.toNaryAddSubhypergroup`. -/
instance instNegQuotient (J : NaryHyperideal m n H) : Neg (H ⧸ J) :=
  NaryAddSubhypergroup.instNegQuotient J.toNaryAddSubhypergroup

/-- Quotient $m$-ary hyperaddition on `H ⧸ J`, inherited from `J.toNaryAddSubhypergroup`. -/
noncomputable instance instHyperAddNQuotient (J : NaryHyperideal m n H) : HyperAddN m (H ⧸ J) :=
  NaryAddSubhypergroup.instHyperAddNQuotient J.toNaryAddSubhypergroup

/-- Canonical $m$-ary hypergroup structure on `H ⧸ J`, inherited from
`J.toNaryAddSubhypergroup`. -/
noncomputable instance instCanonicalNaryHypergroupQuotient (J : NaryHyperideal m n H) :
    CanonicalNaryHypergroup m (H ⧸ J) :=
  NaryAddSubhypergroup.instCanonicalNaryHypergroupQuotient J.toNaryAddSubhypergroup

/-- Congruence compatibility of `mul₂` modulo a hyperideal `J`. -/
theorem quotientRel_mul₂ {J : NaryHyperideal m n H} {x₁ x₂ y₁ y₂ : H}
    (hx : J.toNaryAddSubhypergroup.quotientRel x₁ x₂)
    (hy : J.toNaryAddSubhypergroup.quotientRel y₁ y₂) :
    J.toNaryAddSubhypergroup.quotientRel (mul₂ x₁ y₁) (mul₂ x₂ y₂) := by
  rcases mem_pairSumSet_iff.mp (NaryAddSubhypergroup.quotientRel_iff_mem_pairSumSet.mp hx) with
    ⟨a, haJ, x₂', hx₂', hxa⟩
  rw [Set.mem_singleton_iff.mp hx₂'] at hxa
  rcases mem_pairSumSet_iff.mp (NaryAddSubhypergroup.quotientRel_iff_mem_pairSumSet.mp hy) with
    ⟨b, hbJ, y₂', hy₂', hyb⟩
  rw [Set.mem_singleton_iff.mp hy₂'] at hyb
  have h₁ : mul₂ x₁ y₁ ∈ pairSum (mul₂ a y₁) (mul₂ x₂ y₁) := pairSum_mul₂_mem hxa
  have h₂ : mul₂ x₂ y₁ ∈ pairSum (mul₂ x₂ b) (mul₂ x₂ y₂) := mul₂_pairSum_mem hyb
  exact J.toNaryAddSubhypergroup.quotientRel.trans
    (NaryAddSubhypergroup.quotientRel_iff_mem_pairSumSet.mpr
      (mem_pairSumSet_iff.mpr ⟨mul₂ a y₁, J.mul₂_mem_right y₁ haJ, mul₂ x₂ y₁, rfl, h₁⟩))
    (NaryAddSubhypergroup.quotientRel_iff_mem_pairSumSet.mpr
      (mem_pairSumSet_iff.mpr ⟨mul₂ x₂ b, J.mul₂_mem_left x₂ hbJ, mul₂ x₂ y₂, rfl, h₂⟩))

private lemma quotientRel_listProd₂ (J : NaryHyperideal m n H) :
    ∀ {l₁ l₂ : List H}, List.Forall₂ J.toNaryAddSubhypergroup.quotientRel l₁ l₂ →
      J.toNaryAddSubhypergroup.quotientRel (listProd₂ l₁) (listProd₂ l₂)
  | [], [], .nil => J.toNaryAddSubhypergroup.quotientRel.refl 1
  | _ :: _, _ :: _, .cons ha hl => quotientRel_mul₂ ha (quotientRel_listProd₂ J hl)

private lemma forall₂_ofFn_ideal {α : Type*} {r : α → α → Prop} :
    ∀ {k : ℕ} {u v : Fin k → α}, (∀ i : Fin k, r (u i) (v i)) →
      List.Forall₂ r (List.ofFn u) (List.ofFn v)
  | 0, _, _, _ => List.Forall₂.nil
  | _ + 1, u, v, huv => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (huv 0) (forall₂_ofFn_ideal fun i ↦ huv i.succ)

/-- Congruence compatibility of `mulN` modulo a hyperideal `J`. -/
theorem quotientRel_mulN {J : NaryHyperideal m n H} {x y : Fin n → H}
    (hxy : ∀ i : Fin n, J.toNaryAddSubhypergroup.quotientRel (x i) (y i)) :
    J.toNaryAddSubhypergroup.quotientRel (HyperMulN.mulN x) (HyperMulN.mulN y) := by
  rw [mulN_eq_listProd, mulN_eq_listProd]
  exact quotientRel_listProd₂ J (forall₂_ofFn_ideal hxy)

/-- Multiplicative scalar identity `[1]` on `H ⧸ J`. -/
instance instOneQuotient (J : NaryHyperideal m n H) : One (H ⧸ J) :=
  ⟨_root_.Quotient.mk J.toNaryAddSubhypergroup.quotientRel 1⟩

/-- Quotient $n$-ary multiplication on `H ⧸ J`, lifting `HyperMulN.mulN` via representatives. -/
noncomputable instance instHyperMulNQuotient (J : NaryHyperideal m n H) :
    HyperMulN n (H ⧸ J) where
  mulN q := _root_.Quotient.mk J.toNaryAddSubhypergroup.quotientRel
    (HyperMulN.mulN (fun i ↦ (q i).out))

private def mkQuotIdeal (J : NaryHyperideal m n H) (x : H) : H ⧸ J :=
  _root_.Quotient.mk J.toNaryAddSubhypergroup.quotientRel x

private lemma quotient_mulN_mk (J : NaryHyperideal m n H) (x : Fin n → H) :
    HyperMulN.mulN (fun i : Fin n ↦ mkQuotIdeal J (x i)) =
      mkQuotIdeal J (HyperMulN.mulN x) :=
  _root_.Quotient.sound
    (quotientRel_mulN fun _ ↦ _root_.Quotient.exact (_root_.Quotient.out_eq _))

private lemma quotient_haddN_mk_ideal (J : NaryHyperideal m n H) (x : Fin m → H) :
    HyperAddN.haddN (fun i : Fin m ↦ mkQuotIdeal J (x i)) =
      mkQuotIdeal J '' HyperAddN.haddN x :=
  NaryAddSubhypergroup.quotient_haddN_mk J.toNaryAddSubhypergroup x

/-- Commutative Krasner $(m, n)$-hyperring structure on the quotient `H ⧸ J`. -/
noncomputable instance instCommKrasnerNaryHyperringQuotient (J : NaryHyperideal m n H) :
    CommKrasnerNaryHyperring m n (H ⧸ J) where
  toCanonicalNaryHypergroup := instCanonicalNaryHypergroupQuotient J
  toHyperMulN := instHyperMulNQuotient J
  two_le_n := CommKrasnerNaryHyperring.two_le_n (m := m) (n := n) (H := H)
  mulN_assoc i j q := by
    have hn := CommKrasnerNaryHyperring.two_le_n (m := m) (n := n) (H := H)
    let y : Fin (n + n - 1) → H := fun s ↦ (q s).out
    have hq : q = fun s ↦ mkQuotIdeal J (y s) :=
      funext fun s ↦ (_root_.Quotient.out_eq (q s)).symm
    have hAt : ∀ k : Fin n, mulNAt hn k q = mkQuotIdeal J (mulNAt hn k y) := fun k ↦ by
      rw [mulNAt_def, mulNAt_def]
      have hin : innerSlice hn k q = fun t ↦ mkQuotIdeal J (innerSlice hn k y t) :=
        funext fun t ↦ by rw [innerSlice_apply, innerSlice_apply, hq]
      rw [hin, quotient_mulN_mk]
      have hout : outerSlice hn k q (mkQuotIdeal J (HyperMulN.mulN (innerSlice hn k y))) =
          fun s ↦ mkQuotIdeal J (outerSlice hn k y (HyperMulN.mulN (innerSlice hn k y)) s) :=
        funext fun s ↦ by
          simp only [outerSlice_apply]
          split_ifs <;> first | rfl | exact (_root_.Quotient.out_eq _).symm
      rw [hout, quotient_mulN_mk]
    rw [hAt i, hAt j, CommKrasnerNaryHyperring.mulN_assoc i j y]
  mulN_comm σ q := by
    let x : Fin n → H := fun i ↦ (q i).out
    have hq : q = fun i ↦ mkQuotIdeal J (x i) :=
      funext fun i ↦ (_root_.Quotient.out_eq (q i)).symm
    have hcomp : q ∘ σ = fun i ↦ mkQuotIdeal J ((x ∘ σ) i) := by rw [hq]; rfl
    rw [hcomp, quotient_mulN_mk, hq, quotient_mulN_mk, CommKrasnerNaryHyperring.mulN_comm]
  mulN_haddN i qa qx := by
    let a : Fin n → H := fun j ↦ (qa j).out
    let x : Fin m → H := fun k ↦ (qx k).out
    have hqa : qa = fun j ↦ mkQuotIdeal J (a j) :=
      funext fun j ↦ (_root_.Quotient.out_eq (qa j)).symm
    have hqx : qx = fun k ↦ mkQuotIdeal J (x k) :=
      funext fun k ↦ (_root_.Quotient.out_eq (qx k)).symm
    have hupd : ∀ u : H, Function.update qa i (mkQuotIdeal J u) =
        fun j ↦ mkQuotIdeal J (Function.update a i u j) := fun u ↦ funext fun j ↦ by
      rw [hqa]; by_cases hj : j = i <;> simp [hj]
    rw [hqx, quotient_haddN_mk_ideal, Set.image_image]
    have hlhs : (fun u ↦ HyperMulN.mulN (Function.update qa i (mkQuotIdeal J u))) =
        fun u ↦ mkQuotIdeal J (HyperMulN.mulN (Function.update a i u)) := funext fun u ↦ by
      rw [hupd u, quotient_mulN_mk]
    rw [hlhs, ← Set.image_image, CommKrasnerNaryHyperring.mulN_haddN i a x,
      ← quotient_haddN_mk_ideal]
    congr 1; funext k; rw [hupd (x k), quotient_mulN_mk]
  mulN_zero i qa ha := by
    let a : Fin n → H := Function.update (fun j ↦ (qa j).out) i 0
    have h0 : mkQuotIdeal J 0 = (0 : H ⧸ J) := rfl
    have hqa : qa = fun j ↦ mkQuotIdeal J (a j) := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; rw [show a j = 0 by simp [a], h0]; exact ha
      · simp only [a, Function.update_of_ne hj]
        exact (_root_.Quotient.out_eq (qa j)).symm
    rw [hqa, quotient_mulN_mk, CommKrasnerNaryHyperring.mulN_zero i a (by simp [a]), h0]
  mulN_one qa := by
    obtain ⟨a, rfl⟩ := _root_.Quotient.exists_rep qa
    change HyperMulN.mulN (repPrefix (k := n) 1 (mkQuotIdeal J a) (1 : H ⧸ J)) = mkQuotIdeal J a
    have hrep : repPrefix (k := n) 1 (mkQuotIdeal J a) (1 : H ⧸ J) =
        fun i ↦ mkQuotIdeal J (repPrefix (k := n) 1 a 1 i) := funext fun i ↦ by
      simp only [repPrefix_apply]; split_ifs <;> rfl
    rw [hrep, quotient_mulN_mk, CommKrasnerNaryHyperring.mulN_one]

/-- Canonical surjective good homomorphism `H → H ⧸ J`. -/
noncomputable def mkQ (J : NaryHyperideal m n H) : KrasnerNaryHom m n H (H ⧸ J) where
  toFun := _root_.Quotient.mk J.toNaryAddSubhypergroup.quotientRel
  map_zero' := rfl
  map_one' := rfl
  map_haddN' x := (quotient_haddN_mk_ideal J x).symm
  map_mulN' x := (quotient_mulN_mk J x).symm

theorem mkQ_def (J : NaryHyperideal m n H) :
    ⇑(mkQ J) = _root_.Quotient.mk J.toNaryAddSubhypergroup.quotientRel := by rfl

/-- The canonical quotient homomorphism `mkQ J` is surjective. -/
theorem mkQ_surjective (J : NaryHyperideal m n H) : Function.Surjective (mkQ J) := by
  rw [mkQ_def]; exact _root_.Quotient.mk_surjective

/-- Equality of quotient classes in `H ⧸ J` holds iff `x ∈ pairSumSet J {y}`. -/
theorem mkQ_eq_iff {J : NaryHyperideal m n H} {x y : H} :
    mkQ J x = mkQ J y ↔ x ∈ pairSumSet (J : Set H) {y} := by
  rw [mkQ_def]
  exact _root_.Quotient.eq.trans NaryAddSubhypergroup.quotientRel_iff_mem_pairSumSet

/-- Equality of quotient classes in `H ⧸ J` is equivalent to coset equality
`pairSumSet J {x} = pairSumSet J {y}`. -/
theorem mkQ_eq_iff_coset_eq {J : NaryHyperideal m n H} {x y : H} :
    mkQ J x = mkQ J y ↔ pairSumSet (J : Set H) {x} = pairSumSet (J : Set H) {y} := by
  rw [mkQ_def]
  exact _root_.Quotient.eq.trans NaryAddSubhypergroup.quotientRel_iff_coset_eq

/-- An element maps to `0 : H ⧸ J` if and only if it lies in `J`. -/
@[simp, grind =] theorem mkQ_eq_zero_iff {J : NaryHyperideal m n H} {x : H} :
    mkQ J x = 0 ↔ x ∈ J := by
  rw [← (mkQ J).map_zero, mkQ_eq_iff, pairSumSet_zero_right, SetLike.mem_coe]

/-- The kernel of `mkQ J` is `J`. -/
@[simp, grind =] theorem ker_mkQ (J : NaryHyperideal m n H) : ker (mkQ J) = J :=
  SetLike.ext fun _ ↦ by simp

/-- Nilradical correspondence modulo a hyperideal `J ≤ nilradical m n H`:
`mkQ J x ∈ nilradical m n (H ⧸ J) ↔ x ∈ nilradical m n H`. -/
theorem mem_nilradical_quotient_iff {J : NaryHyperideal m n H} (hJ : J ≤ nilradical m n H)
    {x : H} : mkQ J x ∈ nilradical m n (H ⧸ J) ↔ x ∈ nilradical m n H := by
  constructor
  · intro hx
    rcases mem_nilradical_iff_mul₂Pow.mp hx with ⟨t, ht⟩
    rw [← (mkQ J).map_mul₂Pow, mkQ_eq_zero_iff] at ht
    rcases mem_nilradical_iff_mul₂Pow.mp (hJ ht) with ⟨s, hs⟩
    rw [← mul₂Pow_mul] at hs
    exact mem_nilradical_iff_mul₂Pow.mpr ⟨t * s, hs⟩
  · exact map_mem_nilradical (mkQ J)

/-! ### Section 4: Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: the quotient of `NaryKrasner 3 2 NatSignHyper` by the proper nonzero
hyperideal of multiples of `3` is nontrivial and genuinely multivalued. -/
theorem exists_multivalued_nontrivial_quotient :
    ∃ (H : Type) (_ : Zero H) (_ : Neg H) (_ : One H) (hH : CommKrasnerNaryHyperring 3 2 H)
      (J : @NaryHyperideal 3 2 H _ _ _ hH),
      J ≠ ⊥ ∧ J ≠ ⊤ ∧
        @Nontrivial (@Quotient 3 2 H _ _ _ hH J) ∧
        ∃ q : Fin 3 → @Quotient 3 2 H _ _ _ hH J,
          (@HyperAddN.haddN 3 (@Quotient 3 2 H _ _ _ hH J)
            (@instCommKrasnerNaryHyperringQuotient 3 2 H _ _ _ hH J).toHyperAddN
            q).Nontrivial := by
  have : Fact (2 ≤ 3) := ⟨by decide⟩
  have : Fact (2 ≤ 2) := ⟨by decide⟩
  let mul3Ideal : Hyperideal NatSignHyper :=
    ⟨⟨{x : NatSignHyper | 3 ∣ x.val}, dvd_zero 3, by
        rintro ⟨a⟩ ⟨b⟩ (ha : 3 ∣ a) (hb : 3 ∣ b) ⟨z⟩ hz
        rw [NatSignHyper.hadd_mk, Set.mem_insert_iff, Set.mem_singleton_iff,
          NatSignHyper.mk.injEq, NatSignHyper.mk.injEq] at hz
        exact hz.elim (fun h ↦ h ▸ Nat.dvd_add ha hb)
          (fun h ↦ h ▸ by change 3 ∣ Nat.dist a b; rw [Nat.dist]; omega),
        fun ha ↦ ha⟩,
      fun r _ ha ↦ dvd_mul_of_dvd_right ha r.val, fun r ha ↦ dvd_mul_of_dvd_left ha r.val⟩
  let J : NaryHyperideal 3 2 (NaryKrasner 3 2 NatSignHyper) :=
    NaryKrasner.hyperidealOrderIso mul3Ideal
  have h1notJ : (1 : NaryKrasner 3 2 NatSignHyper) ∉ J := by
    intro h1; change 3 ∣ 1 at h1; omega
  have h2notJ : (⟨⟨2⟩⟩ : NaryKrasner 3 2 NatSignHyper) ∉ J := by
    intro h2; change 3 ∣ 2 at h2; omega
  have h10 : mkQ J (1 : NaryKrasner 3 2 NatSignHyper) ≠ 0 := fun h ↦
    h1notJ (mkQ_eq_zero_iff.mp h)
  have h20 : mkQ J (⟨⟨2⟩⟩ : NaryKrasner 3 2 NatSignHyper) ≠ 0 := fun h ↦
    h2notJ (mkQ_eq_zero_iff.mp h)
  refine ⟨NaryKrasner 3 2 NatSignHyper, inferInstance, inferInstance, inferInstance, inferInstance,
    J, ?_, ?_, ⟨mkQ J 1, 0, h10⟩, ![mkQ J 1, mkQ J 1, 0], ?_⟩
  · intro hbot
    have hmem : (⟨⟨3⟩⟩ : NaryKrasner 3 2 NatSignHyper) ∈ J := dvd_refl 3
    rw [hbot, mem_bot] at hmem
    have h30 : (3 : ℕ) = 0 := congrArg (·.val.val) hmem
    omega
  · intro htop
    exact h1notJ (htop ▸ mem_top 1)
  · have hvec : (![mkQ J 1, mkQ J 1, 0] : Fin 3 → Quotient J) =
        mkQ J ∘ (![1, 1, 0] : Fin 3 → NaryKrasner 3 2 NatSignHyper) := by
      ext i; fin_cases i <;> simp
    have hsum110 : ∀ w : NaryKrasner 3 2 NatSignHyper,
        w.val = ⟨2⟩ ∨ w.val = 0 →
          w ∈ HyperAddN.haddN (![1, 1, 0] : Fin 3 → NaryKrasner 3 2 NatSignHyper) := by
      intro w hw
      rw [NaryKrasner.mem_haddN_iff, show (List.ofFn fun i : Fin 3 ↦
            ((![1, 1, 0] : Fin 3 → NaryKrasner 3 2 NatSignHyper) i).val) = [1, 1, 0] from rfl,
          Polygroup.haddList_cons, Polygroup.haddList_cons, haddList_singleton,
          haddLeft_singleton, Polygroup.hadd_zero, mem_haddLeft_iff]
      refine ⟨1, rfl, NatSignHyper.hadd_mk 1 1 ▸ ?_⟩
      rcases hw with hw | hw <;> simp [hw]
    refine ⟨mkQ J ⟨⟨2⟩⟩, ?_, 0, ?_, h20⟩
    · rw [hvec, ← (mkQ J).image_haddN]
      exact ⟨⟨⟨2⟩⟩, hsum110 ⟨⟨2⟩⟩ (Or.inl rfl), rfl⟩
    · rw [hvec, ← (mkQ J).image_haddN]
      exact ⟨0, hsum110 0 (Or.inr rfl), (mkQ J).map_zero⟩

end NaryHyperideal

end PaperLib.KrasnerNaryHyperring

end
