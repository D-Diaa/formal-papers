module

public import PaperLib.Order.Lattice.LatticeSheaf
public import PaperLib.RingTheory.Spectrum.ZariskiLattice.Basic
public import Mathlib.Order.Hom.BoundedLattice

import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Joyal Universal Property and Functoriality of the Zariski Lattice

This module establishes Joyal's universal property for `RingTheory.ZariskiLattice R` via support
maps into arbitrary bounded distributive lattices, together with ring-homomorphism functoriality
and the `Order.IsLatticeBasis` instance on `RingTheory.ZariskiLattice.basicOpenSet R`.

## Main declarations

- `RingTheory.ZariskiSupport`: support maps $d \colon R \to L$ from a commutative ring into a
  bounded distributive lattice satisfying $d(1) = \top$, $d(0) = \bot$,
  $d(ab) = d(a) \sqcap d(b)$, and $d(a + b) \le d(a) \sqcup d(b)$, with `FunLike`, `@[ext]`, and
  sum/radical bounds.
- `RingTheory.ZariskiLattice.basicOpenSupport`: the universal support
  $D \colon R \to \mathcal{L}_R$.
- `RingTheory.ZariskiLattice.lift`, `RingTheory.ZariskiLattice.lift_unique`,
  `RingTheory.ZariskiLattice.universalEquiv`: the unique bounded lattice homomorphism
  $\mathcal{L}_R \to L$ extending any support $d \colon R \to L$ and the resulting equivalence
  `BoundedLatticeHom (ZariskiLattice R) L ≃ ZariskiSupport R L`.
- `RingTheory.ZariskiLattice.id_eq_lift_basicOpen`,
  `RingTheory.ZariskiLattice.exists_fin_sup_basicOpen`,
  `RingTheory.ZariskiLattice.instIsLatticeBasisBasicOpenSet`: uniqueness applied to the identity
  morphism, finite-join generation, and the `Order.IsLatticeBasis` instance for basic opens.
- `RingTheory.ZariskiLattice.mapHom`: functoriality sending a ring homomorphism `R →+* S` to a
  `BoundedLatticeHom (ZariskiLattice R) (ZariskiLattice S)`.
-/

public section

universe u v w

namespace RingTheory

/-- A support map from a commutative ring `R` to a bounded distributive lattice `L`, sending `1`
to `⊤`, `0` to `⊥`, products to meets, and sums below joins. -/
@[ext]
structure ZariskiSupport (R : Type u) (L : Type v)
    [CommRing R] [DistribLattice L] [BoundedOrder L] where
  /-- The underlying function of a support map. -/
  toFun : R → L
  /-- Support maps send `1` to `⊤`. -/
  map_one' : toFun 1 = ⊤
  /-- Support maps send `0` to `⊥`. -/
  map_zero' : toFun 0 = ⊥
  /-- Support maps turn multiplication into lattice meets. -/
  map_mul' (a b : R) : toFun (a * b) = toFun a ⊓ toFun b
  /-- Support maps send addition below the lattice join. -/
  map_add_le' (a b : R) : toFun (a + b) ≤ toFun a ⊔ toFun b

namespace ZariskiSupport

section Basic

variable {R : Type u} {L : Type v} [CommRing R] [DistribLattice L] [BoundedOrder L]

/-- `FunLike` coercion for `ZariskiSupport R L`. -/
instance instFunLikeZariskiSupport : FunLike (ZariskiSupport R L) R L where
  coe := ZariskiSupport.toFun
  coe_injective := by
    intro f g h
    cases f
    cases g
    congr

@[simp]
lemma toFun_eq_coe (d : ZariskiSupport R L) : d.toFun = d := rfl

@[simp]
lemma map_one (d : ZariskiSupport R L) : d 1 = ⊤ :=
  d.map_one'

@[simp]
lemma map_zero (d : ZariskiSupport R L) : d 0 = ⊥ :=
  d.map_zero'

@[simp]
lemma map_mul (d : ZariskiSupport R L) (a b : R) : d (a * b) = d a ⊓ d b :=
  d.map_mul' a b

lemma map_add_le (d : ZariskiSupport R L) (a b : R) : d (a + b) ≤ d a ⊔ d b :=
  d.map_add_le' a b

lemma map_mul_le_left (d : ZariskiSupport R L) (a b : R) : d (a * b) ≤ d a := by
  rw [map_mul]
  exact inf_le_left

lemma map_mul_le_right (d : ZariskiSupport R L) (a b : R) : d (a * b) ≤ d b := by
  rw [map_mul]
  exact inf_le_right

lemma map_dvd_le (d : ZariskiSupport R L) {a b : R} (h : a ∣ b) : d b ≤ d a := by
  obtain ⟨c, rfl⟩ := h
  exact d.map_mul_le_left a c

@[simp]
lemma map_pow_of_pos (d : ZariskiSupport R L) (a : R) {n : ℕ} (hn : 0 < n) :
    d (a ^ n) = d a := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, map_mul, ih (Nat.succ_pos k), inf_idem]

lemma map_le_pow (d : ZariskiSupport R L) (a : R) (n : ℕ) : d a ≤ d (a ^ n) := by
  cases n with
  | zero => simp
  | succ k => rw [map_pow_of_pos d a (Nat.succ_pos k)]

lemma map_finset_sum_le {ι : Type*} (d : ZariskiSupport R L) (s : Finset ι) (f : ι → R) :
    d (∑ i ∈ s, f i) ≤ s.sup fun i ↦ d (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact (d.map_add_le _ _).trans (sup_le_sup_left ih _)

private lemma map_le_sup_of_mem_listIdeal (d : ZariskiSupport R L) (α : List R) {x : R}
    (hx : x ∈ ZariskiLattice.listIdeal α) :
    d x ≤ Finset.univ.sup fun i : Fin α.length ↦ d α[i] := by
  rw [ZariskiLattice.listIdeal_def, Ideal.span, Submodule.mem_span_set] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  refine (d.map_finset_sum_le c.support fun b ↦ c b • b).trans (Finset.sup_le fun b hb ↦ ?_)
  have hb_mem : b ∈ α := hc (Finset.mem_coe.mp hb)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb_mem
  rw [smul_eq_mul]
  exact (d.map_mul_le_right _ _).trans
    (Finset.le_sup (f := fun j : Fin α.length ↦ d α[j]) (Finset.mem_univ ⟨i, hi⟩))

/-- Every element in the radical of `listIdeal α` maps below the finite join of `d` on `α`. -/
theorem map_le_sup_of_mem_radical (d : ZariskiSupport R L) (α : List R) {x : R}
    (hx : x ∈ (ZariskiLattice.listIdeal α).radical) :
    d x ≤ Finset.univ.sup fun i : Fin α.length ↦ d α[i] := by
  obtain ⟨n, hn⟩ := hx
  exact (d.map_le_pow x n).trans (d.map_le_sup_of_mem_listIdeal α hn)

end Basic

end ZariskiSupport

namespace ZariskiLattice

section BasicOpenSupport

variable (R : Type u) [CommRing R]

/-- The canonical support map `D : R → ZariskiLattice R`. -/
def basicOpenSupport : ZariskiSupport R (ZariskiLattice R) where
  toFun := basicOpen
  map_one' := basicOpen_one
  map_zero' := basicOpen_zero
  map_mul' := basicOpen_mul
  map_add_le' := basicOpen_add_le

end BasicOpenSupport

section BasicOpenSupportLemmas

variable {R : Type u} [CommRing R]

@[simp]
lemma basicOpenSupport_apply (r : R) : basicOpenSupport R r = basicOpen r := by rfl

section Universal

variable {L : Type v} [DistribLattice L] [BoundedOrder L]

/-- Universal bounded-lattice morphism `ZariskiLattice R → L` induced by a support map
`d : ZariskiSupport R L`. -/
def lift (d : ZariskiSupport R L) : BoundedLatticeHom (ZariskiLattice R) L where
  toFun x := Quotient.lift (fun α : List R ↦ Finset.univ.sup fun i : Fin α.length ↦ d α[i])
    (fun α β h ↦ by
      have hrel := (rel_def α β).mp (show Rel α β from h)
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
      · exact d.map_le_sup_of_mem_radical β (hrel.2 α[i] (List.getElem_mem _))
      · exact d.map_le_sup_of_mem_radical α (hrel.1 β[i] (List.getElem_mem _)))
    x.toQuotient
  map_sup' x y := by
    induction x using inductionOn with | h α =>
    induction y using inductionOn with | h β =>
    rw [ofList_sup]
    change (Finset.univ.sup fun i : Fin (α ++ β).length ↦ d (α ++ β)[i]) =
      (Finset.univ.sup fun i : Fin α.length ↦ d α[i]) ⊔
      (Finset.univ.sup fun i : Fin β.length ↦ d β[i])
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      have hmem : (α ++ β)[i] ∈ α ∨ (α ++ β)[i] ∈ β :=
        List.mem_append.mp (List.getElem_mem (l := α ++ β) i.isLt)
      rcases hmem with ha | hb
      · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ha
        exact (hjeq ▸ Finset.le_sup (f := fun k : Fin α.length ↦ d α[k])
          (Finset.mem_univ (⟨j, hj⟩ : Fin α.length))).trans le_sup_left
      · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hb
        exact (hjeq ▸ Finset.le_sup (f := fun k : Fin β.length ↦ d β[k])
          (Finset.mem_univ (⟨j, hj⟩ : Fin β.length))).trans le_sup_right
    · refine sup_le (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
      · have ha : α[i] ∈ α ++ β := List.mem_append_left β (List.getElem_mem (l := α) i.isLt)
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ha
        exact hjeq ▸ Finset.le_sup (f := fun k : Fin (α ++ β).length ↦ d (α ++ β)[k])
          (Finset.mem_univ (⟨j, hj⟩ : Fin (α ++ β).length))
      · have hb : β[i] ∈ α ++ β := List.mem_append_right α (List.getElem_mem (l := β) i.isLt)
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hb
        exact hjeq ▸ Finset.le_sup (f := fun k : Fin (α ++ β).length ↦ d (α ++ β)[k])
          (Finset.mem_univ (⟨j, hj⟩ : Fin (α ++ β).length))
  map_inf' x y := by
    induction x using inductionOn with | h α =>
    induction y using inductionOn with | h β =>
    rw [ofList_inf]
    change (Finset.univ.sup fun i : Fin (listMul α β).length ↦ d (listMul α β)[i]) =
      (Finset.univ.sup fun i : Fin α.length ↦ d α[i]) ⊓
      (Finset.univ.sup fun i : Fin β.length ↦ d β[i])
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      obtain ⟨a, ha, b, hb, hab⟩ :=
        mem_listMul_iff.mp (List.getElem_mem (l := listMul α β) i.isLt)
      change a * b = (listMul α β)[i] at hab
      obtain ⟨ia, hia, haeq⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨ib, hib, hbeq⟩ := List.mem_iff_getElem.mp hb
      change α[(⟨ia, hia⟩ : Fin α.length)] = a at haeq
      change β[(⟨ib, hib⟩ : Fin β.length)] = b at hbeq
      rw [← hab, d.map_mul]
      exact inf_le_inf
        (haeq ▸ Finset.le_sup (f := fun k : Fin α.length ↦ d α[k])
          (Finset.mem_univ (⟨ia, hia⟩ : Fin α.length)))
        (hbeq ▸ Finset.le_sup (f := fun k : Fin β.length ↦ d β[k])
          (Finset.mem_univ (⟨ib, hib⟩ : Fin β.length)))
    · simp only [Finset.sup_inf_distrib_right, Finset.sup_inf_distrib_left]
      refine Finset.sup_le fun ib _ ↦ Finset.sup_le fun ia _ ↦ ?_
      have hmem : α[ia] * β[ib] ∈ listMul α β :=
        mem_listMul_iff.mpr ⟨α[ia], List.getElem_mem (l := α) ia.isLt,
          β[ib], List.getElem_mem (l := β) ib.isLt, rfl⟩
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
      change (listMul α β)[(⟨k, hk⟩ : Fin (listMul α β).length)] = α[ia] * β[ib] at hkeq
      rw [← d.map_mul, ← hkeq]
      exact Finset.le_sup (f := fun j : Fin (listMul α β).length ↦ d (listMul α β)[j])
        (Finset.mem_univ (⟨k, hk⟩ : Fin (listMul α β).length))
  map_top' := by
    rw [top_def]
    change (Finset.univ.sup fun i : Fin ([1] : List R).length ↦ d ([1] : List R)[i]) = ⊤
    simp
  map_bot' := by
    rw [bot_def]
    change (Finset.univ.sup fun i : Fin ([] : List R).length ↦ d ([] : List R)[i]) = ⊥
    simp

@[simp]
lemma lift_ofList (d : ZariskiSupport R L) (α : List R) :
    lift d (ofList α) = Finset.univ.sup fun i : Fin α.length ↦ d α[i] := by rfl

@[simp]
lemma lift_basicOpen (d : ZariskiSupport R L) (r : R) :
    lift d (basicOpen r) = d r := by
  rw [basicOpen_def, lift_ofList]
  simp

/-- Uniqueness of the bounded lattice morphism extending a support map `d : ZariskiSupport R L`. -/
theorem lift_unique (d : ZariskiSupport R L) (φ : BoundedLatticeHom (ZariskiLattice R) L)
    (hφ : ∀ r : R, φ (basicOpen r) = d r) : φ = lift d := by
  ext x
  induction x using inductionOn with | h α =>
  nth_rw 1 [ofList_eq_finset_sup]
  rw [map_finset_sup, lift_ofList]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  exact hφ α[i]

section Equiv

variable (R) (L)

/-- Joyal's universal equivalence between bounded lattice morphisms out of `ZariskiLattice R`
and support maps out of `R`. -/
def universalEquiv :
    BoundedLatticeHom (ZariskiLattice R) L ≃ ZariskiSupport R L where
  toFun φ :=
    { toFun := fun r ↦ φ (basicOpen r)
      map_one' := by simp
      map_zero' := by simp
      map_mul' := fun a b ↦ by simp
      map_add_le' := fun a b ↦ by
        calc
          φ (basicOpen (a + b)) ≤ φ (basicOpen a ⊔ basicOpen b) :=
            OrderHomClass.mono φ (basicOpen_add_le a b)
          _ = φ (basicOpen a) ⊔ φ (basicOpen b) := map_sup φ _ _ }
  invFun := lift
  left_inv φ := (lift_unique _ φ fun _ ↦ rfl).symm
  right_inv d := by
    ext r
    simp

end Equiv

@[simp]
lemma universalEquiv_apply (φ : BoundedLatticeHom (ZariskiLattice R) L) (r : R) :
    universalEquiv R L φ r = φ (basicOpen r) := by rfl

@[simp]
lemma universalEquiv_symm_apply (d : ZariskiSupport R L) :
    (universalEquiv R L).symm d = lift d := by rfl

end Universal

end BasicOpenSupportLemmas

/-- The identity bounded lattice endomorphism on `ZariskiLattice R` coincides with the universal
lift of `basicOpenSupport R`. -/
theorem id_eq_lift_basicOpen (R : Type u) [CommRing R] :
    BoundedLatticeHom.id (ZariskiLattice R) = lift (basicOpenSupport R) :=
  lift_unique (basicOpenSupport R) (BoundedLatticeHom.id (ZariskiLattice R)) fun _ ↦ rfl

section BasicOpenSupportFinSup

variable {R : Type u} [CommRing R]

/-- Every element of `ZariskiLattice R` equals a finite join of basic opens in `basicOpenSet R`. -/
theorem exists_fin_sup_basicOpen (x : ZariskiLattice R) :
    ∃ (n : ℕ) (b : Fin n → ↥(basicOpenSet R)),
      (Finset.univ.sup fun i ↦ (b i : ZariskiLattice R)) = x := by
  induction x using inductionOn with | h α =>
  refine ⟨α.length, fun i ↦ ⟨basicOpen α[i], basicOpen_mem_basicOpenSet α[i]⟩, ?_⟩
  exact (ofList_eq_finset_sup α).symm

end BasicOpenSupportFinSup

/-- The subset `ZariskiLattice.basicOpenSet R` is a lattice basis of `ZariskiLattice R`. -/
instance instIsLatticeBasisBasicOpenSet (R : Type u) [CommRing R] :
    Order.IsLatticeBasis (basicOpenSet R) where
  top_mem := top_mem_basicOpenSet
  inf_mem _ _ ha hb := inf_mem_basicOpenSet ha hb
  exists_sup_eq := exists_fin_sup_basicOpen

section Functoriality

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] {T : Type w} [CommRing T]

/-- Functorial action of a ring homomorphism `f : R →+* S` on `ZariskiLattice`. -/
def mapHom (f : R →+* S) : BoundedLatticeHom (ZariskiLattice R) (ZariskiLattice S) :=
  lift
    { toFun := fun r ↦ basicOpen (f r)
      map_one' := by simp
      map_zero' := by simp
      map_mul' := fun a b ↦ by simp
      map_add_le' := fun a b ↦ by
        rw [map_add]
        exact basicOpen_add_le (f a) (f b) }

@[simp]
lemma mapHom_basicOpen (f : R →+* S) (r : R) :
    mapHom f (basicOpen r) = basicOpen (f r) :=
  lift_basicOpen _ r

@[simp]
lemma mapHom_id : mapHom (RingHom.id R) = BoundedLatticeHom.id (ZariskiLattice R) := by
  symm
  refine lift_unique _ _ fun r ↦ ?_
  rfl

@[simp]
lemma mapHom_comp (g : S →+* T) (f : R →+* S) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) := by
  symm
  refine lift_unique _ ((mapHom g).comp (mapHom f)) fun r ↦ ?_
  simp only [BoundedLatticeHom.coe_comp, Function.comp_apply, mapHom_basicOpen]
  rfl

end Functoriality

end ZariskiLattice

end RingTheory
