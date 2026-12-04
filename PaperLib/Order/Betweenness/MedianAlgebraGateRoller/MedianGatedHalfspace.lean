module

public import PaperLib.Order.Betweenness.MedianAlgebra.Separation

import PaperLib.Order.Lattice.MedianSemilattice
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Median Algebras: 4-Point Associativity, Helly-2, Dress--Scharlau Gate Equivalence, and
# Isbell--Roller Half-Space Separation

Foundational characterizations and duality theorems for median algebras extending
`PaperLib.Order.Betweenness.MedianAlgebra.Separation`:

1. **Four-point associativity characterization (`IsMedianAlgebra`)**: Unbundled predicate
   `IsMedianAlgebra` via majority, left/right commutativity, and Kolibiar--Marcisová /
   Birch--Isbell 4-point associativity `assoc4`, together with the 6-step equivalence to
   `MedianAlgebra`: triple interval intersections, basepoint `SemilatticeInf`, interval
   `DistribLattice` with endpoint duality, interval gates (`isGate_interval`), three-argument
   distributivity, and five-point distributivity.
2. **Convex two-Helly property**: Finite 2-Helly theorems for convex families in both
   `MedianAlgebra` and `(M, m)` (`IsMedianAlgebra m`), paired with exact Helly-number-2
   sharpness witnesses.
3. **Gate projections and Dress--Scharlau equivalence**: Uniqueness of interval-gated `MedianHom`
   retractions, iff characterizations of `MedianAlgebra.IsGateConvex`, gate-convexity of mutual
   gate images, and the Dress--Scharlau `MedianEquiv` between `gateProj C₁ h₁ '' C₂` and
   `gateProj C₂ h₂ '' C₁` for arbitrary (possibly disjoint) nonempty gate-convex sets.
4. **Isbell--Kakutani separation and Roller pocset duality**: Subdirect `MedianHom` embedding
   into `MedianAlgebra.HalfSpace M → Bool`, `MedianAlgebra.Wall M → Bool` section embeddings,
   pocset axioms on `(MedianAlgebra.HalfSpace M, ⊆, compl)`, Zorn extension of pairwise
   intersecting half-spaces, and the finite ultrafilter orientation `MedianEquiv` via 2-Helly.
5. **Positive and negative witnesses**: Nontrivial examples on `Bool × Bool` and `Fin 3`
   chains/stars, together with a symmetric non-associative majority algebra on `Fin 4`, a cyclic
   majority algebra on `Fin 3`, and a non-gated idempotent `MedianHom` retraction.

## Main declarations

- `PaperLib.Order.MedianGateCutCompare.IsMedianAlgebra`,
  `PaperLib.Order.MedianGateCutCompare.IsMedianAlgebra.toMedianAlgebra`,
  `PaperLib.Order.MedianGateCutCompare.MedianAlgebra.isMedianAlgebra`,
  `PaperLib.Order.MedianGateCutCompare.isMedianAlgebra_iff_medianAlgebra`
- `PaperLib.Order.MedianGateCutCompare.medianAlgebra_convex_twoHellyProperty`,
  `PaperLib.Order.MedianGateCutCompare.isMedianAlgebra_convex_twoHellyProperty`
- `PaperLib.Order.MedianGateCutCompare.gatedSubset_uniqueGateProjection_hom`,
  `PaperLib.Order.MedianGateCutCompare.isGateConvex_iff_exists_gateRetraction`,
  `PaperLib.Order.MedianGateCutCompare.dressScharlauGateProjEquiv`
- `PaperLib.Order.MedianGateCutCompare.isbellKakutani_halfspaceSeparation_embed`,
  `PaperLib.Order.MedianGateCutCompare.wallSection_halfspaceSeparation_embed`,
  `PaperLib.Order.MedianGateCutCompare.PocSet`,
  `PaperLib.Order.MedianGateCutCompare.HalfSpaceOrientation`,
  `PaperLib.Order.MedianGateCutCompare.finiteMedianEquivHalfSpaceOrientation`

## Axiom profile

All declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.Order.MedianGateCutCompare

open PaperLib

universe u

/-! ### 1. Four-Point Associativity and Equivalence with `MedianAlgebra` -/

section IsMedianAlgebraSection

/-- Unbundled **4-point associativity** characterization of a median algebra on `M : Type u`
(Kolibiar--Marcisová / Birch--Isbell): `m` satisfies the majority law, left and right
commutativity, and `m a b (m b c d) = m (m a b c) b d`. -/
structure IsMedianAlgebra {M : Type u} (m : M → M → M → M) : Prop where
  /-- Majority law: `m a a b = a`. -/
  majority : ∀ a b : M, m a a b = a
  /-- Left commutativity: `m a b c = m b a c`. -/
  comm_left : ∀ a b c : M, m a b c = m b a c
  /-- Right commutativity: `m a b c = m a c b`. -/
  comm_right : ∀ a b c : M, m a b c = m a c b
  /-- Four-point associativity: `m a b (m b c d) = m (m a b c) b d`. -/
  assoc4 : ∀ a b c d : M, m a b (m b c d) = m (m a b c) b d

lemma isMedianAlgebra_def {M : Type u} (m : M → M → M → M) :
    IsMedianAlgebra m =
      ((∀ a b : M, m a a b = a) ∧ (∀ a b c : M, m a b c = m b a c) ∧
        (∀ a b c : M, m a b c = m a c b) ∧
        (∀ a b c d : M, m a b (m b c d) = m (m a b c) b d)) := by
  refine propext ⟨fun h ↦ ⟨h.majority, h.comm_left, h.comm_right, h.assoc4⟩, ?_⟩
  rintro ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

@[grind =] lemma isMedianAlgebra_iff {M : Type u} (m : M → M → M → M) :
    IsMedianAlgebra m ↔
      (∀ a b : M, m a a b = a) ∧ (∀ a b c : M, m a b c = m b a c) ∧
        (∀ a b c : M, m a b c = m a c b) ∧
        (∀ a b c d : M, m a b (m b c d) = m (m a b c) b d) := by
  rw [isMedianAlgebra_def]

/-- Unbundled median interval `[x, y]_m = {u | m x y u = u}` for a ternary operation `m`. -/
@[expose]
def mInterval {M : Type u} (m : M → M → M → M) (x y : M) : Set M := {u : M | m x y u = u}

lemma mInterval_def {M : Type u} (m : M → M → M → M) (x y : M) :
    mInterval m x y = {u : M | m x y u = u} := rfl

@[simp, grind =] lemma mem_mInterval_iff {M : Type u} {m : M → M → M → M} {x y u : M} :
    u ∈ mInterval m x y ↔ m x y u = u := Iff.rfl

namespace IsMedianAlgebra

section EquationalCalculus

variable {M : Type u} {m : M → M → M → M} (hm : IsMedianAlgebra m)
include hm

/-- Outer commutativity derived from `IsMedianAlgebra`. -/
theorem comm_outer (a b c : M) : m a b c = m c b a :=
  (hm.comm_right a b c).trans ((hm.comm_left a c b).trans (hm.comm_right c a b))

/-- Cyclic rotation of arguments derived from `IsMedianAlgebra`. -/
theorem rotate (a b c : M) : m a b c = m b c a :=
  (hm.comm_left a b c).trans (hm.comm_right b a c)

/-- Right majority law `m a b b = b` derived from `IsMedianAlgebra`. -/
theorem self_right (a b : M) : m a b b = b :=
  (hm.comm_left a b b).trans ((hm.comm_right b a b).trans (hm.majority b a))

/-- Outer majority law `m a b a = a` derived from `IsMedianAlgebra`. -/
theorem self_mid (a b : M) : m a b a = a :=
  (hm.comm_right a b a).trans (hm.majority a b)

/-- Right absorption `m a b (m a b c) = m a b c` derived from `assoc4`. -/
theorem absorb_right (a b c : M) : m a b (m a b c) = m a b c := by
  calc m a b (m a b c) = m a b (m b a c) := by rw [hm.comm_left a b c]
    _ = m (m a b a) b c := hm.assoc4 a b a c
    _ = m a b c := by rw [hm.self_mid a b]

/-- Left absorption `m (m a b c) a b = m a b c` derived from `assoc4`. -/
theorem absorb_left (a b c : M) : m (m a b c) a b = m a b c :=
  (hm.rotate (m a b c) a b).trans (hm.absorb_right a b c)

/-- Interval commutativity `mInterval m x y = mInterval m y x`. -/
theorem mInterval_comm (x y : M) : mInterval m x y = mInterval m y x := by
  ext u; simp only [mem_mInterval_iff, hm.comm_left x y u]

/-- Left endpoint belongs to `mInterval m x y`. -/
theorem left_mem_mInterval (x y : M) : x ∈ mInterval m x y := hm.self_mid x y

/-- Right endpoint belongs to `mInterval m x y`. -/
theorem right_mem_mInterval (x y : M) : y ∈ mInterval m x y := hm.self_right x y

/-- The median `m x y z` belongs to `mInterval m x y`. -/
theorem median_mem_mInterval (x y z : M) : m x y z ∈ mInterval m x y := hm.absorb_right x y z

private theorem triple_zero_lemma {u x y z : M}
    (hxy : m x y u = u) (hyz : m y z u = u) (hzx : m z x u = u) :
    m x y z = u := by
  let w := m x y z
  have huxw : m u w x = u := by
    calc m u w x = m u x (m x y z) := hm.comm_right u w x
      _ = m (m u x y) x z := hm.assoc4 u x y z
      _ = m u x z := by rw [hm.rotate u x y, hxy]
      _ = u := (hm.comm_outer u x z).trans hzx
  have huyw : m u w y = u := by
    calc m u w y = m u y (m y z x) := by
          rw [hm.comm_right u w y]; dsimp [w]; rw [hm.rotate x y z]
      _ = m (m u y z) y x := hm.assoc4 u y z x
      _ = m u y x := by rw [hm.rotate u y z, hyz]
      _ = u := (hm.comm_outer u y x).trans hxy
  have hwxy : m w x y = w := (hm.rotate w x y).trans (hm.absorb_right x y z)
  calc w = m u w w := (hm.self_right u w).symm
    _ = m u w (m w x y) := by rw [hwxy]
    _ = m (m u w x) w y := hm.assoc4 u w x y
    _ = u := by rw [huxw, huyw]

/-- **Step (i)**: Triple interval intersection `[x, y] ∩ [y, z] ∩ [z, x] = {m x y z}` derived
directly from `assoc4`. -/
theorem mInterval_inter_mInterval_inter_mInterval (x y z : M) :
    mInterval m x y ∩ mInterval m y z ∩ mInterval m z x = {m x y z} := by
  ext u
  refine ⟨fun ⟨⟨hxy, hyz⟩, hzx⟩ ↦ ?_, fun hu ↦ ?_⟩
  · rw [Set.mem_singleton_iff]
    exact (hm.triple_zero_lemma hxy hyz hzx).symm
  · rw [Set.mem_singleton_iff] at hu; subst hu
    refine ⟨⟨hm.median_mem_mInterval x y z, ?_⟩, ?_⟩
    · rw [mem_mInterval_iff, hm.rotate x y z]; exact hm.absorb_right y z x
    · rw [mem_mInterval_iff, hm.rotate x y z, hm.rotate y z x]; exact hm.absorb_right z x y

/-! #### Step (ii): Basepoint `SemilatticeInf` and triple LUB -/

/-- **Step (iia)**: Basepoint meet-semilattice `(M, ≤_b, ⊓_b)` with `x ≤_b y ↔ m b x y = x` and
`x ⊓_b y = m b x y`, derived directly from `assoc4`. -/
@[expose, instance_reducible]
def basepointSemilatticeInf (b : M) : SemilatticeInf M where
  le x y := m b x y = x
  le_refl x := hm.self_right b x
  le_trans x y z hxy hyz := by
    calc m b x z = m b (m b x y) z := by rw [hxy]
      _ = m (m x b y) b z := by rw [hm.comm_left b x y, hm.comm_left b (m x b y) z]
      _ = m x b (m b y z) := (hm.assoc4 x b y z).symm
      _ = x := by rw [hyz, hm.comm_left x b y, hxy]
  le_antisymm x y hxy hyx := hxy.symm.trans ((hm.comm_right b x y).trans hyx)
  inf x y := m b x y
  inf_le_left x y := (hm.comm_right b (m b x y) x).trans (hm.absorb_right b x y)
  inf_le_right x y := by
    rw [hm.comm_right b (m b x y) y, hm.comm_right b x y, hm.absorb_right b y x]
  le_inf x y z hxy hxz := by
    calc m b x (m b y z) = m x b (m b y z) := hm.comm_left b x (m b y z)
      _ = m (m x b y) b z := hm.assoc4 x b y z
      _ = x := by rw [hm.comm_left x b y, hxy, hm.comm_left x b z, hxz]

@[simp] lemma basepointSemilatticeInf_le_iff (b x y : M) :
    @LE.le M (hm.basepointSemilatticeInf b).toLE x y ↔ m b x y = x := Iff.rfl

@[simp] lemma basepointSemilatticeInf_inf_eq (b x y : M) :
    @Min.min M (hm.basepointSemilatticeInf b).toMin x y = m b x y := rfl

private theorem basepoint_le_median_left (b a c d : M) :
    m b (m b a c) (m a c d) = m b a c := by
  let _ := hm.basepointSemilatticeInf b
  let p := m b a c
  have hpa : m b p a = p := (inf_le_left : p ≤ a)
  have hp_le_aw : p ≤ a ⊓ m a c d := by
    change m b p (m b a (m a c d)) = p
    calc m b p (m b a (m a c d)) = m b p (m p a d) := by rw [hm.assoc4 b a c d]
      _ = m (m b p a) p d := hm.assoc4 b p a d
      _ = p := by rw [hpa, hm.majority p d]
  exact hp_le_aw.trans inf_le_right

private theorem basepoint_interval_between_of_le_le {b p x v : M}
    (hpx : m b p x = p) (hxv : m b x v = x) : m p v x = x := by
  have h1 : m x b p = p := (hm.comm_left x b p).trans ((hm.comm_right b x p).trans hpx)
  have h2 : m v x b = x := (hm.rotate v x b).trans ((hm.comm_left x b v).trans hxv)
  calc m p v x = m v x (m x b p) := (hm.rotate p v x).trans (by rw [h1])
    _ = m (m v x b) x p := hm.assoc4 v x b p
    _ = x := by rw [h2, hm.majority x p]

private theorem basepoint_med_triple_le_of_pair_le {b u a c d : M}
    (hp : m b (m b a c) u = m b a c) (hr : m b (m b a d) u = m b a d) :
    m b (m b a (m a c d)) u = m b a (m a c d) := by
  let p := m b a c; let r := m b a d; let y := m p a d
  rw [hm.assoc4 b a c d]
  have hpa : m b p a = p := (hm.comm_right b p a).trans (hm.absorb_right b a c)
  have hra : m b r a = r := (hm.comm_right b r a).trans (hm.absorb_right b a d)
  have hya : m b y a = y := by
    calc m b y a = m b a (m a p d) := by
          rw [hm.comm_right b y a]; dsimp [y]; rw [hm.comm_left p a d]
      _ = m (m b a p) a d := hm.assoc4 b a p d
      _ = y := by rw [hm.comm_right b a p, hpa]
  have hy_alt : y = m r a p := by
    calc y = m b a (m p a d) := (hm.comm_right b y a).symm.trans hya |>.symm
      _ = m b a (m a d p) := by rw [hm.rotate p a d]
      _ = m (m b a d) a p := hm.assoc4 b a d p
  let _ := hm.basepointSemilatticeInf b
  let x := u ⊓ a
  have hpx_le : p ≤ x := le_inf hp hpa
  have hrx_le : r ≤ x := le_inf hr hra
  have hxr : m r u a = x := by
    calc m r u a = m (m r u b) u a := by rw [← hm.rotate b r u, hr]
      _ = m r u (m u b a) := (hm.assoc4 r u b a).symm
      _ = x := by
        rw [← hm.comm_left b u a]
        exact hm.basepoint_interval_between_of_le_le hrx_le (inf_le_left : x ≤ u)
  have huay : m u a y = x := by
    calc m u a y = m u a (m a r p) := by rw [hy_alt, hm.comm_left r a p]
      _ = m (m u a r) a p := hm.assoc4 u a r p
      _ = m x a p := by rw [hm.rotate u a r, hm.rotate a r u, hxr]
      _ = x := (hm.comm_outer x a p).trans
          (hm.basepoint_interval_between_of_le_le hpx_le (inf_le_right : x ≤ a))
  have hby_xu : m b y x = m b y u := by
    calc m b y x = m b y (m b a u) := by
          change m b y (m b u a) = _; rw [hm.comm_right b u a]
      _ = m y b (m b a u) := hm.comm_left b y (m b a u)
      _ = m (m y b a) b u := hm.assoc4 y b a u
      _ = m b y u := by rw [hm.comm_left y b a, hya, hm.comm_left y b u]
  calc m b y u = m b y x := hby_xu.symm
    _ = m b y (m y a u) := by rw [← huay, hm.comm_outer u a y]
    _ = m (m b y a) y u := hm.assoc4 b y a u
    _ = y := by rw [hya, hm.majority y u]

private theorem basepoint_gate_absorbs_le {b v w a : M}
    (hvw : m b v w = v) (hwav : m b (m b w a) v = m b w a) : m v w a = v := by
  have hvw' : m v w b = v := (hm.rotate b v w).symm.trans hvw
  have hvw'' : m w v b = v := (hm.comm_left w v b).trans hvw'
  have hva : m b v a = m b w a := by
    calc m b v a = m v b a := hm.comm_left b v a
      _ = m (m v b w) b a := by rw [hm.comm_left v b w, hvw]
      _ = m v b (m b w a) := (hm.assoc4 v b w a).symm
      _ = m b w a := (hm.rotate v b (m b w a)).trans hwav
  calc m v w a = m (m v w b) w a := by rw [hvw']
    _ = m v w (m w b a) := (hm.assoc4 v w b a).symm
    _ = m w v (m v b a) := by
        rw [hm.comm_left v w (m w b a), hm.comm_left w b a, ← hva, hm.comm_left b v a]
    _ = m (m w v b) v a := hm.assoc4 w v b a
    _ = v := by rw [hvw'', hm.majority v a]

/-- **Step (ii)**: In `(M, ≤_b)`, `m a c d` is the least upper bound of
`{a ⊓_b c, c ⊓_b d, a ⊓_b d}`. -/
theorem isLUB_median_basepoint (b a c d : M) :
    @IsLUB M (hm.basepointSemilatticeInf b).toLE {m b a c, m b c d, m b a d} (m a c d) := by
  let _ := hm.basepointSemilatticeInf b
  have h1 : m b a c ≤ m a c d := hm.basepoint_le_median_left b a c d
  have h2 : m b c d ≤ m a c d := by
    change m b (m b c d) (m a c d) = m b c d
    rw [hm.rotate a c d]; exact hm.basepoint_le_median_left b c d a
  have h3 : m b a d ≤ m a c d := by
    change m b (m b a d) (m a c d) = m b a d
    rw [hm.comm_right a c d]; exact hm.basepoint_le_median_left b a d c
  refine ⟨fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> assumption, fun u hu ↦ ?_⟩
  have hpu : m b a c ≤ u := hu (by simp)
  have hqu : m b c d ≤ u := hu (by simp)
  have hru : m b a d ≤ u := hu (by simp)
  let w := m a c d; let v := w ⊓ u
  have haw_u : a ⊓ w ≤ u := hm.basepoint_med_triple_le_of_pair_le hpu hru
  have hcw_u : c ⊓ w ≤ u := by
    have hp' : m b (m b c a) u = m b c a := by rw [hm.comm_right b c a]; exact hpu
    change m b (m b c (m a c d)) u = m b c (m a c d)
    rw [hm.comm_left a c d]; exact hm.basepoint_med_triple_le_of_pair_le hp' hqu
  have haw_v : m b (m b w a) v = m b w a := by
    rw [hm.comm_right b w a]; exact le_inf inf_le_right haw_u
  have hcw_v : m b (m b w c) v = m b w c := by
    rw [hm.comm_right b w c]; exact le_inf inf_le_right hcw_u
  have hvwa : m v w a = v := hm.basepoint_gate_absorbs_le (inf_le_left : v ≤ w) haw_v
  have hvwc : m v w c = v := hm.basepoint_gate_absorbs_le (inf_le_left : v ≤ w) hcw_v
  have hwac : m w a c = w := (hm.rotate w a c).trans (hm.absorb_right a c d)
  have hw_eq_v : w = v := by
    calc w = m v w w := (hm.self_right v w).symm
      _ = m v w (m w a c) := by rw [hwac]
      _ = m (m v w a) w c := hm.assoc4 v w a c
      _ = v := by rw [hvwa, hvwc]
  change w ≤ u; rw [hw_eq_v]; exact inf_le_right

/-! #### Step (iv): Interval gate property -/

/-- **Step (iv)**: For `x ∈ [d, e]`, `m d e a` is the gate of `a` in `[d, e]`, i.e.,
`m a x (m d e a) = m d e a`. -/
theorem isGate_interval {d e x : M} (hx : m d e x = x) (a : M) :
    m a x (m d e a) = m d e a := by
  let _ := hm.basepointSemilatticeInf x
  have hde : d ⊓ e ≤ a := by
    have hx' : m x d e = x := (hm.rotate x d e).trans hx
    change m x (m x d e) a = m x d e
    rw [hx', hm.majority x a]
  have hga : m d e a ≤ a :=
    (hm.isLUB_median_basepoint x d e a).2 fun z hz ↦ by
      rcases hz with rfl | rfl | rfl
      · exact hde
      · exact inf_le_right
      · exact inf_le_right
  exact (hm.rotate a x (m d e a)).trans hga

/-! #### Step (v): Three-argument distributivity -/

private theorem gate_median_pair_mInterval {x y o g a b : M}
    (ha : a ∈ mInterval m x g) (hb : b ∈ mInterval m y g)
    (hga : g ∈ mInterval m o a) (ho : o ∈ mInterval m x y) :
    g ∈ mInterval m a b := by
  let _ := hm.basepointSemilatticeInf g
  have hax : a ≤ x := (hm.rotate g a x).trans ((hm.rotate a x g).trans ha)
  have hby : b ≤ y := (hm.rotate g b y).trans ((hm.rotate b y g).trans hb)
  have hgoa : o ⊓ a = g := (hm.rotate g o a).trans hga
  have hxyo : x ⊓ y ≤ o := by
    have hlub := hm.isLUB_median_basepoint g x y o
    rw [mem_mInterval_iff.mp ho] at hlub
    exact hlub.1 (by simp)
  have hw_le_g : a ⊓ b ≤ g :=
    (le_inf ((inf_le_inf hax hby).trans hxyo) inf_le_left).trans (le_of_eq hgoa)
  have hg_le_w : g ≤ a ⊓ b := hm.majority g (m g a b)
  exact (hm.rotate g a b).symm.trans (le_antisymm hw_le_g hg_le_w)

/-- **Step (v)**: Three-argument distributivity
`m d e (m a b c) = m (m d e a) (m d e b) (m d e c)` derived from `assoc4`. -/
theorem distrib_three (d e a b c : M) :
    m d e (m a b c) = m (m d e a) (m d e b) (m d e c) := by
  let o := m a b c
  let g := m d e o
  have ho_all : o ∈ mInterval m a b ∩ mInterval m b c ∩ mInterval m c a := by
    rw [hm.mInterval_inter_mInterval_inter_mInterval a b c]
    exact Set.mem_singleton o
  have hgate (x : M) : m d e x ∈ mInterval m x g :=
    hm.isGate_interval (hm.absorb_right d e o) x
  have hgate' (x : M) : g ∈ mInterval m o (m d e x) :=
    hm.isGate_interval (hm.absorb_right d e x) o
  have hg_all : g ∈ mInterval m (m d e a) (m d e b) ∩
      mInterval m (m d e b) (m d e c) ∩ mInterval m (m d e c) (m d e a) :=
    ⟨⟨hm.gate_median_pair_mInterval (hgate a) (hgate b) (hgate' a) ho_all.1.1,
      hm.gate_median_pair_mInterval (hgate b) (hgate c) (hgate' b) ho_all.1.2⟩,
      hm.gate_median_pair_mInterval (hgate c) (hgate a) (hgate' c) ho_all.2⟩
  rw [hm.mInterval_inter_mInterval_inter_mInterval, Set.mem_singleton_iff] at hg_all
  exact hg_all

/-! #### Step (vi): Five-point distributivity -/

/-- **Step (vi)**: Five-point distributivity
`m (m a b c) d e = m a (m b d e) (m c d e)` derived from `assoc4`. -/
theorem distrib_five (a b c d e : M) :
    m (m a b c) d e = m a (m b d e) (m c d e) := by
  let pa := m d e a
  let pb := m d e b
  let pc := m d e c
  let _ := hm.basepointSemilatticeInf a
  have hpa_pb : pa ≤ pb := by
    change m a pa pb = pa
    rw [hm.comm_right a pa pb]
    exact hm.isGate_interval (hm.absorb_right d e b) a
  have hpa_pc : pa ≤ pc := by
    change m a pa pc = pa
    rw [hm.comm_right a pa pc]
    exact hm.isGate_interval (hm.absorb_right d e c) a
  have hpa_le : pa ≤ pb ⊓ pc := le_inf hpa_pb hpa_pc
  have h_lub := hm.isLUB_median_basepoint a pa pb pc
  have h_lub' : IsLUB {pa, pb ⊓ pc, pa} (pb ⊓ pc) :=
    ⟨fun z hz ↦ by rcases hz with rfl | rfl | rfl <;> [exact hpa_le; exact le_rfl; exact hpa_le],
      fun _ hu ↦ hu (by simp)⟩
  have hset : ({pa ⊓ pb, pb ⊓ pc, pa ⊓ pc} : Set M) = {pa, pb ⊓ pc, pa} := by
    rw [inf_eq_left.mpr hpa_pb, inf_eq_left.mpr hpa_pc]
  change IsLUB {pa ⊓ pb, pb ⊓ pc, pa ⊓ pc} (m pa pb pc) at h_lub
  rw [hset] at h_lub
  have h_eq : m pa pb pc = pb ⊓ pc := h_lub.unique h_lub'
  calc m (m a b c) d e
      = m d e (m a b c) := hm.rotate (m a b c) d e
    _ = m pa pb pc := hm.distrib_three d e a b c
    _ = m a pb pc := h_eq
    _ = m a (m b d e) (m c d e) := by
      rw [hm.rotate b d e, hm.rotate c d e]

/-! #### Step (iii): Interval distributive lattice and endpoint duality -/

/-- **Step (iii) duality**: Within `mInterval m d e`, `x ≤_d y ↔ y ≤_e x`. -/
theorem mInterval_le_iff_sup {d e x y : M}
    (hx : x ∈ mInterval m d e) (hy : y ∈ mInterval m d e) :
    m d x y = x ↔ m e x y = y := by
  rw [mem_mInterval_iff] at hx hy
  constructor
  · intro h
    have hdyx : m y d x = x := (hm.comm_left y d x).trans ((hm.comm_right d y x).trans h)
    have heyd : m e y d = y := (hm.comm_right e y d).trans ((hm.comm_left d e y).symm.trans hy)
    calc m e x y = m e y x := hm.comm_right e x y
      _ = m e y (m y d x) := by rw [hdyx]
      _ = m (m e y d) y x := hm.assoc4 e y d x
      _ = y := by rw [heyd, hm.majority y x]
  · intro h
    have hxey : m x e y = y := (hm.comm_left x e y).trans h
    have hdxe : m d x e = x := (hm.comm_right d x e).trans hx
    calc m d x y = m d x (m x e y) := by rw [hxey]
      _ = m (m d x e) x y := hm.assoc4 d x e y
      _ = x := by rw [hdxe, hm.majority x y]

end EquationalCalculus

end IsMedianAlgebra

/-! #### Equivalence between `IsMedianAlgebra` and `MedianAlgebra` -/

/-- Canonical `MedianAlgebra` structure induced by an unbundled `IsMedianAlgebra m`. -/
@[expose, instance_reducible]
def IsMedianAlgebra.toMedianAlgebra {M : Type u} (m : M → M → M → M)
    (hm : IsMedianAlgebra m) : MedianAlgebra M where
  median := m
  median_comm_right := hm.comm_right
  median_comm_left := hm.comm_left
  median_self_left := hm.majority
  median_distrib := hm.distrib_five

@[simp] lemma IsMedianAlgebra.toMedianAlgebra_median {M : Type u} (m : M → M → M → M)
    (hm : IsMedianAlgebra m) (a b c : M) :
    @MedianAlgebra.median M (hm.toMedianAlgebra m) a b c = m a b c := rfl

/-- **Step (iii)**: Every median interval `mInterval m d e` forms a `DistribLattice` with meet
`m d x y` and join `m e x y`. -/
@[expose, instance_reducible]
def IsMedianAlgebra.mIntervalDistribLattice {M : Type u} {m : M → M → M → M}
    (hm : IsMedianAlgebra m) (d e : M) : DistribLattice (mInterval m d e) :=
  @MedianAlgebra.intervalDistribLattice M (hm.toMedianAlgebra m) d e

lemma IsMedianAlgebra.mIntervalDistribLattice_le_iff {M : Type u} {m : M → M → M → M}
    (hm : IsMedianAlgebra m) (d e : M) (x y : mInterval m d e) :
    @LE.le (mInterval m d e) (hm.mIntervalDistribLattice d e).toLE x y ↔ m d x.1 y.1 = x.1 := by
  change m x.1 y.1 d = x.1 ↔ m d x.1 y.1 = x.1
  rw [hm.rotate d x.1 y.1]

@[simp] lemma IsMedianAlgebra.mIntervalDistribLattice_inf_coe {M : Type u} {m : M → M → M → M}
    (hm : IsMedianAlgebra m) (d e : M) (x y : mInterval m d e) :
    ((@Min.min (mInterval m d e)
      (@SemilatticeInf.toMin _ (hm.mIntervalDistribLattice d e).toSemilatticeInf)
      x y : mInterval m d e) : M) = m d x.1 y.1 := by
  change m x.1 y.1 d = m d x.1 y.1
  exact (hm.rotate d x.1 y.1).symm

@[simp] lemma IsMedianAlgebra.mIntervalDistribLattice_sup_coe {M : Type u} {m : M → M → M → M}
    (hm : IsMedianAlgebra m) (d e : M) (x y : mInterval m d e) :
    ((@Max.max (mInterval m d e)
      (@SemilatticeSup.toMax _ (hm.mIntervalDistribLattice d e).toSemilatticeSup)
      x y : mInterval m d e) : M) = m e x.1 y.1 := by
  change m x.1 y.1 e = m e x.1 y.1
  exact (hm.rotate e x.1 y.1).symm

/-- Four-point associativity `median a b (median b c d) = median (median a b c) b d`
in any bundled `MedianAlgebra`. -/
theorem MedianAlgebra.assoc4 {M : Type u} [MedianAlgebra M] (a b c d : M) :
    MedianAlgebra.median a b (MedianAlgebra.median b c d) =
      MedianAlgebra.median (MedianAlgebra.median a b c) b d := by
  calc MedianAlgebra.median a b (MedianAlgebra.median b c d)
      = MedianAlgebra.median (MedianAlgebra.median a b b)
          (MedianAlgebra.median a b c) d :=
        (MedianAlgebra.median_distrib_right a b b c d)
    _ = MedianAlgebra.median b (MedianAlgebra.median a b c) d := by
        rw [MedianAlgebra.median_self_right]
    _ = MedianAlgebra.median (MedianAlgebra.median a b c) b d :=
        MedianAlgebra.median_comm_left b _ d

/-- Every bundled `MedianAlgebra M` satisfies `IsMedianAlgebra MedianAlgebra.median`. -/
theorem MedianAlgebra.isMedianAlgebra (M : Type u) [MedianAlgebra M] :
    IsMedianAlgebra (MedianAlgebra.median : M → M → M → M) where
  majority := MedianAlgebra.median_self_left
  comm_left := MedianAlgebra.median_comm_left
  comm_right := MedianAlgebra.median_comm_right
  assoc4 := MedianAlgebra.assoc4

/-- Equivalence between `IsMedianAlgebra m` and existence of a compatible `MedianAlgebra`
instance with `median = m`. -/
theorem isMedianAlgebra_iff_medianAlgebra {M : Type u} (m : M → M → M → M) :
    IsMedianAlgebra m ↔ ∃ I : MedianAlgebra M, @MedianAlgebra.median M I = m := by
  refine ⟨fun hm ↦ ⟨hm.toMedianAlgebra m, rfl⟩, ?_⟩
  rintro ⟨I, rfl⟩
  exact @MedianAlgebra.isMedianAlgebra M I

end IsMedianAlgebraSection

/-! ### 2. Convex Two-Helly Property and Exact Helly-Number-2 Sharpness -/

section TwoHellyProperty

/-- Unbundled convexity predicate on `(M, m)`: `C` contains `mInterval m x y` for all
`x, y ∈ C`. -/
@[expose]
def IsMedianConvex {M : Type u} (m : M → M → M → M) (C : Set M) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → mInterval m x y ⊆ C

lemma isMedianConvex_def {M : Type u} (m : M → M → M → M) (C : Set M) :
    IsMedianConvex m C = (∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → mInterval m x y ⊆ C) := rfl

@[grind =] lemma isMedianConvex_iff {M : Type u} (m : M → M → M → M) (C : Set M) :
    IsMedianConvex m C ↔ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → mInterval m x y ⊆ C := Iff.rfl

lemma isMedianConvex_iff_isConvex {M : Type u} {m : M → M → M → M} (hm : IsMedianAlgebra m)
    (C : Set M) : IsMedianConvex m C ↔ @MedianAlgebra.IsConvex M (hm.toMedianAlgebra m) C :=
  Iff.rfl

/-- **Convex 2-Helly property for `MedianAlgebra`**: every nonempty finite family of pairwise
intersecting convex subsets has nonempty total intersection. -/
theorem medianAlgebra_convex_twoHellyProperty {M : Type u} [MedianAlgebra M]
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {C : ι → Set M}
    (hconv : ∀ i ∈ s, MedianAlgebra.IsConvex (C i))
    (hpw : ∀ i ∈ s, ∀ j ∈ s, (C i ∩ C j).Nonempty) :
    (⋂ i ∈ s, C i).Nonempty :=
  MedianAlgebra.sInter_finset_nonempty_of_pairwise_nonempty_inter hs hconv hpw

/-- Strict `i ≠ j` form of the finite 2-Helly property when `2 ≤ s.card`. -/
theorem medianAlgebra_convex_twoHellyProperty_two_le_card {M : Type u} [MedianAlgebra M]
    {ι : Type*} {s : Finset ι} (hcard : 2 ≤ s.card) {C : ι → Set M}
    (hconv : ∀ i ∈ s, MedianAlgebra.IsConvex (C i))
    (hpw : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (C i ∩ C j).Nonempty) :
    (⋂ i ∈ s, C i).Nonempty :=
  MedianAlgebra.sInter_finset_nonempty_of_two_le_card hcard hconv hpw

/-- Indexed finite 2-Helly property on `MedianAlgebra`. -/
theorem medianAlgebra_convex_twoHellyProperty_iInter {M : Type u} [MedianAlgebra M]
    {ι : Type*} [Finite ι] [Nonempty ι] {C : ι → Set M}
    (hconv : ∀ i, MedianAlgebra.IsConvex (C i))
    (hpw : ∀ i j, (C i ∩ C j).Nonempty) :
    (⋂ i, C i).Nonempty :=
  MedianAlgebra.iInter_nonempty_of_pairwise_nonempty_inter hconv hpw

/-- **Convex 2-Helly property for unbundled `(M, m)` (`IsMedianAlgebra m`)**: every nonempty
finite family of pairwise intersecting `m`-convex subsets has nonempty total intersection. -/
theorem isMedianAlgebra_convex_twoHellyProperty {M : Type u} {m : M → M → M → M}
    (hm : IsMedianAlgebra m) {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {C : ι → Set M} (hconv : ∀ i ∈ s, IsMedianConvex m (C i))
    (hpw : ∀ i ∈ s, ∀ j ∈ s, (C i ∩ C j).Nonempty) :
    (⋂ i ∈ s, C i).Nonempty := by
  let _ := hm.toMedianAlgebra m
  exact medianAlgebra_convex_twoHellyProperty hs hconv hpw

/-- Indexed finite 2-Helly property for unbundled `(M, m)` (`IsMedianAlgebra m`). -/
theorem isMedianAlgebra_convex_twoHellyProperty_iInter {M : Type u} {m : M → M → M → M}
    (hm : IsMedianAlgebra m) {ι : Type*} [Finite ι] [Nonempty ι]
    {C : ι → Set M} (hconv : ∀ i, IsMedianConvex m (C i))
    (hpw : ∀ i j, (C i ∩ C j).Nonempty) :
    (⋂ i, C i).Nonempty := by
  let _ := hm.toMedianAlgebra m
  exact medianAlgebra_convex_twoHellyProperty_iInter hconv hpw

/-- **Helly-number-2 sharpness (pairwise vs. 1-wise)**: two nonempty convex subsets of `Bool`
(each 1-wise nonempty on a single coordinate axis) can have empty intersection. -/
private theorem hellyTwo_not_oneHelly_witness :
    ∃ C : Fin 2 → Set Bool,
      (∀ i, MedianAlgebra.IsConvex (C i)) ∧ (∀ i, (C i).Nonempty) ∧ (⋂ i, C i) = ∅ := by
  refine ⟨fun i ↦ if i = 0 then {false} else {true}, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact MedianAlgebra.isConvex_singleton false
    · exact MedianAlgebra.isConvex_singleton true
  · fin_cases i
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · ext b
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    cases b
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

/-- **Helly-number-2 sharpness (non-convexity failure)**: on the 3-chain `Fin 3`, `{0, 1}`,
`{1, 2}`, and `{0, 2}` are pairwise intersecting yet have empty triple intersection because
`{0, 2}` fails convexity (`1 ∈ [0, 2]`). -/
private theorem hellyTwo_fails_without_convexity_witness :
    let _ := @DistribLattice.toMedianAlgebra (Fin 3) _
    ∃ C : Fin 3 → Set (Fin 3),
      (∀ i j, (C i ∩ C j).Nonempty) ∧ (⋂ i, C i) = ∅ ∧ ∃ i, ¬ MedianAlgebra.IsConvex (C i) := by
  let _ := @DistribLattice.toMedianAlgebra (Fin 3) _
  let C : Fin 3 → Set (Fin 3)
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {0, 2}
  refine ⟨C, fun i j ↦ ?_, ?_, ⟨2, fun hconv ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j
    · exact ⟨0, by simp [C]⟩
    · exact ⟨1, by simp [C]⟩
    · exact ⟨0, by simp [C]⟩
    · exact ⟨1, by simp [C]⟩
    · exact ⟨1, by simp [C]⟩
    · exact ⟨2, by simp [C]⟩
    · exact ⟨0, by simp [C]⟩
    · exact ⟨2, by simp [C]⟩
    · exact ⟨0, by simp [C]⟩
  · ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    fin_cases x
    · exact ⟨1, by simp [C]⟩
    · exact ⟨2, by simp [C]⟩
    · exact ⟨0, by simp [C]⟩
  · have h1 : (1 : Fin 3) ∈ MedianAlgebra.interval (0 : Fin 3) 2 := by
      rw [MedianAlgebra.mem_interval_iff]
      decide
    have hmem := hconv (by simp [C] : (0 : Fin 3) ∈ C 2) (by simp [C] : (2 : Fin 3) ∈ C 2) h1
    simp [C] at hmem

end TwoHellyProperty

/-! ### 3. Gate Projection Uniqueness and Dress--Scharlau Equivalence -/

section GateProjectionAndDressScharlau

variable {M : Type u} [MedianAlgebra M]

/-- **Uniqueness of interval-gated `MedianHom` retractions**: if `C` is gate-convex and
`r : MedianHom M M` has range `C` and satisfies `r x ∈ interval x z` for all `x : M` and
`z ∈ C`, then `r = MedianAlgebra.gateProjHom C hC` (and hence `r ∘ r = r`). -/
theorem gatedSubset_uniqueGateProjection_hom {C : Set M} (hC : MedianAlgebra.IsGateConvex C)
    (r : MedianHom M M) (hr_range : Set.range r = C)
    (hr_gate : ∀ x : M, ∀ z ∈ C, r x ∈ MedianAlgebra.interval x z) :
    r = MedianAlgebra.gateProjHom C hC ∧ r ∘ r = r := by
  have hr_eq : r = MedianAlgebra.gateProjHom C hC := by
    ext x
    have hrx : r x ∈ C := hr_range ▸ Set.mem_range_self x
    exact (MedianAlgebra.eq_gateProj_iff hC).mpr ⟨hrx, hr_gate x⟩
  refine ⟨hr_eq, ?_⟩
  ext x
  rw [Function.comp_apply, hr_eq, MedianAlgebra.gateProjHom_apply,
    MedianAlgebra.gateProjHom_apply, MedianAlgebra.gateProj_idem]

/-- Equivalence characterizing `r = gateProjHom C hC` via retraction (`r ∘ r = r`),
`Set.range r = C`, and the interval-gate property. -/
theorem medianHom_eq_gateProjHom_iff {C : Set M} (hC : MedianAlgebra.IsGateConvex C)
    (r : MedianHom M M) :
    r = MedianAlgebra.gateProjHom C hC ↔
      r ∘ r = r ∧ Set.range r = C ∧
        ∀ x : M, ∀ z ∈ C, r x ∈ MedianAlgebra.interval x z := by
  constructor
  · rintro rfl
    refine ⟨funext (MedianAlgebra.gateProj_idem C hC), ?_, ?_⟩
    · ext y
      refine ⟨?_, fun hy ↦ ⟨y, MedianAlgebra.gateProj_of_mem hC hy⟩⟩
      rintro ⟨x, rfl⟩
      exact MedianAlgebra.gateProj_mem C hC x
    · exact fun x _ hz ↦ MedianAlgebra.mem_interval_gateProj C hC x hz
  · rintro ⟨_, hr_range, hr_gate⟩
    exact (gatedSubset_uniqueGateProjection_hom hC r hr_range hr_gate).1

/-- A `MedianHom` `r` is interval-gated on its range iff `Set.range r` is gate-convex and `r`
is its gate projection. -/
theorem medianHom_isGateProjection_iff (r : MedianHom M M) :
    (∀ x : M, ∀ z ∈ Set.range r, r x ∈ MedianAlgebra.interval x z) ↔
      ∃ hC : MedianAlgebra.IsGateConvex (Set.range r),
        r = MedianAlgebra.gateProjHom (Set.range r) hC := by
  constructor
  · intro hr_gate
    have hC : MedianAlgebra.IsGateConvex (Set.range r) :=
      fun x ↦ ⟨r x, Set.mem_range_self x, hr_gate x⟩
    exact ⟨hC, (gatedSubset_uniqueGateProjection_hom hC r rfl hr_gate).1⟩
  · rintro ⟨hC, hr_eq⟩ x z hz
    rw [hr_eq, MedianAlgebra.gateProjHom_apply]
    exact MedianAlgebra.mem_interval_gateProj (Set.range r) hC x hz

/-- Characterization of gate-convexity: `C` is gate-convex iff it is the range of an
interval-gated idempotent `MedianHom` retraction. -/
theorem isGateConvex_iff_exists_gateRetraction (C : Set M) :
    MedianAlgebra.IsGateConvex C ↔
      ∃ r : MedianHom M M, r ∘ r = r ∧ Set.range r = C ∧
        ∀ x : M, ∀ z ∈ C, r x ∈ MedianAlgebra.interval x z := by
  constructor
  · intro hC
    exact ⟨MedianAlgebra.gateProjHom C hC,
      (medianHom_eq_gateProjHom_iff hC (MedianAlgebra.gateProjHom C hC)).mp rfl⟩
  · rintro ⟨r, _, hr_range, hr_gate⟩
    intro x
    refine ⟨r x, hr_range ▸ Set.mem_range_self x, hr_gate x⟩

/-- **Dress--Scharlau idempotence on points of `C₂`**: for gate-convex `C₁, C₂` and any `c₂ ∈ C₂`,
`p₁ (p₂ (p₁ c₂)) = p₁ c₂`. -/
theorem gateProj_gateProj_gateProj_mem {C₁ C₂ : Set M}
    (h₁ : MedianAlgebra.IsGateConvex C₁) (h₂ : MedianAlgebra.IsGateConvex C₂)
    {c₂ : M} (hc₂ : c₂ ∈ C₂) :
    MedianAlgebra.gateProj C₁ h₁
        (MedianAlgebra.gateProj C₂ h₂ (MedianAlgebra.gateProj C₁ h₁ c₂)) =
      MedianAlgebra.gateProj C₁ h₁ c₂ := by
  let a := MedianAlgebra.gateProj C₁ h₁ c₂
  have himg := (MedianAlgebra.gateProjHom C₁ h₁).mapsTo_interval a c₂
    (MedianAlgebra.mem_interval_gateProj C₂ h₂ a hc₂)
  rw [MedianAlgebra.gateProjHom_apply, MedianAlgebra.gateProjHom_apply,
    MedianAlgebra.gateProjHom_apply,
    MedianAlgebra.gateProj_of_mem h₁ (MedianAlgebra.gateProj_mem C₁ h₁ c₂),
    MedianAlgebra.interval_self, Set.mem_singleton_iff] at himg
  exact himg

/-- **Dress--Scharlau global 3-projection absorption**: for any `x : M`,
`p₁ (p₂ (p₁ x)) = p₁ (p₂ x)`. -/
theorem gateProj_comp_gateProj_comp_gateProj {C₁ C₂ : Set M}
    (h₁ : MedianAlgebra.IsGateConvex C₁) (h₂ : MedianAlgebra.IsGateConvex C₂) (x : M) :
    MedianAlgebra.gateProj C₁ h₁
        (MedianAlgebra.gateProj C₂ h₂ (MedianAlgebra.gateProj C₁ h₁ x)) =
      MedianAlgebra.gateProj C₁ h₁ (MedianAlgebra.gateProj C₂ h₂ x) := by
  let b := MedianAlgebra.gateProj C₂ h₂ x; let c := MedianAlgebra.gateProj C₁ h₁ b
  have ha_int := (MedianAlgebra.gateProjHom C₂ h₂).mapsTo_interval x c
    (MedianAlgebra.mem_interval_gateProj C₁ h₁ x (MedianAlgebra.gateProj_mem C₁ h₁ b))
  have hpa_int := (MedianAlgebra.gateProjHom C₁ h₁).mapsTo_interval _ _ ha_int
  simp only [MedianAlgebra.gateProjHom_apply] at hpa_int
  rw [gateProj_gateProj_gateProj_mem h₁ h₂ (MedianAlgebra.gateProj_mem C₂ h₂ x),
    MedianAlgebra.interval_self, Set.mem_singleton_iff] at hpa_int
  exact hpa_int

/-- The mutual gate projection image `gateProj C₁ h₁ '' C₂` is gate-convex, with gate projection
`x ↦ gateProj C₁ h₁ (gateProj C₂ h₂ x)`. -/
theorem isGate_image_gateProj {C₁ C₂ : Set M}
    (h₁ : MedianAlgebra.IsGateConvex C₁) (h₂ : MedianAlgebra.IsGateConvex C₂) (x : M) :
    MedianAlgebra.IsGate (MedianAlgebra.gateProj C₁ h₁ '' C₂) x
      (MedianAlgebra.gateProj C₁ h₁ (MedianAlgebra.gateProj C₂ h₂ x)) := by
  refine ⟨⟨MedianAlgebra.gateProj C₂ h₂ x, MedianAlgebra.gateProj_mem C₂ h₂ x, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  let u := MedianAlgebra.gateProj C₁ h₁ x
  have hpa_int := (MedianAlgebra.gateProjHom C₁ h₁).mapsTo_interval u w
    (MedianAlgebra.mem_interval_gateProj C₂ h₂ u hw)
  simp only [MedianAlgebra.gateProjHom_apply] at hpa_int
  rw [MedianAlgebra.gateProj_of_mem h₁ (MedianAlgebra.gateProj_mem C₁ h₁ x),
    gateProj_comp_gateProj_comp_gateProj h₁ h₂ x] at hpa_int
  have hux := MedianAlgebra.mem_interval_gateProj C₁ h₁ x (MedianAlgebra.gateProj_mem C₁ h₁ w)
  have hsub : MedianAlgebra.interval u (MedianAlgebra.gateProj C₁ h₁ w) ⊆
      MedianAlgebra.interval x (MedianAlgebra.gateProj C₁ h₁ w) := by
    rw [MedianAlgebra.interval_comm u _, MedianAlgebra.interval_comm x _]
    exact MedianAlgebra.interval_subset_of_mem (MedianAlgebra.interval_comm x _ ▸ hux)
  exact hsub hpa_int

/-- The mutual gate projection image `gateProj C₁ h₁ '' C₂` is gate-convex. -/
theorem isGateConvex_image_gateProj {C₁ C₂ : Set M}
    (h₁ : MedianAlgebra.IsGateConvex C₁) (h₂ : MedianAlgebra.IsGateConvex C₂) :
    MedianAlgebra.IsGateConvex (MedianAlgebra.gateProj C₁ h₁ '' C₂) :=
  fun x ↦ ⟨MedianAlgebra.gateProj C₁ h₁ (MedianAlgebra.gateProj C₂ h₂ x),
    isGate_image_gateProj h₁ h₂ x⟩

theorem gateProj_image_gateProj_eq {C₁ C₂ : Set M}
    (h₁ : MedianAlgebra.IsGateConvex C₁) (h₂ : MedianAlgebra.IsGateConvex C₂) (x : M) :
    MedianAlgebra.gateProj (MedianAlgebra.gateProj C₁ h₁ '' C₂)
        (isGateConvex_image_gateProj h₁ h₂) x =
      MedianAlgebra.gateProj C₁ h₁ (MedianAlgebra.gateProj C₂ h₂ x) :=
  ((MedianAlgebra.eq_gateProj_iff (isGateConvex_image_gateProj h₁ h₂)).mpr
    (isGate_image_gateProj h₁ h₂ x)).symm

/-- Mutual gate projection images `gateProj C₁ h₁ '' C₂` form median subalgebras. -/
theorem isMedianSubalgebra_image_gateProj {C₁ C₂ : Set M}
    (h₁ : MedianAlgebra.IsGateConvex C₁) (h₂ : MedianAlgebra.IsConvex C₂) :
    IsMedianSubalgebra (MedianAlgebra.gateProj C₁ h₁ '' C₂) :=
  (h₂.image_gateProj h₁).isMedianSubalgebra

/-- **Dress--Scharlau mutual-projection `MedianEquiv`**: for ANY gate-convex sets `C₁, C₂`
(even disjoint ones), `gateProj C₂ h₂` restricts to a `MedianEquiv` between
`gateProj C₁ h₁ '' C₂` and `gateProj C₂ h₂ '' C₁` with inverse `gateProj C₁ h₁`. -/
@[expose]
noncomputable def dressScharlauGateProjEquiv {C₁ C₂ : Set M}
    (h₁ : MedianAlgebra.IsGateConvex C₁) (h₂ : MedianAlgebra.IsGateConvex C₂) :
    @MedianEquiv (MedianAlgebra.gateProj C₁ h₁ '' C₂)
      (MedianAlgebra.gateProj C₂ h₂ '' C₁)
      (@Subtype.instMedianAlgebra M _ _ (isMedianSubalgebra_image_gateProj h₁ h₂.isConvex))
      (@Subtype.instMedianAlgebra M _ _ (isMedianSubalgebra_image_gateProj h₂ h₁.isConvex)) :=
  let _ := isMedianSubalgebra_image_gateProj h₁ h₂.isConvex
  let _ := isMedianSubalgebra_image_gateProj h₂ h₁.isConvex
  { toFun := fun x ↦ ⟨MedianAlgebra.gateProj C₂ h₂ x.1,
      let ⟨c₂, _, hcx⟩ := x.2; ⟨x.1, hcx ▸ MedianAlgebra.gateProj_mem C₁ h₁ c₂, rfl⟩⟩
    invFun := fun y ↦ ⟨MedianAlgebra.gateProj C₁ h₁ y.1,
      let ⟨c₁, _, hcy⟩ := y.2; ⟨y.1, hcy ▸ MedianAlgebra.gateProj_mem C₂ h₂ c₁, rfl⟩⟩
    left_inv := fun x ↦ Subtype.ext <| by
      obtain ⟨c₂, hc₂, hcx⟩ := x.2
      change MedianAlgebra.gateProj C₁ h₁ (MedianAlgebra.gateProj C₂ h₂ x.1) = x.1
      rw [← hcx]; exact gateProj_gateProj_gateProj_mem h₁ h₂ hc₂
    right_inv := fun y ↦ Subtype.ext <| by
      obtain ⟨c₁, hc₁, hcy⟩ := y.2
      change MedianAlgebra.gateProj C₂ h₂ (MedianAlgebra.gateProj C₁ h₁ y.1) = y.1
      rw [← hcy]; exact gateProj_gateProj_gateProj_mem h₂ h₁ hc₁
    map_median' := fun x y z ↦ Subtype.ext (MedianAlgebra.gateProj_median C₂ h₂ x.1 y.1 z.1) }

@[simp, grind =] lemma dressScharlauGateProjEquiv_coe_apply {C₁ C₂ : Set M}
    (h₁ : MedianAlgebra.IsGateConvex C₁) (h₂ : MedianAlgebra.IsGateConvex C₂)
    (x : MedianAlgebra.gateProj C₁ h₁ '' C₂) :
    ((let _ := isMedianSubalgebra_image_gateProj h₁ h₂.isConvex
      let _ := isMedianSubalgebra_image_gateProj h₂ h₁.isConvex
      dressScharlauGateProjEquiv h₁ h₂ x : MedianAlgebra.gateProj C₂ h₂ '' C₁) : M) =
      MedianAlgebra.gateProj C₂ h₂ x.1 := rfl

@[simp, grind =] lemma dressScharlauGateProjEquiv_coe_symm_apply {C₁ C₂ : Set M}
    (h₁ : MedianAlgebra.IsGateConvex C₁) (h₂ : MedianAlgebra.IsGateConvex C₂)
    (y : MedianAlgebra.gateProj C₂ h₂ '' C₁) :
    ((let _ := isMedianSubalgebra_image_gateProj h₁ h₂.isConvex
      let _ := isMedianSubalgebra_image_gateProj h₂ h₁.isConvex
      (dressScharlauGateProjEquiv h₁ h₂).symm y : MedianAlgebra.gateProj C₁ h₁ '' C₂) : M) =
      MedianAlgebra.gateProj C₁ h₁ y.1 := rfl

/-- When `C₁` and `C₂` are nonempty gate-convex sets, both Dress--Scharlau projected subalgebras
are nonempty (regardless of whether `C₁ ∩ C₂ = ∅`). -/
theorem dressScharlau_gateProj_nonempty {C₁ C₂ : Set M}
    (h₁ : MedianAlgebra.IsGateConvex C₁) (h₂ : MedianAlgebra.IsGateConvex C₂)
    (hne₁ : C₁.Nonempty) (hne₂ : C₂.Nonempty) :
    (MedianAlgebra.gateProj C₁ h₁ '' C₂).Nonempty ∧
      (MedianAlgebra.gateProj C₂ h₂ '' C₁).Nonempty :=
  ⟨⟨_, hne₂.some, hne₂.some_mem, rfl⟩, ⟨_, hne₁.some, hne₁.some_mem, rfl⟩⟩

end GateProjectionAndDressScharlau

/-! ### 4. Isbell--Kakutani Separation, Pocset Axioms, and Ultrafilter Orientation Duality -/

section IsbellKakutaniAndPocSet

/-- Evaluation `MedianHom` embedding a median algebra `M` into the cube
`MedianAlgebra.HalfSpace M → Bool`. -/
@[expose]
noncomputable def halfSpaceEvalHom (M : Type u) [MedianAlgebra M] :
    MedianHom M (MedianAlgebra.HalfSpace M → Bool) :=
  Pi.medianHomPi fun h : MedianAlgebra.HalfSpace M ↦ h.toMedianHom

lemma halfSpaceEvalHom_def (M : Type u) [MedianAlgebra M] :
    ⇑(halfSpaceEvalHom M) = fun x h ↦ h.toMedianHom x := rfl

@[simp, grind =] lemma halfSpaceEvalHom_apply {M : Type u} [MedianAlgebra M] (x : M)
    (h : MedianAlgebra.HalfSpace M) : halfSpaceEvalHom M x h = h.toMedianHom x := rfl

/-- Coordinate projection of `halfSpaceEvalHom M` at `h` recovers `h.toMedianHom`. -/
@[simp] theorem proj_comp_halfSpaceEvalHom (M : Type u) [MedianAlgebra M]
    (h : MedianAlgebra.HalfSpace M) :
    (Pi.projMedianHom h).comp (halfSpaceEvalHom M) = h.toMedianHom :=
  MedianHom.ext fun _ ↦ rfl

/-- Injectivity of `halfSpaceEvalHom M` via Roller's separation theorem for singletons. -/
theorem halfSpaceEvalHom_injective (M : Type u) [MedianAlgebra M] :
    Function.Injective (halfSpaceEvalHom M) := by
  intro x y heq; by_contra hne
  obtain ⟨h, hsep⟩ := MedianAlgebra.nonempty_sepHalfSpaces_of_disjoint
    (MedianAlgebra.isConvex_singleton x) (MedianAlgebra.isConvex_singleton y)
    (Set.singleton_nonempty x) (Set.singleton_nonempty y) (Set.disjoint_singleton.mpr hne)
  rw [MedianAlgebra.mem_sepHalfSpaces_iff, MedianAlgebra.separates_iff,
    Set.singleton_subset_iff, Set.singleton_subset_iff] at hsep
  have hxy := congrFun heq h
  rw [halfSpaceEvalHom_apply, halfSpaceEvalHom_apply,
    (h.toMedianHom_eq_true_iff x).mpr hsep.1, (h.toMedianHom_eq_false_iff y).mpr hsep.2] at hxy
  exact absurd hxy (by decide)

/-- Every coordinate projection of `halfSpaceEvalHom M` onto `Bool` is surjective. -/
theorem halfSpaceEvalHom_coord_surjective (M : Type u) [MedianAlgebra M]
    (h : MedianAlgebra.HalfSpace M) :
    Function.Surjective (fun x : M ↦ halfSpaceEvalHom M x h) := fun b ↦ by
  cases b
  · obtain ⟨y, hy⟩ := h.compl_nonempty; exact ⟨y, (h.toMedianHom_eq_false_iff y).mpr hy⟩
  · obtain ⟨x, hx⟩ := h.nonempty; exact ⟨x, (h.toMedianHom_eq_true_iff x).mpr hx⟩

/-- **Isbell--Kakutani subdirect embedding**: every median algebra embeds as a subdirect product
of copies of `Bool` indexed by `MedianAlgebra.HalfSpace M`. -/
theorem isbellKakutani_halfspaceSeparation_embed (M : Type u) [MedianAlgebra M] :
    Function.Injective (halfSpaceEvalHom M) ∧
      ∀ h : MedianAlgebra.HalfSpace M, Function.Surjective (fun x : M ↦ halfSpaceEvalHom M x h) :=
  ⟨halfSpaceEvalHom_injective M, halfSpaceEvalHom_coord_surjective M⟩

/-- Evaluation `MedianHom M (MedianAlgebra.Wall M → Bool)` determined by a section `σ` choosing
one half-space per wall. -/
@[expose]
noncomputable def wallSectionEvalHom {M : Type u} [MedianAlgebra M]
    (σ : MedianAlgebra.Wall M → MedianAlgebra.HalfSpace M) :
    MedianHom M (MedianAlgebra.Wall M → Bool) :=
  Pi.medianHomPi fun w ↦ (σ w).toMedianHom

lemma wallSectionEvalHom_def {M : Type u} [MedianAlgebra M]
    (σ : MedianAlgebra.Wall M → MedianAlgebra.HalfSpace M) :
    ⇑(wallSectionEvalHom σ) = fun x w ↦ (σ w).toMedianHom x := rfl

@[simp, grind =] lemma wallSectionEvalHom_apply {M : Type u} [MedianAlgebra M]
    (σ : MedianAlgebra.Wall M → MedianAlgebra.HalfSpace M) (x : M) (w : MedianAlgebra.Wall M) :
    wallSectionEvalHom σ x w = (σ w).toMedianHom x := rfl

/-- **Wall-section subdirect embedding**: for every section `σ : Wall M → HalfSpace M` satisfying
`(σ w).toWall = w`, `wallSectionEvalHom σ` is injective with surjective `Bool` coordinates. -/
theorem wallSection_halfspaceSeparation_embed {M : Type u} [MedianAlgebra M]
    (σ : MedianAlgebra.Wall M → MedianAlgebra.HalfSpace M)
    (hσ : ∀ w : MedianAlgebra.Wall M, (σ w).toWall = w) :
    Function.Injective (wallSectionEvalHom σ) ∧
      ∀ w : MedianAlgebra.Wall M, Function.Surjective (fun x : M ↦ wallSectionEvalHom σ x w) := by
  refine ⟨fun x y heq ↦ ?_, fun w b ↦ ?_⟩
  · by_contra hne
    obtain ⟨h, hsep⟩ := MedianAlgebra.nonempty_sepHalfSpaces_of_disjoint
      (MedianAlgebra.isConvex_singleton x) (MedianAlgebra.isConvex_singleton y)
      (Set.singleton_nonempty x) (Set.singleton_nonempty y) (Set.disjoint_singleton.mpr hne)
    rw [MedianAlgebra.mem_sepHalfSpaces_iff, MedianAlgebra.separates_iff,
      Set.singleton_subset_iff, Set.singleton_subset_iff] at hsep
    have hval := congrFun heq h.toWall
    have hx := (h.toMedianHom_eq_true_iff x).mpr hsep.1
    have hy := (h.toMedianHom_eq_false_iff y).mpr hsep.2
    rcases MedianAlgebra.Wall.mk_eq_mk_iff.mp (hσ h.toWall) with h1 | h1
    · simp only [wallSectionEvalHom_apply, h1, hx, hy] at hval; exact absurd hval (by decide)
    · simp only [wallSectionEvalHom_apply, h1, MedianAlgebra.HalfSpace.toMedianHom_compl,
        hx, hy] at hval; exact absurd hval (by decide)
  · cases b
    · obtain ⟨y, hy⟩ := (σ w).compl_nonempty
      exact ⟨y, ((σ w).toMedianHom_eq_false_iff y).mpr hy⟩
    · obtain ⟨x, hx⟩ := (σ w).nonempty
      exact ⟨x, ((σ w).toMedianHom_eq_true_iff x).mpr hx⟩

/-- Every median algebra admits a wall section yielding a subdirect embedding into
`MedianAlgebra.Wall M → Bool`. -/
theorem wallSection_exists_embed (M : Type u) [MedianAlgebra M] :
    ∃ (σ : MedianAlgebra.Wall M → MedianAlgebra.HalfSpace M) (_ : ∀ w, (σ w).toWall = w),
      Function.Injective (wallSectionEvalHom σ) ∧
        ∀ w : MedianAlgebra.Wall M, Function.Surjective (fun x : M ↦ wallSectionEvalHom σ x w) :=
  let σ : MedianAlgebra.Wall M → MedianAlgebra.HalfSpace M := fun w ↦ w.exists_rep.choose
  let hσ : ∀ w, (σ w).toWall = w := fun w ↦ w.exists_rep.choose_spec
  ⟨σ, hσ, wallSection_halfspaceSeparation_embed σ hσ⟩

/-- A **pocset** (poset with order-reversing involution `compl` and disjointness `¬ (a ≤ b ∧
a ≤ compl b)`). -/
structure PocSet (P : Type u) extends PartialOrder P where
  /-- Involution on `P`. -/
  compl : P → P
  /-- Double complementation is the identity. -/
  compl_compl : ∀ a : P, compl (compl a) = a
  /-- Complementation reverses order. -/
  compl_le_compl : ∀ {a b : P}, a ≤ b → compl b ≤ compl a
  /-- No element lies below both `b` and `compl b`. -/
  not_le_and_compl : ∀ a b : P, ¬ (a ≤ b ∧ a ≤ compl b)

theorem PocSet.not_le_compl {P : Type u} (hP : PocSet P) (a : P) : ¬ hP.le a (hP.compl a) :=
  fun h ↦ hP.not_le_and_compl a a ⟨hP.le_refl a, h⟩

theorem PocSet.compl_ne_self {P : Type u} (hP : PocSet P) (a : P) : hP.compl a ≠ a :=
  fun h ↦ hP.not_le_compl a (by rw [h]; exact hP.le_refl a)

/-- Canonical `PocSet` structure on `(MedianAlgebra.HalfSpace M, ⊆, compl)`. -/
@[expose]
def halfSpacePocSet (M : Type u) [MedianAlgebra M] : PocSet (MedianAlgebra.HalfSpace M) where
  le h₁ h₂ := (h₁ : Set M) ⊆ (h₂ : Set M)
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁₂ h₂₁ := SetLike.coe_injective (Set.Subset.antisymm h₁₂ h₂₁)
  compl := MedianAlgebra.HalfSpace.compl
  compl_compl := MedianAlgebra.HalfSpace.compl_compl
  compl_le_compl h := Set.compl_subset_compl.mpr h
  not_le_and_compl h₁ _ hle := let ⟨_, hx⟩ := h₁.nonempty; hle.2 hx (hle.1 hx)

lemma halfSpacePocSet_le_iff {M : Type u} [MedianAlgebra M] (h₁ h₂ : MedianAlgebra.HalfSpace M) :
    @LE.le (MedianAlgebra.HalfSpace M) (halfSpacePocSet M).toLE h₁ h₂ ↔
      (h₁ : Set M) ⊆ (h₂ : Set M) := Iff.rfl

@[simp] lemma halfSpacePocSet_compl_eq {M : Type u} [MedianAlgebra M]
    (h : MedianAlgebra.HalfSpace M) :
    (halfSpacePocSet M).compl h = h.compl := rfl

/-- Explicit pocset axioms on `(MedianAlgebra.HalfSpace M, ⊆, compl)`. -/
theorem halfSpace_pocSet_axioms (M : Type u) [MedianAlgebra M] :
    (∀ h : MedianAlgebra.HalfSpace M, h.compl.compl = h) ∧
    (∀ h₁ h₂ : MedianAlgebra.HalfSpace M, (h₁ : Set M) ⊆ h₂ → (h₂.compl : Set M) ⊆ h₁.compl) ∧
    (∀ h₁ h₂ : MedianAlgebra.HalfSpace M, ¬ ((h₁ : Set M) ⊆ h₂ ∧ (h₁ : Set M) ⊆ h₂.compl)) :=
  ⟨(halfSpacePocSet M).compl_compl, fun _ _ h ↦ (halfSpacePocSet M).compl_le_compl h,
    (halfSpacePocSet M).not_le_and_compl⟩

/-- An **ultrafilter orientation** of `MedianAlgebra.HalfSpace M`: an upward-closed choice of
exactly one half-space from every complementary pair `{h, h.compl}`. -/
structure HalfSpaceOrientation (M : Type u) [MedianAlgebra M] where
  /-- The set of chosen half-spaces. -/
  carrier : Set (MedianAlgebra.HalfSpace M)
  /-- Completeness and consistency: `h ∈ carrier ↔ h.compl ∉ carrier`. -/
  mem_or_compl : ∀ h : MedianAlgebra.HalfSpace M, h ∈ carrier ↔ h.compl ∉ carrier
  /-- Upward closure under subset inclusion. -/
  upper : ∀ ⦃h₁ h₂ : MedianAlgebra.HalfSpace M⦄,
    h₁ ∈ carrier → (h₁ : Set M) ⊆ (h₂ : Set M) → h₂ ∈ carrier

namespace HalfSpaceOrientation

variable {M : Type u} [MedianAlgebra M]

/-- `SetLike` instance viewing an ultrafilter orientation as a set of half-spaces. -/
instance instSetLike : SetLike (HalfSpaceOrientation M) (MedianAlgebra.HalfSpace M) where
  coe U := U.carrier
  coe_injective U₁ U₂ heq := by cases U₁; cases U₂; congr

@[ext] theorem ext {U₁ U₂ : HalfSpaceOrientation M} (h : ∀ s, s ∈ U₁ ↔ s ∈ U₂) : U₁ = U₂ :=
  SetLike.ext h

theorem compl_not_mem (U : HalfSpaceOrientation M) {h : MedianAlgebra.HalfSpace M} (hh : h ∈ U) :
    h.compl ∉ U :=
  (U.mem_or_compl h).mp hh

theorem inter_nonempty (U : HalfSpaceOrientation M) {h₁ h₂ : MedianAlgebra.HalfSpace M}
    (h₁U : h₁ ∈ U) (h₂U : h₂ ∈ U) : ((h₁ : Set M) ∩ (h₂ : Set M)).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : (h₁ : Set M) ⊆ (h₂.compl : Set M) := Set.subset_compl_iff_disjoint_right.mpr
    (Set.disjoint_iff_inter_eq_empty.mpr hemp)
  exact U.compl_not_mem h₂U (U.upper h₁U hsub)

/-- Pointwise majority on `HalfSpaceOrientation M`. -/
@[expose]
protected def orientMedian
    (U₁ U₂ U₃ : HalfSpaceOrientation M) : HalfSpaceOrientation M where
  carrier := {h | (h ∈ U₁ ∧ h ∈ U₂) ∨ (h ∈ U₂ ∧ h ∈ U₃) ∨ (h ∈ U₃ ∧ h ∈ U₁)}
  mem_or_compl h := by
    have h1 := U₁.mem_or_compl h
    have h2 := U₂.mem_or_compl h
    have h3 := U₃.mem_or_compl h
    change ((h ∈ U₁ ∧ h ∈ U₂) ∨ (h ∈ U₂ ∧ h ∈ U₃) ∨ (h ∈ U₃ ∧ h ∈ U₁)) ↔
      ¬ ((h.compl ∈ U₁ ∧ h.compl ∈ U₂) ∨ (h.compl ∈ U₂ ∧ h.compl ∈ U₃) ∨
        (h.compl ∈ U₃ ∧ h.compl ∈ U₁))
    tauto
  upper h₁ h₂ h1 hsub := by
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨U₁.upper a hsub, U₂.upper b hsub⟩
    · exact Or.inr (Or.inl ⟨U₂.upper a hsub, U₃.upper b hsub⟩)
    · exact Or.inr (Or.inr ⟨U₃.upper a hsub, U₁.upper b hsub⟩)

@[simp] lemma mem_orientMedian
    (U₁ U₂ U₃ : HalfSpaceOrientation M) (h : MedianAlgebra.HalfSpace M) :
    h ∈ HalfSpaceOrientation.orientMedian U₁ U₂ U₃ ↔
      (h ∈ U₁ ∧ h ∈ U₂) ∨ (h ∈ U₂ ∧ h ∈ U₃) ∨ (h ∈ U₃ ∧ h ∈ U₁) := Iff.rfl

/-- Pointwise majority on `HalfSpaceOrientation M` equips ultrafilter orientations with a
canonical `MedianAlgebra` structure. -/
instance instMedianAlgebra : MedianAlgebra (HalfSpaceOrientation M) where
  median := HalfSpaceOrientation.orientMedian
  median_comm_right _ _ _ := ext fun h ↦ by simp only [mem_orientMedian]; tauto
  median_comm_left _ _ _ := ext fun h ↦ by simp only [mem_orientMedian]; tauto
  median_self_left _ _ := ext fun h ↦ by simp only [mem_orientMedian]; tauto
  median_distrib _ _ _ _ _ := ext fun h ↦ by simp only [mem_orientMedian]; tauto

@[simp] lemma mem_median_iff (U₁ U₂ U₃ : HalfSpaceOrientation M)
    (h : MedianAlgebra.HalfSpace M) :
    h ∈ median U₁ U₂ U₃ ↔ (h ∈ U₁ ∧ h ∈ U₂) ∨ (h ∈ U₂ ∧ h ∈ U₃) ∨ (h ∈ U₃ ∧ h ∈ U₁) :=
  Iff.rfl

/-- Every pairwise intersecting family of half-spaces extends to a `HalfSpaceOrientation` (via
Zorn's lemma). -/
theorem exists_extension_of_pairwise_nonempty (F : Set (MedianAlgebra.HalfSpace M))
    (hF : ∀ h₁ ∈ F, ∀ h₂ ∈ F, ((h₁ : Set M) ∩ (h₂ : Set M)).Nonempty) :
    ∃ U : HalfSpaceOrientation M, F ⊆ (U : Set (MedianAlgebra.HalfSpace M)) := by
  let 𝔓 : Set (Set (MedianAlgebra.HalfSpace M)) :=
    {S | F ⊆ S ∧ ∀ h₁ ∈ S, ∀ h₂ ∈ S, ((h₁ : Set M) ∩ (h₂ : Set M)).Nonempty}
  obtain ⟨U, _, hUmax⟩ := zorn_subset_nonempty 𝔓 (fun c hc hchain ⟨S₀, hS₀⟩ ↦ by
    refine ⟨⋃₀ c, ⟨(hc hS₀).1.trans (Set.subset_sUnion_of_mem hS₀), ?_⟩,
      fun _ h ↦ Set.subset_sUnion_of_mem h⟩
    rintro h₁ ⟨S₁, hS₁, hm₁⟩ h₂ ⟨S₂, hS₂, hm₂⟩
    rcases hchain.total hS₁ hS₂ with h12 | h21
    · exact (hc hS₂).2 h₁ (h12 hm₁) h₂ hm₂
    · exact (hc hS₁).2 h₁ hm₁ h₂ (h21 hm₂)) F ⟨Set.Subset.rfl, hF⟩
  have hU_upper : ∀ ⦃h₁ h₂ : MedianAlgebra.HalfSpace M⦄,
      h₁ ∈ U → (h₁ : Set M) ⊆ (h₂ : Set M) → h₂ ∈ U := by
    intro h₁ h₂ hh₁ hsub
    have hmem : insert h₂ U ∈ 𝔓 := by
      refine ⟨hUmax.prop.1.trans (Set.subset_insert h₂ U), fun a ha b hb ↦ ?_⟩
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rw [Set.inter_self]; exact MedianAlgebra.HalfSpace.nonempty _
      · exact Set.Nonempty.mono (Set.inter_subset_inter_left _ hsub) (hUmax.prop.2 h₁ hh₁ b hb)
      · exact Set.Nonempty.mono (Set.inter_subset_inter_right _ hsub) (hUmax.prop.2 a ha h₁ hh₁)
      · exact hUmax.prop.2 a ha b hb
    exact hUmax.eq_of_le hmem (Set.subset_insert h₂ U) ▸ Set.mem_insert h₂ U
  refine ⟨⟨U, fun h ↦ ⟨fun hh hhc ↦ ?_, fun hhc ↦ ?_⟩, hU_upper⟩, hUmax.prop.1⟩
  · obtain ⟨x, hx₁, hx₂⟩ := hUmax.prop.2 h hh h.compl hhc
    exact hx₂ hx₁
  · by_contra hh
    have hn1 : insert h U ∉ 𝔓 := fun hmem ↦
      hh (hUmax.eq_of_le hmem (Set.subset_insert h U) ▸ Set.mem_insert h U)
    have hn2 : insert h.compl U ∉ 𝔓 := fun hmem ↦
      hhc (hUmax.eq_of_le hmem (Set.subset_insert h.compl U) ▸ Set.mem_insert h.compl U)
    have ex_disj (g : MedianAlgebra.HalfSpace M) (hng : insert g U ∉ 𝔓) :
        ∃ u ∈ U, Disjoint (u : Set M) (g : Set M) := by
      by_contra hnone; push Not at hnone
      refine hng ⟨hUmax.prop.1.trans (Set.subset_insert g U), fun a ha b hb ↦ ?_⟩
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rw [Set.inter_self]; exact MedianAlgebra.HalfSpace.nonempty _
      · exact Set.not_disjoint_iff.mp (fun hd ↦ hnone b hb hd.symm)
      · exact Set.not_disjoint_iff.mp (hnone a ha)
      · exact hUmax.prop.2 a ha b hb
    obtain ⟨u₁, hu₁, hd₁⟩ := ex_disj h hn1
    obtain ⟨u₂, hu₂, hd₂⟩ := ex_disj h.compl hn2
    obtain ⟨x, hx₁, hx₂⟩ := hUmax.prop.2 u₁ hu₁ u₂ hu₂
    by_cases hxh : x ∈ (h : Set M)
    · exact Set.disjoint_left.mp hd₁ hx₁ hxh
    · exact Set.disjoint_left.mp hd₂ hx₂ hxh

end HalfSpaceOrientation

/-- Principal ultrafilter orientation `{h | x ∈ h}` determined by `x : M`. -/
@[expose]
def principalOrientation {M : Type u} [MedianAlgebra M] (x : M) : HalfSpaceOrientation M where
  carrier := {h : MedianAlgebra.HalfSpace M | x ∈ h}
  mem_or_compl h := by
    simp only [Set.mem_ofPred_eq, MedianAlgebra.HalfSpace.mem_compl_iff, not_not]
  upper _ _ hx hsub := hsub hx

@[simp] lemma mem_principalOrientation_iff {M : Type u} [MedianAlgebra M]
    (x : M) (h : MedianAlgebra.HalfSpace M) : h ∈ principalOrientation x ↔ x ∈ h := by
  change x ∈ (h : Set M) ↔ x ∈ h
  rfl

/-- Principal orientation as a `MedianHom M (HalfSpaceOrientation M)`. -/
@[expose]
def principalOrientationHom (M : Type u) [MedianAlgebra M] :
    MedianHom M (HalfSpaceOrientation M) where
  toFun := principalOrientation (M := M)
  map_median' x y z := HalfSpaceOrientation.ext fun h ↦ by
    have hmap := Bool.eq_iff_iff.mp (h.toMedianHom.map_median x y z)
    simpa only [MedianAlgebra.HalfSpace.toMedianHom_eq_true_iff, Bool.median_eq_true_iff,
      mem_principalOrientation_iff, HalfSpaceOrientation.mem_median_iff] using hmap

@[simp] lemma principalOrientationHom_apply {M : Type u} [MedianAlgebra M] (x : M) :
    principalOrientationHom M x = principalOrientation x := rfl

/-- Injectivity of `principalOrientation` for arbitrary median algebras. -/
theorem principalOrientation_injective (M : Type u) [MedianAlgebra M] :
    Function.Injective (principalOrientation (M := M)) := by
  intro x y heq
  by_contra hne
  obtain ⟨h, hsep⟩ := MedianAlgebra.nonempty_sepHalfSpaces_of_disjoint
    (MedianAlgebra.isConvex_singleton x) (MedianAlgebra.isConvex_singleton y)
    (Set.singleton_nonempty x) (Set.singleton_nonempty y)
    (Set.disjoint_singleton.mpr hne)
  rw [MedianAlgebra.mem_sepHalfSpaces_iff, MedianAlgebra.separates_iff,
    Set.singleton_subset_iff, Set.singleton_subset_iff] at hsep
  have hx : h ∈ principalOrientation x := (mem_principalOrientation_iff x h).mpr hsep.1
  rw [heq] at hx
  exact hsep.2 ((mem_principalOrientation_iff y h).mp hx)

/-- Surjectivity of `principalOrientation` for finite nonempty median algebras, proved via
the convex 2-Helly property (`medianAlgebra_convex_twoHellyProperty_iInter`). -/
theorem principalOrientation_surjective_of_finite (M : Type u) [MedianAlgebra M]
    [Finite M] [Nonempty M] :
    Function.Surjective (principalOrientation (M := M)) := by
  intro U
  classical
  let _ := Fintype.ofFinite M
  have : Finite (MedianAlgebra.HalfSpace M) :=
    Finite.of_injective (fun h : MedianAlgebra.HalfSpace M ↦ fun x : M ↦ h.toMedianHom x)
      fun h₁ h₂ eq ↦ SetLike.ext fun x ↦ by
        simpa only [MedianAlgebra.HalfSpace.toMedianHom_eq_true_iff] using
          Bool.eq_iff_iff.mp (congrFun eq x)
  by_cases hU : (U : Set (MedianAlgebra.HalfSpace M)).Nonempty
  · have : Nonempty {h : MedianAlgebra.HalfSpace M // h ∈ U} := hU.to_subtype
    have : Finite {h : MedianAlgebra.HalfSpace M // h ∈ U} := Subtype.finite
    obtain ⟨x, hx⟩ := medianAlgebra_convex_twoHellyProperty_iInter
      (fun h : {h : MedianAlgebra.HalfSpace M // h ∈ U} ↦ h.1.isConvex)
      (fun h₁ h₂ ↦ U.inter_nonempty h₁.2 h₂.2)
    refine ⟨x, HalfSpaceOrientation.ext fun h ↦ ?_⟩
    rw [mem_principalOrientation_iff]
    refine ⟨fun hxh ↦ ?_, fun hhU ↦ Set.mem_iInter.mp hx ⟨h, hhU⟩⟩
    by_contra hhU
    have hhcU : h.compl ∈ U :=
      (U.mem_or_compl h.compl).mpr (by rw [MedianAlgebra.HalfSpace.compl_compl]; exact hhU)
    exact (Set.mem_iInter.mp hx ⟨h.compl, hhcU⟩) hxh
  · obtain ⟨x⟩ := ‹Nonempty M›
    refine ⟨x, HalfSpaceOrientation.ext fun h ↦ ?_⟩
    exfalso
    by_cases hhU : h ∈ U
    · exact hU ⟨h, hhU⟩
    · exact hU ⟨h.compl,
        (U.mem_or_compl h.compl).mpr (by rw [MedianAlgebra.HalfSpace.compl_compl]; exact hhU)⟩

/-- **Finite ultrafilter orientation bijection** (`MedianEquiv`): every finite nonempty median
algebra is canonically isomorphic to `HalfSpaceOrientation M` via `principalOrientation`. -/
@[expose]
noncomputable def finiteMedianEquivHalfSpaceOrientation (M : Type u) [MedianAlgebra M]
    [Finite M] [Nonempty M] :
    MedianEquiv M (HalfSpaceOrientation M) :=
  MedianEquiv.ofBijective (principalOrientationHom M)
    ⟨principalOrientation_injective M, principalOrientation_surjective_of_finite M⟩

@[simp] lemma finiteMedianEquivHalfSpaceOrientation_apply (M : Type u) [MedianAlgebra M]
    [Finite M] [Nonempty M] (x : M) :
    finiteMedianEquivHalfSpaceOrientation M x = principalOrientation x := rfl

end IsbellKakutaniAndPocSet

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `Bool × Bool` satisfies `IsMedianAlgebra`, and `halfSpaceEvalHom`
embeds it subdirectly into `HalfSpace (Bool × Bool) → Bool`. -/
private theorem boolProd_positive_witness :
    IsMedianAlgebra (MedianAlgebra.median : (Bool × Bool) → (Bool × Bool) → (Bool × Bool) →
      (Bool × Bool)) ∧
    Function.Injective (halfSpaceEvalHom (Bool × Bool)) ∧
    (∀ h : MedianAlgebra.HalfSpace (Bool × Bool),
      Function.Surjective (fun x ↦ halfSpaceEvalHom (Bool × Bool) x h)) :=
  ⟨MedianAlgebra.isMedianAlgebra (Bool × Bool),
    isbellKakutani_halfspaceSeparation_embed (Bool × Bool)⟩

/-- Positive Dress--Scharlau witness on disjoint gate-convex subcubes of `Bool × Bool`. -/
private theorem dressScharlau_disjoint_boolProd_witness :
    let C₁ : Set (Bool × Bool) := {p | p.1 = false}
    let C₂ : Set (Bool × Bool) := {p | p.1 = true}
    ∃ (h₁ : MedianAlgebra.IsGateConvex C₁) (h₂ : MedianAlgebra.IsGateConvex C₂),
      Disjoint C₁ C₂ ∧
      (MedianAlgebra.gateProj C₁ h₁ '' C₂).Nonempty ∧
      (MedianAlgebra.gateProj C₂ h₂ '' C₁).Nonempty := by
  let C₁ : Set (Bool × Bool) := {p | p.1 = false}
  let C₂ : Set (Bool × Bool) := {p | p.1 = true}
  have h₁ : MedianAlgebra.IsGateConvex C₁ := fun p ↦
    ⟨(false, p.2), rfl, fun q hq ↦ by
      have hq1 : q.1 = false := hq
      rw [MedianAlgebra.mem_interval_iff, Prod.ext_iff]
      exact ⟨by simp [hq1], MedianAlgebra.median_self_mid p.2 q.2⟩⟩
  have h₂ : MedianAlgebra.IsGateConvex C₂ := fun p ↦
    ⟨(true, p.2), rfl, fun q hq ↦ by
      have hq1 : q.1 = true := hq
      rw [MedianAlgebra.mem_interval_iff, Prod.ext_iff]
      exact ⟨by simp [hq1], MedianAlgebra.median_self_mid p.2 q.2⟩⟩
  refine ⟨h₁, h₂, Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_,
    dressScharlau_gateProj_nonempty h₁ h₂ ⟨(false, false), rfl⟩ ⟨(true, false), rfl⟩⟩
  rw [Set.mem_ofPred_eq] at hp₁ hp₂
  rw [hp₁] at hp₂
  exact absurd hp₂ (by decide)

/-- Positive witness: the 3-star `Order.MedianSemilattice.StarThree` transported onto `Fin 3`
satisfies `IsMedianAlgebra`. -/
private theorem starThree_finThree_isMedianAlgebra_witness :
    ∃ m : Fin 3 → Fin 3 → Fin 3 → Fin 3, IsMedianAlgebra m ∧ m 0 1 2 = 0 := by
  let _ := @Order.MedianSemilattice.toMedianAlgebra
    Order.MedianSemilattice.StarThree Order.MedianSemilattice.StarThree.instMedianSemilattice
  let e := Order.MedianSemilattice.StarThree.equivFinThree
  let m : Fin 3 → Fin 3 → Fin 3 → Fin 3 := fun a b c ↦
    e (MedianAlgebra.median (e.symm a) (e.symm b) (e.symm c))
  refine ⟨m, ⟨fun a b ↦ by simp [m], fun a b c ↦ by simp [m, MedianAlgebra.median_comm_left],
    fun a b c ↦ by simp [m, MedianAlgebra.median_comm_right], fun a b c d ↦ ?_⟩, ?_⟩
  · simp only [m, Equiv.symm_apply_apply]
    exact congrArg e (MedianAlgebra.assoc4 (e.symm a) (e.symm b) (e.symm c) (e.symm d))
  · simp only [m, Order.MedianSemilattice.toMedianAlgebra_median]
    have hs : e.symm 0 = .bot ∧ e.symm 1 = .left ∧ e.symm 2 = .right :=
      ⟨e.symm_apply_eq.mpr rfl, e.symm_apply_eq.mpr rfl, e.symm_apply_eq.mpr rfl⟩
    rw [hs.1, hs.2.1, hs.2.2]
    have hmed : Order.MedianSemilattice.median
        Order.MedianSemilattice.StarThree.bot
        Order.MedianSemilattice.StarThree.left
        Order.MedianSemilattice.StarThree.right = .bot :=
      (@Order.MedianSemilattice.isLUB_median Order.MedianSemilattice.StarThree _
        .bot .left .right).unique
        ⟨fun z hz ↦ by rcases hz with rfl | rfl | rfl <;> exact le_rfl,
          fun w hw ↦ hw (by simp)⟩
    rw [hmed]
    rfl

/-- Negative witness: on `Fin 4`, the totally symmetric majority operation `m₄` (which returns
the unique fourth element whenever all three inputs are distinct) satisfies `majority`,
`comm_left`, and `comm_right`, yet violates `assoc4` and hence fails `IsMedianAlgebra`. -/
theorem not_isMedianAlgebra_symmetricMajority_finFour :
    let m₄ : Fin 4 → Fin 4 → Fin 4 → Fin 4 := fun a b c ↦
      if a = b then a else if a = c then a else if b = c then b else 2 - (a + b + c)
    (∀ a b, m₄ a a b = a) ∧ (∀ a b c, m₄ a b c = m₄ b a c) ∧
      (∀ a b c, m₄ a b c = m₄ a c b) ∧ ¬ IsMedianAlgebra m₄ := by
  let m₄ : Fin 4 → Fin 4 → Fin 4 → Fin 4 := fun a b c ↦
    if a = b then a else if a = c then a else if b = c then b else 2 - (a + b + c)
  refine ⟨fun a b ↦ by simp, fun a b c ↦ ?_, fun a b c ↦ ?_, fun hm ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · have h4 := hm.assoc4 0 1 2 3
    revert h4
    decide

/-- Negative witness: a cyclic majority operation on `Fin 3` satisfies `majority` and cyclic
rotation `m a b c = m b c a`, yet violates `assoc4` and hence fails `IsMedianAlgebra`. -/
theorem not_isMedianAlgebra_cyclic_finThree :
    let m : Fin 3 → Fin 3 → Fin 3 → Fin 3 := fun a b c ↦
      if a = b then a else if b = c then b else if a = c then a else
        if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1)
        then 0 else 1
    (∀ a b, m a a b = a) ∧ (∀ a b c, m a b c = m b c a) ∧ ¬ IsMedianAlgebra m := by
  let m : Fin 3 → Fin 3 → Fin 3 → Fin 3 := fun a b c ↦
    if a = b then a else if b = c then b else if a = c then a else
      if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1)
      then 0 else 1
  refine ⟨fun a b ↦ by simp, fun a b c ↦ ?_, fun hm ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · have h4 := hm.assoc4 1 2 0 1
    revert h4
    decide

/-- Negative witness for gate retractions: the diagonal projection `r (a, b) = (a, a)` on
`Bool × Bool` is an idempotent `MedianHom` (`r ∘ r = r`) whose range is not convex and hence
not gate-convex. -/
theorem not_isGateConvex_range_diagHom_boolProd :
    ∃ r : MedianHom (Bool × Bool) (Bool × Bool),
      r ∘ r = r ∧ ¬ MedianAlgebra.IsGateConvex (Set.range r) := by
  let r : MedianHom (Bool × Bool) (Bool × Bool) :=
    ⟨fun p ↦ (p.1, p.1), fun x y z ↦ rfl⟩
  refine ⟨r, rfl, fun hgc ↦ ?_⟩
  have hconv := hgc.isConvex
  have hmem0 : (false, false) ∈ Set.range r := ⟨(false, false), rfl⟩
  have hmem1 : (true, true) ∈ Set.range r := ⟨(true, true), rfl⟩
  have hint : (false, true) ∈ MedianAlgebra.interval (false, false) (true, true) := by
    rw [MedianAlgebra.mem_interval_iff]
    rfl
  obtain ⟨⟨a, b⟩, hab⟩ := hconv hmem0 hmem1 hint
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  simp only [r, MedianHom.coe_mk] at h1 h2
  rw [h1] at h2
  exact absurd h2 (by decide)

end Witnesses

end PaperLib.Order.MedianGateCutCompare
