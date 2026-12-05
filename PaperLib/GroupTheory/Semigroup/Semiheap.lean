module

public import PaperLib.GroupTheory.Semigroup.Bicyclic
public import PaperLib.GroupTheory.Semigroup.InverseStructure
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Order.Directed

/-!
# Semiheaps, Subsemiheaps, Anti-Morphisms, and Inverse-Semigroup Ternary Structure

This module develops the foundational theory of Vagner's *semiheaps* (para-associative ternary
algebras), their subsemiheaps, morphisms, and anti-morphisms, together with their canonical
realization on inverse semigroups via $[x, y, z] = x y^* z$:

1. **Semiheaps (`Semigroup.Semiheap`)**: ternary operations `Semiheap.triple` satisfying left and
   right para-associativity (`triple_assoc_left`, `triple_assoc_right`), derived outer
   associativity (`Semigroup.Semiheap.triple_assoc`), and direct products (`Semiheap.instProd`).
2. **Subsemiheaps and directed unions (`Semigroup.Subsemiheap`)**: bundled ternary-closed subsets
   with `SetLike`, `PartialOrder`, induced `Semiheap` structure (`Subsemiheap.instSemiheap`),
   `CompleteLattice`, closure Galois insertion (`Subsemiheap.closure`, `Subsemiheap.gi`), and
   directed union / inductive-limit characterizations (`Subsemiheap.sUnion`,
   `Subsemiheap.mem_iSup_of_directed`, `Subsemiheap.coe_iSup_of_directed`).
3. **Morphisms, equivalences, anti-morphisms, and functoriality**: `Semigroup.SemiheapHom`,
   `Semigroup.SemiheapEquiv`, `Semigroup.SemiheapAntiHom`, `Semigroup.SemiheapAntiEquiv`, their
   composition and inverse laws, the universal property of directed inductive limits along
   inclusions (`Semigroup.Subsemiheap.iSupLift`), and `Subsemiheap.comap` / `Subsemiheap.map`
   (together with `comapAntiEquiv` / `mapAntiEquiv` and `OrderIso` lattice transport).
4. **Inverse-semigroup semiheap structure and idempotent cuts (`InverseSemigroup`)**: the
   canonical `Semiheap` instance `InverseSemigroup.toSemiheap` with
   `InverseSemigroup.triple_def`, `InverseSemigroup.starSemiheapAntiEquiv`, the embedding
   `InverseSemigroup.InverseSubsemigroup.toSubsemiheap`, and the idempotent cuts
   `InverseSemigroup.idempotentCut`, `InverseSemigroup.leftIdempotentCut`, and
   `InverseSemigroup.rightIdempotentCut`.
5. **Concrete positive and negative witnesses on `Semigroup.BicyclicMonoid`**:
   - Positive nontrivial `Subsemiheap` witness `leftIdempotentCut (idem 1)` with carrier
     $\{(a, b) \in \mathcal{B} \mid a \ge 1\}$ (proper, nonempty, and not closed under `star`).
   - Negative witnesses separating `Subsemigroup` from `Subsemiheap`:
     $S_{\le} = \{(a, b) \in \mathcal{B} \mid a \le b\}$ is a submonoid not closed under
     `Semiheap.triple` ($[(1, 1), (0, 1), (1, 1)] = (2, 1) \notin S_{\le}$), while the odd-parity
     set is an infinite `Subsemiheap` not closed under multiplication; plus a directed inductive
     limit of finite diagonal subsemiheaps converging to $E(\mathcal{B})$.

## Main declarations

- `Semigroup.Semiheap`, `Semigroup.Semiheap.triple_assoc`, `Semigroup.Semiheap.instProd`.
- `Semigroup.Subsemiheap`, `Semigroup.Subsemiheap.instSetLike`,
  `Semigroup.Subsemiheap.instSemiheap`, `Semigroup.Subsemiheap.mem_iff`,
  `Semigroup.Subsemiheap.instCompleteLattice`, `Semigroup.Subsemiheap.closure`,
  `Semigroup.Subsemiheap.sUnion`, `Semigroup.Subsemiheap.sUnion_eq_sSup`,
  `Semigroup.Subsemiheap.mem_iSup_of_directed`, `Semigroup.Subsemiheap.coe_iSup_of_directed`,
  `Semigroup.Subsemiheap.iSupLift`.
- `Semigroup.SemiheapHom`, `Semigroup.SemiheapEquiv`, `Semigroup.SemiheapAntiHom`,
  `Semigroup.SemiheapAntiEquiv`, `Semigroup.Subsemiheap.comap`, `Semigroup.Subsemiheap.map`,
  `Semigroup.Subsemiheap.comapAntiEquiv`, `Semigroup.Subsemiheap.mapAntiEquiv`,
  `Semigroup.Subsemiheap.equivOrderIso`, `Semigroup.Subsemiheap.antiEquivOrderIso`.
- `InverseSemigroup.toSemiheap`, `InverseSemigroup.triple_def`,
  `InverseSemigroup.starSemiheapAntiEquiv`, `InverseSemigroup.InverseSubsemigroup.toSubsemiheap`,
  `InverseSemigroup.idempotentCut`, `InverseSemigroup.leftIdempotentCut`,
  `InverseSemigroup.rightIdempotentCut`, `InverseSemigroup.idempotentCut_eq_inf`.
- `Semigroup.BicyclicMonoid.coe_leftIdempotentCut_idem_one`,
  `Semigroup.BicyclicMonoid.leSubsemigroup`,
  `Semigroup.BicyclicMonoid.triple_idem_one_p_idem_one_notMem_leSubsemigroup`,
  `Semigroup.BicyclicMonoid.not_exists_subsemiheap_carrier_eq_leSubsemigroup`,
  `Semigroup.BicyclicMonoid.oddParitySubsemiheap`,
  `Semigroup.BicyclicMonoid.iSup_boundedIdemSubsemiheap_eq`.
-/

@[expose] public section

namespace Semigroup

/-! ### 1. Semiheaps and Para-Associativity -/

/-- A *semiheap* (Vagner's para-associative ternary groupoid) is a type equipped with a ternary
operation `triple` satisfying left and right para-associativity:
$[[a, b, c], d, e] = [a, [d, c, b], e] = [a, b, [c, d, e]]$. -/
class Semiheap (α : Type*) where
  /-- The ternary semiheap operation $[a, b, c]$. -/
  triple : α → α → α → α
  /-- Left para-associativity: $[[a, b, c], d, e] = [a, [d, c, b], e]$. -/
  triple_assoc_left : ∀ a b c d e : α,
    triple (triple a b c) d e = triple a (triple d c b) e
  /-- Right para-associativity: $[a, [d, c, b], e] = [a, b, [c, d, e]]$. -/
  triple_assoc_right : ∀ a b c d e : α,
    triple a (triple d c b) e = triple a b (triple c d e)

namespace Semiheap

/-- Outer associativity in a semiheap: $[[a, b, c], d, e] = [a, b, [c, d, e]]$. -/
theorem triple_assoc {α : Type*} [Semiheap α] (a b c d e : α) :
    triple (triple a b c) d e = triple a b (triple c d e) :=
  (triple_assoc_left a b c d e).trans (triple_assoc_right a b c d e)

/-- Direct product of two semiheaps with coordinatewise ternary operation. -/
instance instProd {α β : Type*} [Semiheap α] [Semiheap β] : Semiheap (α × β) where
  triple x y z := (triple x.1 y.1 z.1, triple x.2 y.2 z.2)
  triple_assoc_left a b c d e :=
    Prod.ext (triple_assoc_left a.1 b.1 c.1 d.1 e.1) (triple_assoc_left a.2 b.2 c.2 d.2 e.2)
  triple_assoc_right a b c d e :=
    Prod.ext (triple_assoc_right a.1 b.1 c.1 d.1 e.1) (triple_assoc_right a.2 b.2 c.2 d.2 e.2)

@[simp, grind =] lemma triple_prod_fst {α β : Type*} [Semiheap α] [Semiheap β]
    (x y z : α × β) : (triple x y z).1 = triple x.1 y.1 z.1 := rfl

@[simp, grind =] lemma triple_prod_snd {α β : Type*} [Semiheap α] [Semiheap β]
    (x y z : α × β) : (triple x y z).2 = triple x.2 y.2 z.2 := rfl

end Semiheap

/-! ### 2. Subsemiheaps, Complete Lattice, and Directed Unions -/

/-- A *subsemiheap* of a semiheap $S$ is a subset closed under `Semiheap.triple`. -/
@[ext]
structure Subsemiheap (S : Type*) [Semiheap S] where
  /-- The underlying subset of `S`. -/
  carrier : Set S
  /-- Closure under the ternary semiheap operation. -/
  triple_mem' : ∀ ⦃a b c : S⦄, a ∈ carrier → b ∈ carrier → c ∈ carrier →
    Semiheap.triple a b c ∈ carrier

namespace Subsemiheap

variable {S : Type*} [Semiheap S]

/-- `SetLike` instance on `Subsemiheap S` via its underlying carrier. -/
instance instSetLike : SetLike (Subsemiheap S) S where
  coe := carrier
  coe_injective p q h := by cases p; cases q; congr

/-- Inclusion order on `Subsemiheap S`. -/
instance instPartialOrder : PartialOrder (Subsemiheap S) :=
  PartialOrder.ofSetLike (Subsemiheap S)

@[simp] theorem mem_carrier {T : Subsemiheap S} {x : S} : x ∈ T.carrier ↔ x ∈ T := Iff.rfl

/-- Membership characterization for a bundled `Subsemiheap S`. -/
theorem mem_iff {T : Subsemiheap S} {x : S} : x ∈ T ↔ x ∈ T.carrier := Iff.rfl

@[simp, grind =] theorem mem_mk {c : Set S}
    {hc : ∀ ⦃a b c_1 : S⦄, a ∈ c → b ∈ c → c_1 ∈ c → Semiheap.triple a b c_1 ∈ c} {x : S} :
    x ∈ mk c hc ↔ x ∈ c := Iff.rfl

@[simp, grind =] theorem coe_mk (c : Set S)
    (hc : ∀ ⦃a b c_1 : S⦄, a ∈ c → b ∈ c → c_1 ∈ c → Semiheap.triple a b c_1 ∈ c) :
    ((mk c hc : Subsemiheap S) : Set S) = c := rfl

/-- Elementwise extensionality for subsemiheaps. -/
theorem ext_mem {T₁ T₂ : Subsemiheap S} (h : ∀ x : S, x ∈ T₁ ↔ x ∈ T₂) : T₁ = T₂ :=
  SetLike.ext h

/-- A subsemiheap is closed under `Semiheap.triple`. -/
theorem triple_mem (T : Subsemiheap S) {a b c : S} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
    Semiheap.triple a b c ∈ T :=
  T.triple_mem' ha hb hc

/-- Copy a subsemiheap replacing `carrier` with a definitionally different equal set. -/
protected def copy (T : Subsemiheap S) (s : Set S) (hs : s = T) : Subsemiheap S where
  carrier := s
  triple_mem' := hs.symm ▸ T.triple_mem'

@[simp, grind =] theorem coe_copy (T : Subsemiheap S) (s : Set S) (hs : s = T) :
    (T.copy s hs : Set S) = s := rfl

theorem copy_eq (T : Subsemiheap S) (s : Set S) (hs : s = T) : T.copy s hs = T :=
  SetLike.coe_injective hs

/-- Induced `Semiheap` structure on any bundled `Subsemiheap S`. -/
instance instSemiheap (T : Subsemiheap S) : Semiheap T where
  triple a b c := ⟨Semiheap.triple a.1 b.1 c.1, T.triple_mem a.2 b.2 c.2⟩
  triple_assoc_left a b c d e := Subtype.ext (Semiheap.triple_assoc_left a.1 b.1 c.1 d.1 e.1)
  triple_assoc_right a b c d e := Subtype.ext (Semiheap.triple_assoc_right a.1 b.1 c.1 d.1 e.1)

@[simp, grind =] lemma coe_triple (T : Subsemiheap S) (a b c : T) :
    ((Semiheap.triple a b c : T) : S) = Semiheap.triple (a : S) (b : S) (c : S) := rfl

/-- The whole semiheap `Set.univ` as a `Subsemiheap S`. -/
instance instTop : Top (Subsemiheap S) :=
  ⟨{ carrier := Set.univ
     triple_mem' := fun _ _ _ _ _ _ ↦ Set.mem_univ _ }⟩

/-- The empty subsemiheap `∅` of `S`. -/
instance instBot : Bot (Subsemiheap S) :=
  ⟨{ carrier := ∅
     triple_mem' := fun _ _ _ ha _ _ ↦ False.elim ha }⟩

instance instInhabited : Inhabited (Subsemiheap S) := ⟨⊥⟩

@[simp, grind =] theorem coe_top : ((⊤ : Subsemiheap S) : Set S) = Set.univ := rfl

@[simp] theorem mem_top (x : S) : x ∈ (⊤ : Subsemiheap S) := Set.mem_univ x

@[simp, grind =] theorem coe_bot : ((⊥ : Subsemiheap S) : Set S) = ∅ := rfl

theorem notMem_bot (x : S) : x ∉ (⊥ : Subsemiheap S) := Set.notMem_empty x

/-- Binary intersection of subsemiheaps. -/
instance instMin : Min (Subsemiheap S) :=
  ⟨fun T₁ T₂ ↦
    { carrier := T₁ ∩ T₂
      triple_mem' := fun _ _ _ ha hb hc ↦
        ⟨T₁.triple_mem ha.1 hb.1 hc.1, T₂.triple_mem ha.2 hb.2 hc.2⟩ }⟩

@[simp, grind =] theorem coe_inf (T₁ T₂ : Subsemiheap S) :
    ((T₁ ⊓ T₂ : Subsemiheap S) : Set S) = (T₁ : Set S) ∩ T₂ := rfl

@[simp] theorem mem_inf {T₁ T₂ : Subsemiheap S} {x : S} :
    x ∈ T₁ ⊓ T₂ ↔ x ∈ T₁ ∧ x ∈ T₂ := Iff.rfl

/-- Arbitrary intersection of a set of subsemiheaps. -/
instance instInfSet : InfSet (Subsemiheap S) :=
  ⟨fun C ↦
    { carrier := ⋂ T ∈ C, (T : Set S)
      triple_mem' := fun _ _ _ ha hb hc ↦ Set.mem_biInter fun T hT ↦
        T.triple_mem (Set.mem_iInter₂.mp ha T hT) (Set.mem_iInter₂.mp hb T hT)
          (Set.mem_iInter₂.mp hc T hT) }⟩

@[simp, grind =] theorem coe_sInf (C : Set (Subsemiheap S)) :
    ((sInf C : Subsemiheap S) : Set S) = ⋂ T ∈ C, (T : Set S) := rfl

@[simp] theorem mem_sInf {C : Set (Subsemiheap S)} {x : S} :
    x ∈ sInf C ↔ ∀ T ∈ C, x ∈ T := Set.mem_iInter₂

@[simp] theorem mem_iInf {ι : Sort*} {T : ι → Subsemiheap S} {x : S} :
    x ∈ ⨅ i, T i ↔ ∀ i, x ∈ T i := by
  simp only [iInf, mem_sInf, Set.forall_mem_range]

@[simp, grind =] theorem coe_iInf {ι : Sort*} {T : ι → Subsemiheap S} :
    ((⨅ i, T i : Subsemiheap S) : Set S) = ⋂ i, (T i : Set S) := by
  simp only [iInf, coe_sInf, Set.biInter_range]

/-- Complete lattice structure on `Subsemiheap S`. -/
instance instCompleteLattice : CompleteLattice (Subsemiheap S) :=
  { completeLatticeOfInf (Subsemiheap S) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    le := (· ≤ ·)
    lt := (· < ·)
    bot := ⊥
    bot_le := fun _ _ hx ↦ (notMem_bot _ hx).elim
    top := ⊤
    le_top := fun _ x _ ↦ mem_top x
    inf := (· ⊓ ·)
    sInf := InfSet.sInf
    le_inf := fun _ _ _ ha hb _ hx ↦ ⟨ha hx, hb hx⟩
    inf_le_left := fun _ _ _ ↦ And.left
    inf_le_right := fun _ _ _ ↦ And.right }

/-- The subsemiheap generated by a subset `s : Set S`. -/
def closure (s : Set S) : Subsemiheap S :=
  sInf {T : Subsemiheap S | s ⊆ T}

theorem mem_closure {s : Set S} {x : S} :
    x ∈ closure s ↔ ∀ T : Subsemiheap S, s ⊆ T → x ∈ T := mem_sInf

theorem subset_closure {s : Set S} : s ⊆ closure s :=
  fun _ hx ↦ mem_closure.mpr fun _ hT ↦ hT hx

theorem mem_closure_of_mem {s : Set S} {x : S} (hx : x ∈ s) : x ∈ closure s :=
  subset_closure hx

@[simp] theorem closure_le {s : Set S} {T : Subsemiheap S} : closure s ≤ T ↔ s ⊆ T :=
  ⟨Set.Subset.trans subset_closure, fun h ↦ sInf_le h⟩

theorem closure_mono {s t : Set S} (h : s ⊆ t) : closure s ≤ closure t :=
  closure_le.mpr (Set.Subset.trans h subset_closure)

/-- Galois insertion between `Subsemiheap.closure` and coercion to `Set S`. -/
protected def gi : GaloisInsertion (@closure S _) SetLike.coe :=
  GaloisConnection.toGaloisInsertion (fun _ _ ↦ closure_le) fun _ ↦ subset_closure

@[simp] theorem closure_eq (T : Subsemiheap S) : closure (T : Set S) = T :=
  (Subsemiheap.gi (S := S)).l_u_eq T

theorem closure_iUnion {ι : Sort*} (s : ι → Set S) : closure (⋃ i, s i) = ⨆ i, closure (s i) :=
  (Subsemiheap.gi (S := S)).gc.l_iSup

theorem iSup_eq_closure {ι : Sort*} (H : ι → Subsemiheap S) :
    ⨆ i, H i = closure (⋃ i, (H i : Set S)) := by
  simp_rw [closure_iUnion, closure_eq]

/-- The set-theoretic union of a directed set `C` of subsemiheaps is a `Subsemiheap S`. -/
def sUnion (C : Set (Subsemiheap S)) (hC : DirectedOn (· ≤ ·) C) : Subsemiheap S where
  carrier := ⋃ T ∈ C, (T : Set S)
  triple_mem' _ _ _ ha hb hc := by
    rcases Set.mem_iUnion₂.mp ha with ⟨T₁, hT₁, ha₁⟩
    rcases Set.mem_iUnion₂.mp hb with ⟨T₂, hT₂, hb₂⟩
    rcases Set.mem_iUnion₂.mp hc with ⟨T₃, hT₃, hc₃⟩
    obtain ⟨K₁, hK₁, h₁K₁, h₂K₁⟩ := hC T₁ hT₁ T₂ hT₂
    obtain ⟨K, hK, hK₁K, h₃K⟩ := hC K₁ hK₁ T₃ hT₃
    exact Set.mem_iUnion₂.mpr
      ⟨K, hK, K.triple_mem (hK₁K (h₁K₁ ha₁)) (hK₁K (h₂K₁ hb₂)) (h₃K hc₃)⟩

@[simp, grind =] theorem coe_sUnion (C : Set (Subsemiheap S)) (hC : DirectedOn (· ≤ ·) C) :
    (sUnion C hC : Set S) = ⋃ T ∈ C, (T : Set S) := rfl

@[simp, grind =] theorem mem_sUnion {C : Set (Subsemiheap S)} (hC : DirectedOn (· ≤ ·) C)
    {x : S} : x ∈ sUnion C hC ↔ ∃ T ∈ C, x ∈ T := by
  change x ∈ (sUnion C hC : Set S) ↔ ∃ T ∈ C, x ∈ T
  rw [coe_sUnion]
  simp only [Set.mem_iUnion, exists_prop, SetLike.mem_coe]

/-- The directed union `sUnion C hC` coincides with the lattice supremum `sSup C`. -/
theorem sUnion_eq_sSup (C : Set (Subsemiheap S)) (hC : DirectedOn (· ≤ ·) C) :
    sUnion C hC = sSup C :=
  le_antisymm (Set.iUnion₂_subset fun _ hT ↦ le_sSup hT)
    (sSup_le fun _ hT ↦ Set.subset_biUnion_of_mem hT)

/-- Membership in the supremum of a directed set of subsemiheaps is membership in some member. -/
theorem mem_sSup_of_directedOn {C : Set (Subsemiheap S)} (hC : DirectedOn (· ≤ ·) C) {x : S} :
    x ∈ sSup C ↔ ∃ T ∈ C, x ∈ T := by
  rw [← sUnion_eq_sSup C hC, mem_sUnion]

/-- Carrier of the supremum of a directed set of subsemiheaps is their set-theoretic union. -/
theorem coe_sSup_of_directedOn {C : Set (Subsemiheap S)} (hC : DirectedOn (· ≤ ·) C) :
    ((sSup C : Subsemiheap S) : Set S) = ⋃ T ∈ C, (T : Set S) := by
  rw [← sUnion_eq_sSup C hC, coe_sUnion]

/-- The set-theoretic union of a directed indexed family of subsemiheaps is a `Subsemiheap S`. -/
def iUnion {ι : Sort*} (H : ι → Subsemiheap S) (hH : Directed (· ≤ ·) H) : Subsemiheap S :=
  sUnion (Set.range H) hH.directedOn_range

@[simp, grind =] theorem coe_iUnion {ι : Sort*} (H : ι → Subsemiheap S)
    (hH : Directed (· ≤ ·) H) : (iUnion H hH : Set S) = ⋃ i, (H i : Set S) := by
  simp only [iUnion, coe_sUnion, Set.biUnion_range]

@[simp, grind =] theorem mem_iUnion {ι : Sort*} {H : ι → Subsemiheap S}
    (hH : Directed (· ≤ ·) H) {x : S} : x ∈ iUnion H hH ↔ ∃ i, x ∈ H i := by
  change x ∈ (iUnion H hH : Set S) ↔ ∃ i, x ∈ H i
  rw [coe_iUnion]
  exact Set.mem_iUnion

/-- The directed union `iUnion H hH` coincides with the lattice supremum `⨆ i, H i`. -/
theorem iUnion_eq_iSup {ι : Sort*} (H : ι → Subsemiheap S) (hH : Directed (· ≤ ·) H) :
    iUnion H hH = ⨆ i, H i :=
  ext_mem fun x ↦ by
    rw [mem_iUnion, iSup, mem_sSup_of_directedOn hH.directedOn_range]
    simp only [Set.mem_range, exists_exists_eq_and]

/-- Membership in `⨆ i, H i` for a directed family of subsemiheaps is membership in some
`H i`. -/
theorem mem_iSup_of_directed {ι : Sort*} {H : ι → Subsemiheap S} (hH : Directed (· ≤ ·) H)
    {x : S} : x ∈ ⨆ i, H i ↔ ∃ i, x ∈ H i := by
  rw [← iUnion_eq_iSup H hH, mem_iUnion]

/-- Carrier of `⨆ i, H i` for a directed family of subsemiheaps is the union of the carriers. -/
theorem coe_iSup_of_directed {ι : Sort*} {H : ι → Subsemiheap S} (hH : Directed (· ≤ ·) H) :
    ((⨆ i, H i : Subsemiheap S) : Set S) = ⋃ i, (H i : Set S) := by
  rw [← iUnion_eq_iSup H hH, coe_iUnion]

/-- Membership in `⨆ i, H i` for a monotone family over a directed preorder. -/
theorem mem_iSup_of_monotone {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {H : ι → Subsemiheap S} (hH : Monotone H) {x : S} :
    x ∈ ⨆ i, H i ↔ ∃ i, x ∈ H i :=
  mem_iSup_of_directed hH.directed_le

end Subsemiheap

/-! ### 3. Semiheap Morphisms, Equivalences, and Anti-Morphisms -/

/-- A *semiheap homomorphism* between semiheaps preserves `Semiheap.triple`. -/
structure SemiheapHom (α β : Type*) [Semiheap α] [Semiheap β] where
  /-- The underlying map of types. -/
  toFun : α → β
  /-- Preservation of the ternary operation. -/
  map_triple' : ∀ a b c : α,
    toFun (Semiheap.triple a b c) = Semiheap.triple (toFun a) (toFun b) (toFun c)

namespace SemiheapHom

variable {α β γ δ : Type*} [Semiheap α] [Semiheap β] [Semiheap γ] [Semiheap δ]

instance instFunLike : FunLike (SemiheapHom α β) α β where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `SemiheapHom`. -/
@[ext] theorem ext {f g : SemiheapHom α β} (h : ∀ x : α, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] lemma coe_mk (f : α → β)
    (hf : ∀ a b c : α, f (Semiheap.triple a b c) = Semiheap.triple (f a) (f b) (f c)) :
    ⇑(mk f hf) = f := rfl

/-- Evaluation of a `SemiheapHom` commutes with `Semiheap.triple`. -/
@[simp, grind =] theorem map_triple (f : SemiheapHom α β) (a b c : α) :
    f (Semiheap.triple a b c) = Semiheap.triple (f a) (f b) (f c) :=
  f.map_triple' a b c

variable (α) in
/-- The identity semiheap homomorphism on `α`. -/
def id : SemiheapHom α α where
  toFun := _root_.id
  map_triple' _ _ _ := rfl

instance instInhabited : Inhabited (SemiheapHom α α) := ⟨id α⟩

@[simp, grind =] theorem id_apply (x : α) : id α x = x := rfl

/-- Composition of semiheap homomorphisms. -/
def comp (g : SemiheapHom β γ) (f : SemiheapHom α β) : SemiheapHom α γ where
  toFun x := g (f x)
  map_triple' a b c := by simp only [map_triple]

@[simp, grind =] theorem comp_apply (g : SemiheapHom β γ) (f : SemiheapHom α β) (x : α) :
    g.comp f x = g (f x) := rfl

@[simp, grind =] theorem comp_assoc (h : SemiheapHom γ δ) (g : SemiheapHom β γ)
    (f : SemiheapHom α β) : (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp, grind =] theorem comp_id (f : SemiheapHom α β) : f.comp (id α) = f := rfl

@[simp, grind =] theorem id_comp (f : SemiheapHom α β) : (id β).comp f = f := rfl

end SemiheapHom

/-- A *semiheap isomorphism* is a bijection preserving `Semiheap.triple`. -/
structure SemiheapEquiv (α β : Type*) [Semiheap α] [Semiheap β] where
  /-- The underlying equivalence of types. -/
  equiv : α ≃ β
  /-- Preservation of the ternary operation. -/
  map_triple' : ∀ a b c : α,
    equiv (Semiheap.triple a b c) = Semiheap.triple (equiv a) (equiv b) (equiv c)

namespace SemiheapEquiv

variable {α β γ : Type*} [Semiheap α] [Semiheap β] [Semiheap γ]

instance instEquivLike : EquivLike (SemiheapEquiv α β) α β where
  coe f := f.equiv
  inv f := f.equiv.symm
  left_inv f := f.equiv.left_inv
  right_inv f := f.equiv.right_inv
  coe_injective' f g h₁ _ := by
    cases f; cases g; congr; exact Equiv.coe_fn_injective h₁

/-- Extensionality for `SemiheapEquiv`. -/
@[ext] theorem ext {f g : SemiheapEquiv α β} (h : ∀ x : α, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Underlying `SemiheapHom` of a `SemiheapEquiv`. -/
def toSemiheapHom (e : SemiheapEquiv α β) : SemiheapHom α β where
  toFun := e.equiv
  map_triple' := e.map_triple'

@[simp, grind =] lemma coe_mk (e : α ≃ β)
    (he : ∀ a b c : α, e (Semiheap.triple a b c) = Semiheap.triple (e a) (e b) (e c)) :
    ⇑(mk e he) = e := rfl

@[simp, grind =] lemma coe_equiv (e : SemiheapEquiv α β) : ⇑e.equiv = e := rfl

@[simp, grind =] lemma coe_toSemiheapHom (e : SemiheapEquiv α β) : ⇑e.toSemiheapHom = e := rfl

/-- Evaluation of a `SemiheapEquiv` commutes with `Semiheap.triple`. -/
@[simp, grind =] theorem map_triple (e : SemiheapEquiv α β) (a b c : α) :
    e (Semiheap.triple a b c) = Semiheap.triple (e a) (e b) (e c) :=
  e.map_triple' a b c

protected theorem bijective (e : SemiheapEquiv α β) : Function.Bijective e :=
  EquivLike.bijective e

protected theorem injective (e : SemiheapEquiv α β) : Function.Injective e :=
  EquivLike.injective e

protected theorem surjective (e : SemiheapEquiv α β) : Function.Surjective e :=
  EquivLike.surjective e

variable (α) in
/-- The identity semiheap isomorphism on `α`. -/
def refl : SemiheapEquiv α α where
  equiv := Equiv.refl α
  map_triple' _ _ _ := rfl

instance instInhabited : Inhabited (SemiheapEquiv α α) := ⟨refl α⟩

@[simp, grind =] theorem refl_apply (x : α) : refl α x = x := rfl

/-- The inverse of a semiheap isomorphism is a semiheap isomorphism. -/
def symm (e : SemiheapEquiv α β) : SemiheapEquiv β α where
  equiv := e.equiv.symm
  map_triple' a b c := e.equiv.injective <| by
    rw [e.equiv.apply_symm_apply]
    change Semiheap.triple a b c =
      e.equiv (Semiheap.triple (e.equiv.symm a) (e.equiv.symm b) (e.equiv.symm c))
    rw [e.map_triple', e.equiv.apply_symm_apply, e.equiv.apply_symm_apply,
      e.equiv.apply_symm_apply]

@[simp, grind =] lemma coe_equiv_symm (e : SemiheapEquiv α β) : ⇑e.equiv.symm = e.symm := rfl

@[simp, grind =] theorem apply_symm_apply (e : SemiheapEquiv α β) (y : β) : e (e.symm y) = y :=
  e.equiv.apply_symm_apply y

@[simp, grind =] theorem symm_apply_apply (e : SemiheapEquiv α β) (x : α) : e.symm (e x) = x :=
  e.equiv.symm_apply_apply x

@[simp, grind =] theorem symm_symm (e : SemiheapEquiv α β) : e.symm.symm = e := rfl

/-- Composition of semiheap isomorphisms. -/
def trans (e₁ : SemiheapEquiv α β) (e₂ : SemiheapEquiv β γ) : SemiheapEquiv α γ where
  equiv := e₁.equiv.trans e₂.equiv
  map_triple' a b c := by
    simp only [Equiv.trans_apply, coe_equiv, map_triple]

@[simp, grind =] theorem trans_apply (e₁ : SemiheapEquiv α β) (e₂ : SemiheapEquiv β γ) (x : α) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

end SemiheapEquiv

/-- A *semiheap anti-homomorphism* maps $[a, b, c]$ to $[f(c), f(b), f(a)]$. -/
structure SemiheapAntiHom (α β : Type*) [Semiheap α] [Semiheap β] where
  /-- The underlying map of types. -/
  toFun : α → β
  /-- Reversal of the ternary operation. -/
  map_triple' : ∀ a b c : α,
    toFun (Semiheap.triple a b c) = Semiheap.triple (toFun c) (toFun b) (toFun a)

namespace SemiheapAntiHom

variable {α β γ : Type*} [Semiheap α] [Semiheap β] [Semiheap γ]

instance instFunLike : FunLike (SemiheapAntiHom α β) α β where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `SemiheapAntiHom`. -/
@[ext] theorem ext {f g : SemiheapAntiHom α β} (h : ∀ x : α, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] lemma coe_mk (f : α → β)
    (hf : ∀ a b c : α, f (Semiheap.triple a b c) = Semiheap.triple (f c) (f b) (f a)) :
    ⇑(mk f hf) = f := rfl

/-- Evaluation of a `SemiheapAntiHom` reverses `Semiheap.triple`. -/
@[simp, grind =] theorem map_triple (f : SemiheapAntiHom α β) (a b c : α) :
    f (Semiheap.triple a b c) = Semiheap.triple (f c) (f b) (f a) :=
  f.map_triple' a b c

/-- The composite of two semiheap anti-homomorphisms is a semiheap homomorphism. -/
def comp (g : SemiheapAntiHom β γ) (f : SemiheapAntiHom α β) : SemiheapHom α γ where
  toFun x := g (f x)
  map_triple' a b c := by simp only [map_triple]

@[simp, grind =] theorem comp_apply (g : SemiheapAntiHom β γ) (f : SemiheapAntiHom α β)
    (x : α) : g.comp f x = g (f x) := rfl

/-- Precomposition of a semiheap anti-homomorphism with a homomorphism is an anti-homomorphism. -/
def compHom (g : SemiheapAntiHom β γ) (f : SemiheapHom α β) : SemiheapAntiHom α γ where
  toFun x := g (f x)
  map_triple' a b c := by simp only [SemiheapHom.map_triple, map_triple]

@[simp, grind =] theorem compHom_apply (g : SemiheapAntiHom β γ) (f : SemiheapHom α β)
    (x : α) : g.compHom f x = g (f x) := rfl

/-- Postcomposition of a semiheap anti-homomorphism with a homomorphism is an anti-homomorphism. -/
def homComp (g : SemiheapHom β γ) (f : SemiheapAntiHom α β) : SemiheapAntiHom α γ where
  toFun x := g (f x)
  map_triple' a b c := by simp only [map_triple, SemiheapHom.map_triple]

@[simp, grind =] theorem homComp_apply (g : SemiheapHom β γ) (f : SemiheapAntiHom α β)
    (x : α) : homComp g f x = g (f x) := rfl

end SemiheapAntiHom

/-- A *semiheap anti-isomorphism* is a bijection mapping $[a, b, c]$ to
$[e(c), e(b), e(a)]$. -/
structure SemiheapAntiEquiv (α β : Type*) [Semiheap α] [Semiheap β] where
  /-- The underlying equivalence of types. -/
  equiv : α ≃ β
  /-- Reversal of the ternary operation. -/
  map_triple' : ∀ a b c : α,
    equiv (Semiheap.triple a b c) = Semiheap.triple (equiv c) (equiv b) (equiv a)

namespace SemiheapAntiEquiv

variable {α β γ : Type*} [Semiheap α] [Semiheap β] [Semiheap γ]

instance instEquivLike : EquivLike (SemiheapAntiEquiv α β) α β where
  coe f := f.equiv
  inv f := f.equiv.symm
  left_inv f := f.equiv.left_inv
  right_inv f := f.equiv.right_inv
  coe_injective' f g h₁ _ := by
    cases f; cases g; congr; exact Equiv.coe_fn_injective h₁

/-- Extensionality for `SemiheapAntiEquiv`. -/
@[ext] theorem ext {f g : SemiheapAntiEquiv α β} (h : ∀ x : α, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Underlying `SemiheapAntiHom` of a `SemiheapAntiEquiv`. -/
def toSemiheapAntiHom (e : SemiheapAntiEquiv α β) : SemiheapAntiHom α β where
  toFun := e.equiv
  map_triple' := e.map_triple'

@[simp, grind =] lemma coe_mk (e : α ≃ β)
    (he : ∀ a b c : α, e (Semiheap.triple a b c) = Semiheap.triple (e c) (e b) (e a)) :
    ⇑(mk e he) = e := rfl

@[simp, grind =] lemma coe_equiv (e : SemiheapAntiEquiv α β) : ⇑e.equiv = e := rfl

@[simp, grind =] lemma coe_toSemiheapAntiHom (e : SemiheapAntiEquiv α β) :
    ⇑e.toSemiheapAntiHom = e := rfl

/-- Evaluation of a `SemiheapAntiEquiv` reverses `Semiheap.triple`. -/
@[simp, grind =] theorem map_triple (e : SemiheapAntiEquiv α β) (a b c : α) :
    e (Semiheap.triple a b c) = Semiheap.triple (e c) (e b) (e a) :=
  e.map_triple' a b c

protected theorem bijective (e : SemiheapAntiEquiv α β) : Function.Bijective e :=
  EquivLike.bijective e

protected theorem injective (e : SemiheapAntiEquiv α β) : Function.Injective e :=
  EquivLike.injective e

protected theorem surjective (e : SemiheapAntiEquiv α β) : Function.Surjective e :=
  EquivLike.surjective e

/-- The inverse of a semiheap anti-isomorphism is a semiheap anti-isomorphism. -/
def symm (e : SemiheapAntiEquiv α β) : SemiheapAntiEquiv β α where
  equiv := e.equiv.symm
  map_triple' a b c := e.equiv.injective <| by
    rw [e.equiv.apply_symm_apply]
    change Semiheap.triple a b c =
      e.equiv (Semiheap.triple (e.equiv.symm c) (e.equiv.symm b) (e.equiv.symm a))
    rw [e.map_triple', e.equiv.apply_symm_apply, e.equiv.apply_symm_apply,
      e.equiv.apply_symm_apply]

@[simp, grind =] lemma coe_equiv_symm (e : SemiheapAntiEquiv α β) : ⇑e.equiv.symm = e.symm := rfl

@[simp, grind =] theorem apply_symm_apply (e : SemiheapAntiEquiv α β) (y : β) :
    e (e.symm y) = y :=
  e.equiv.apply_symm_apply y

@[simp, grind =] theorem symm_apply_apply (e : SemiheapAntiEquiv α β) (x : α) :
    e.symm (e x) = x :=
  e.equiv.symm_apply_apply x

@[simp, grind =] theorem symm_symm (e : SemiheapAntiEquiv α β) : e.symm.symm = e := rfl

/-- The composite of two semiheap anti-isomorphisms is a semiheap isomorphism. -/
def trans (e₁ : SemiheapAntiEquiv α β) (e₂ : SemiheapAntiEquiv β γ) : SemiheapEquiv α γ where
  equiv := e₁.equiv.trans e₂.equiv
  map_triple' a b c := by
    simp only [Equiv.trans_apply, coe_equiv, map_triple]

@[simp, grind =] theorem trans_apply (e₁ : SemiheapAntiEquiv α β)
    (e₂ : SemiheapAntiEquiv β γ) (x : α) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

end SemiheapAntiEquiv

/-! ### 4. Subsemiheap Functoriality and Inductive Limits Along Inclusions -/

namespace Subsemiheap

section MorphismsAndInductiveLimits

variable {S α β γ : Type*} [Semiheap S] [Semiheap α] [Semiheap β] [Semiheap γ]

/-- Canonical semiheap embedding of a subsemiheap into the ambient semiheap. -/
def subtype (T : Subsemiheap S) : SemiheapHom T S where
  toFun := Subtype.val
  map_triple' _ _ _ := rfl

@[simp, grind =] lemma subtype_apply (T : Subsemiheap S) (x : T) : T.subtype x = (x : S) := rfl

theorem subtype_injective (T : Subsemiheap S) : Function.Injective T.subtype :=
  Subtype.coe_injective

/-- Canonical inclusion homomorphism between nested subsemiheaps `T₁ ≤ T₂`. -/
def inclusion {T₁ T₂ : Subsemiheap S} (h : T₁ ≤ T₂) : SemiheapHom T₁ T₂ where
  toFun x := ⟨x.1, h x.2⟩
  map_triple' _ _ _ := rfl

@[simp, grind =] lemma inclusion_apply {T₁ T₂ : Subsemiheap S} (h : T₁ ≤ T₂) (x : T₁) :
    (inclusion h x : S) = (x : S) := rfl

theorem inclusion_injective {T₁ T₂ : Subsemiheap S} (h : T₁ ≤ T₂) :
    Function.Injective (inclusion h) :=
  fun _ _ hxy ↦ Subtype.ext (congrArg (Subtype.val : T₂ → S) hxy)

theorem inclusion_refl (T : Subsemiheap S) : inclusion (le_refl T) = SemiheapHom.id T := rfl

theorem inclusion_trans {T₁ T₂ T₃ : Subsemiheap S} (h₁₂ : T₁ ≤ T₂) (h₂₃ : T₂ ≤ T₃) :
    (inclusion h₂₃).comp (inclusion h₁₂) = inclusion (h₁₂.trans h₂₃) := rfl

theorem subtype_comp_inclusion {T₁ T₂ : Subsemiheap S} (h : T₁ ≤ T₂) :
    T₂.subtype.comp (inclusion h) = T₁.subtype := rfl

private lemma overlap_eq_of_directed {ι : Sort*} {H : ι → Subsemiheap S}
    (hH : Directed (· ≤ ·) H) {T : Type*} [Semiheap T] (φ : ∀ i, SemiheapHom (H i) T)
    (hcompat : ∀ ⦃i j : ι⦄ (hij : H i ≤ H j) (x : H i), φ j (inclusion hij x) = φ i x)
    {i j : ι} {x : S} (hi : x ∈ H i) (hj : x ∈ H j) :
    φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩ := by
  obtain ⟨k, hik, hjk⟩ := hH i j
  calc
    φ i ⟨x, hi⟩ = φ k (inclusion hik ⟨x, hi⟩) := (hcompat hik ⟨x, hi⟩).symm
    _ = φ k (inclusion hjk ⟨x, hj⟩) := rfl
    _ = φ j ⟨x, hj⟩ := hcompat hjk ⟨x, hj⟩

/-- Universal inductive-limit homomorphism out of the directed supremum `⨆ i, H i` induced by a
family of `SemiheapHom`s compatible with inclusions `H i ≤ H j`. -/
noncomputable def iSupLift {ι : Sort*} (H : ι → Subsemiheap S) (hH : Directed (· ≤ ·) H)
    {T : Type*} [Semiheap T] (φ : ∀ i, SemiheapHom (H i) T)
    (hcompat : ∀ ⦃i j : ι⦄ (hij : H i ≤ H j) (x : H i), φ j (inclusion hij x) = φ i x) :
    SemiheapHom ↥(⨆ i, H i) T where
  toFun x :=
    let i := Classical.choose ((mem_iSup_of_directed hH).mp x.2)
    φ i ⟨x.1, Classical.choose_spec ((mem_iSup_of_directed hH).mp x.2)⟩
  map_triple' a b c := by
    obtain ⟨i₁, ha₁⟩ := (mem_iSup_of_directed hH).mp a.2
    obtain ⟨i₂, hb₂⟩ := (mem_iSup_of_directed hH).mp b.2
    obtain ⟨i₃, hc₃⟩ := (mem_iSup_of_directed hH).mp c.2
    obtain ⟨k₁, h₁k₁, h₂k₁⟩ := hH i₁ i₂
    obtain ⟨k, hk₁k, h₃k⟩ := hH k₁ i₃
    have hak : a.1 ∈ H k := hk₁k (h₁k₁ ha₁)
    have hbk : b.1 ∈ H k := hk₁k (h₂k₁ hb₂)
    have hck : c.1 ∈ H k := h₃k hc₃
    have htk : (Semiheap.triple a b c).1 ∈ H k := (H k).triple_mem hak hbk hck
    have hEq : ∀ (y : ↥(⨆ i, H i)) (hy : y.1 ∈ H k),
        φ (Classical.choose ((mem_iSup_of_directed hH).mp y.2))
            ⟨y.1, Classical.choose_spec ((mem_iSup_of_directed hH).mp y.2)⟩ =
          φ k ⟨y.1, hy⟩ := fun y hy ↦
      overlap_eq_of_directed hH φ hcompat
        (Classical.choose_spec ((mem_iSup_of_directed hH).mp y.2)) hy
    rw [hEq (Semiheap.triple a b c) htk, hEq a hak, hEq b hbk, hEq c hck]
    exact (φ k).map_triple ⟨a.1, hak⟩ ⟨b.1, hbk⟩ ⟨c.1, hck⟩

theorem iSupLift_of_mem {ι : Sort*} (H : ι → Subsemiheap S) (hH : Directed (· ≤ ·) H)
    {T : Type*} [Semiheap T] (φ : ∀ i, SemiheapHom (H i) T)
    (hcompat : ∀ ⦃i j : ι⦄ (hij : H i ≤ H j) (x : H i), φ j (inclusion hij x) = φ i x)
    {i : ι} {x : S} (hx : x ∈ H i) :
    iSupLift H hH φ hcompat ⟨x, (mem_iSup_of_directed hH).mpr ⟨i, hx⟩⟩ = φ i ⟨x, hx⟩ := by
  have hx' : x ∈ ⨆ j, H j := (mem_iSup_of_directed hH).mpr ⟨i, hx⟩
  exact overlap_eq_of_directed hH φ hcompat
    (Classical.choose_spec ((mem_iSup_of_directed hH).mp hx')) hx

@[simp, grind =] theorem iSupLift_inclusion {ι : Sort*} (H : ι → Subsemiheap S)
    (hH : Directed (· ≤ ·) H) {T : Type*} [Semiheap T] (φ : ∀ i, SemiheapHom (H i) T)
    (hcompat : ∀ ⦃i j : ι⦄ (hij : H i ≤ H j) (x : H i), φ j (inclusion hij x) = φ i x)
    (i : ι) (x : H i) :
    iSupLift H hH φ hcompat (inclusion (le_iSup H i) x) = φ i x :=
  iSupLift_of_mem H hH φ hcompat x.2

theorem iSupLift_unique {ι : Sort*} (H : ι → Subsemiheap S) (hH : Directed (· ≤ ·) H)
    {T : Type*} [Semiheap T] (φ : ∀ i, SemiheapHom (H i) T)
    (hcompat : ∀ ⦃i j : ι⦄ (hij : H i ≤ H j) (x : H i), φ j (inclusion hij x) = φ i x)
    {ψ : SemiheapHom ↥(⨆ i, H i) T}
    (hψ : ∀ (i : ι) (x : H i), ψ (inclusion (le_iSup H i) x) = φ i x) :
    ψ = iSupLift H hH φ hcompat := by
  ext x
  obtain ⟨i, hi⟩ := (mem_iSup_of_directed hH).mp x.2
  have h1 := hψ i ⟨x.1, hi⟩
  have h2 := iSupLift_inclusion H hH φ hcompat i ⟨x.1, hi⟩
  exact h1.trans h2.symm

/-- Preimage of a subsemiheap under a `SemiheapHom`. -/
def comap (f : SemiheapHom α β) (T : Subsemiheap β) : Subsemiheap α where
  carrier := f ⁻¹' T
  triple_mem' _ _ _ ha hb hc := by
    change f (Semiheap.triple _ _ _) ∈ T
    rw [f.map_triple]
    exact T.triple_mem ha hb hc

@[simp, grind =] theorem coe_comap (f : SemiheapHom α β) (T : Subsemiheap β) :
    (T.comap f : Set α) = f ⁻¹' T := rfl

@[simp, grind =] theorem mem_comap {f : SemiheapHom α β} {T : Subsemiheap β} {x : α} :
    x ∈ T.comap f ↔ f x ∈ T := Iff.rfl

theorem comap_comap (g : SemiheapHom β γ) (f : SemiheapHom α β) (T : Subsemiheap γ) :
    (T.comap g).comap f = T.comap (g.comp f) := rfl

@[simp] theorem comap_id (T : Subsemiheap α) : T.comap (SemiheapHom.id α) = T := rfl

theorem comap_mono {f : SemiheapHom α β} {T₁ T₂ : Subsemiheap β} (h : T₁ ≤ T₂) :
    T₁.comap f ≤ T₂.comap f := fun _ hx ↦ h hx

/-- Image of a subsemiheap under a `SemiheapHom`. -/
def map (f : SemiheapHom α β) (T : Subsemiheap α) : Subsemiheap β where
  carrier := f '' T
  triple_mem' := by
    rintro _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨Semiheap.triple a b c, T.triple_mem ha hb hc, f.map_triple a b c⟩

@[simp, grind =] theorem coe_map (f : SemiheapHom α β) (T : Subsemiheap α) :
    (T.map f : Set β) = f '' T := rfl

@[simp, grind =] theorem mem_map {f : SemiheapHom α β} {T : Subsemiheap α} {y : β} :
    y ∈ T.map f ↔ ∃ x ∈ T, f x = y := Set.mem_image f T y

theorem mem_map_of_mem (f : SemiheapHom α β) {T : Subsemiheap α} {x : α} (hx : x ∈ T) :
    f x ∈ T.map f :=
  Set.mem_image_of_mem f hx

theorem map_map (g : SemiheapHom β γ) (f : SemiheapHom α β) (T : Subsemiheap α) :
    (T.map f).map g = T.map (g.comp f) :=
  SetLike.coe_injective (Set.image_image g f T)

@[simp] theorem map_id (T : Subsemiheap α) : T.map (SemiheapHom.id α) = T :=
  SetLike.coe_injective (Set.image_id _)

theorem map_mono {f : SemiheapHom α β} {T₁ T₂ : Subsemiheap α} (h : T₁ ≤ T₂) :
    T₁.map f ≤ T₂.map f :=
  Set.image_mono h

theorem mem_map_iff_mem {f : SemiheapHom α β} (hf : Function.Injective f)
    {T : Subsemiheap α} {x : α} : f x ∈ T.map f ↔ x ∈ T :=
  hf.mem_set_image

theorem gc_map_comap (f : SemiheapHom α β) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ Set.image_subset_iff

/-- Order isomorphism of subsemiheap lattices induced by a `SemiheapEquiv`. -/
def equivOrderIso (e : SemiheapEquiv α β) : Subsemiheap α ≃o Subsemiheap β where
  toFun T := T.map e.toSemiheapHom
  invFun T := T.comap e.toSemiheapHom
  left_inv T := ext_mem fun x ↦ by simp only [mem_comap, mem_map, SemiheapEquiv.coe_toSemiheapHom,
    e.injective.eq_iff, exists_eq_right]
  right_inv T := ext_mem fun y ↦ ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx,
    fun hy ↦ ⟨e.symm y, by change e (e.symm y) ∈ T; rw [e.apply_symm_apply]; exact hy,
      e.apply_symm_apply y⟩⟩
  map_rel_iff' {_ _} :=
    ⟨fun h _ hx ↦ (mem_map_iff_mem e.injective).mp (h (mem_map_of_mem e.toSemiheapHom hx)),
      fun h ↦ map_mono h⟩

@[simp, grind =] theorem equivOrderIso_apply (e : SemiheapEquiv α β) (T : Subsemiheap α) :
    equivOrderIso e T = T.map e.toSemiheapHom := rfl

@[simp, grind =] theorem equivOrderIso_symm_apply (e : SemiheapEquiv α β) (T : Subsemiheap β) :
    (equivOrderIso e).symm T = T.comap e.toSemiheapHom := rfl

/-- Preimage of a subsemiheap under a `SemiheapAntiHom`. -/
def comapAntiHom (f : SemiheapAntiHom α β) (T : Subsemiheap β) : Subsemiheap α where
  carrier := f ⁻¹' T
  triple_mem' _ _ _ ha hb hc := by
    change f (Semiheap.triple _ _ _) ∈ T
    rw [f.map_triple]
    exact T.triple_mem hc hb ha

@[simp, grind =] theorem coe_comapAntiHom (f : SemiheapAntiHom α β) (T : Subsemiheap β) :
    (T.comapAntiHom f : Set α) = f ⁻¹' T := rfl

@[simp, grind =] theorem mem_comapAntiHom {f : SemiheapAntiHom α β} {T : Subsemiheap β}
    {x : α} : x ∈ T.comapAntiHom f ↔ f x ∈ T := Iff.rfl

/-- Image of a subsemiheap under a `SemiheapAntiHom`. -/
def mapAntiHom (f : SemiheapAntiHom α β) (T : Subsemiheap α) : Subsemiheap β where
  carrier := f '' T
  triple_mem' := by
    rintro _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨Semiheap.triple c b a, T.triple_mem hc hb ha, f.map_triple c b a⟩

@[simp, grind =] theorem coe_mapAntiHom (f : SemiheapAntiHom α β) (T : Subsemiheap α) :
    (T.mapAntiHom f : Set β) = f '' T := rfl

@[simp, grind =] theorem mem_mapAntiHom {f : SemiheapAntiHom α β} {T : Subsemiheap α}
    {y : β} : y ∈ T.mapAntiHom f ↔ ∃ x ∈ T, f x = y := Set.mem_image f T y

theorem mem_mapAntiHom_of_mem (f : SemiheapAntiHom α β) {T : Subsemiheap α} {x : α}
    (hx : x ∈ T) : f x ∈ T.mapAntiHom f :=
  Set.mem_image_of_mem f hx

theorem gc_mapAntiHom_comapAntiHom (f : SemiheapAntiHom α β) :
    GaloisConnection (mapAntiHom f) (comapAntiHom f) :=
  fun _ _ ↦ Set.image_subset_iff

/-- Preimage of a subsemiheap under a `SemiheapAntiEquiv`. -/
def comapAntiEquiv (e : SemiheapAntiEquiv α β) (T : Subsemiheap β) : Subsemiheap α :=
  T.comapAntiHom e.toSemiheapAntiHom

@[simp, grind =] theorem coe_comapAntiEquiv (e : SemiheapAntiEquiv α β) (T : Subsemiheap β) :
    (T.comapAntiEquiv e : Set α) = e ⁻¹' T := rfl

@[simp, grind =] theorem mem_comapAntiEquiv {e : SemiheapAntiEquiv α β} {T : Subsemiheap β}
    {x : α} : x ∈ T.comapAntiEquiv e ↔ e x ∈ T := Iff.rfl

/-- Image of a subsemiheap under a `SemiheapAntiEquiv`. -/
def mapAntiEquiv (e : SemiheapAntiEquiv α β) (T : Subsemiheap α) : Subsemiheap β :=
  T.mapAntiHom e.toSemiheapAntiHom

@[simp, grind =] theorem coe_mapAntiEquiv (e : SemiheapAntiEquiv α β) (T : Subsemiheap α) :
    (T.mapAntiEquiv e : Set β) = e '' T := rfl

@[simp, grind =] theorem mem_mapAntiEquiv {e : SemiheapAntiEquiv α β} {T : Subsemiheap α}
    {y : β} : y ∈ T.mapAntiEquiv e ↔ ∃ x ∈ T, e x = y := Set.mem_image e T y

theorem mem_mapAntiEquiv_of_mem (e : SemiheapAntiEquiv α β) {T : Subsemiheap α} {x : α}
    (hx : x ∈ T) : e x ∈ T.mapAntiEquiv e :=
  Set.mem_image_of_mem e hx

theorem mem_mapAntiEquiv_iff_mem (e : SemiheapAntiEquiv α β) {T : Subsemiheap α}
    {x : α} : e x ∈ T.mapAntiEquiv e ↔ x ∈ T :=
  e.injective.mem_set_image

theorem mapAntiEquiv_mono {e : SemiheapAntiEquiv α β} {T₁ T₂ : Subsemiheap α} (h : T₁ ≤ T₂) :
    T₁.mapAntiEquiv e ≤ T₂.mapAntiEquiv e :=
  Set.image_mono h

theorem mapAntiEquiv_symm_eq_comapAntiEquiv (e : SemiheapAntiEquiv α β) (T : Subsemiheap β) :
    T.mapAntiEquiv e.symm = T.comapAntiEquiv e :=
  ext_mem fun x ↦ ⟨fun ⟨y, hy, hyx⟩ ↦ by
      rw [mem_comapAntiEquiv, ← hyx, SemiheapAntiEquiv.coe_toSemiheapAntiHom,
        e.apply_symm_apply]
      exact hy,
    fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩⟩

theorem comapAntiEquiv_symm_eq_mapAntiEquiv (e : SemiheapAntiEquiv α β) (T : Subsemiheap α) :
    T.comapAntiEquiv e.symm = T.mapAntiEquiv e := by
  simpa only [SemiheapAntiEquiv.symm_symm] using
    (mapAntiEquiv_symm_eq_comapAntiEquiv e.symm T).symm

@[simp] theorem comapAntiEquiv_mapAntiEquiv (e : SemiheapAntiEquiv α β) (T : Subsemiheap α) :
    (T.mapAntiEquiv e).comapAntiEquiv e = T :=
  ext_mem fun _ ↦ by simp only [mem_comapAntiEquiv, mem_mapAntiEquiv_iff_mem]

@[simp] theorem mapAntiEquiv_comapAntiEquiv (e : SemiheapAntiEquiv α β) (T : Subsemiheap β) :
    (T.comapAntiEquiv e).mapAntiEquiv e = T :=
  ext_mem fun y ↦ ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx,
    fun hy ↦ ⟨e.symm y, by change e (e.symm y) ∈ T; rw [e.apply_symm_apply]; exact hy,
      e.apply_symm_apply y⟩⟩

/-- Order isomorphism of subsemiheap lattices induced by a `SemiheapAntiEquiv`. -/
def antiEquivOrderIso (e : SemiheapAntiEquiv α β) : Subsemiheap α ≃o Subsemiheap β where
  toFun T := T.mapAntiEquiv e
  invFun T := T.comapAntiEquiv e
  left_inv := comapAntiEquiv_mapAntiEquiv e
  right_inv := mapAntiEquiv_comapAntiEquiv e
  map_rel_iff' {_ _} :=
    ⟨fun h _ hx ↦ (mem_mapAntiEquiv_iff_mem e).mp (h (mem_mapAntiEquiv_of_mem e hx)),
      fun h ↦ mapAntiEquiv_mono h⟩

@[simp, grind =] theorem antiEquivOrderIso_apply (e : SemiheapAntiEquiv α β)
    (T : Subsemiheap α) : antiEquivOrderIso e T = T.mapAntiEquiv e := rfl

@[simp, grind =] theorem antiEquivOrderIso_symm_apply (e : SemiheapAntiEquiv α β)
    (T : Subsemiheap β) : (antiEquivOrderIso e).symm T = T.comapAntiEquiv e := rfl

end MorphismsAndInductiveLimits

end Subsemiheap

end Semigroup

/-! ### 5. Inverse Semigroups as Semiheaps and Idempotent Cuts -/

namespace InverseSemigroup

open Semigroup

section CanonicalSemiheap

/-- Every inverse semigroup $S$ carries a canonical semiheap structure with ternary operation
`triple x y z = x * star y * z`. -/
instance toSemiheap (S : Type*) [InverseSemigroup S] : Semiheap S where
  triple x y z := x * star y * z
  triple_assoc_left a b c d e := by simp only [star_mul, star_star, mul_assoc]
  triple_assoc_right a b c d e := by simp only [star_mul, star_star, mul_assoc]

/-- Definitional formula for `Semiheap.triple` on an inverse semigroup. -/
lemma triple_def {S : Type*} [InverseSemigroup S] (x y z : S) :
    Semiheap.triple x y z = x * star y * z := rfl

/-- In the canonical semiheap of an inverse semigroup, every element is ternary-idempotent:
$[x, x, x] = x$. -/
theorem triple_self_self_self {S : Type*} [InverseSemigroup S] (x : S) :
    Semiheap.triple x x x = x :=
  InverseSemigroup.mul_star_mul_self x

/-- If $e \in E(S)$ is idempotent, then $[x, e, y] = x e y$. -/
theorem triple_idempotent_mid {S : Type*} [InverseSemigroup S] {e : S} (he : e ∈ idempotents S)
    (x y : S) : Semiheap.triple x e y = x * e * y := by
  rw [triple_def, star_eq_self_of_mem_idempotents he]

/-- Every semigroup homomorphism between inverse semigroups induces a `SemiheapHom`. -/
def semiheapHomOfMulHom {S T : Type*} [InverseSemigroup S] [InverseSemigroup T]
    (f : S →ₙ* T) : SemiheapHom S T where
  toFun := f
  map_triple' a b c := by
    simp only [triple_def, map_mul, InverseSemigroup.map_star]

@[simp, grind =] lemma semiheapHomOfMulHom_apply {S T : Type*} [InverseSemigroup S]
    [InverseSemigroup T] (f : S →ₙ* T) (x : S) : semiheapHomOfMulHom f x = f x := rfl

/-- Every semigroup isomorphism between inverse semigroups induces a `SemiheapEquiv`. -/
def semiheapEquivOfMulEquiv {S T : Type*} [InverseSemigroup S] [InverseSemigroup T]
    (e : S ≃* T) : SemiheapEquiv S T where
  equiv := e.toEquiv
  map_triple' a b c := by
    change e (a * star b * c) = e a * star (e b) * e c
    have hb : e (star b) = star (e b) := InverseSemigroup.map_star e.toMulHom b
    rw [map_mul, map_mul, hb]

@[simp, grind =] lemma semiheapEquivOfMulEquiv_apply {S T : Type*} [InverseSemigroup S]
    [InverseSemigroup T] (e : S ≃* T) (x : S) : semiheapEquivOfMulEquiv e x = e x := rfl

/-- On any inverse semigroup $S$, the involution `star` is a semiheap anti-automorphism:
`star [a, b, c] = [star c, star b, star a]`. -/
def starSemiheapAntiEquiv (S : Type*) [InverseSemigroup S] : SemiheapAntiEquiv S S where
  equiv := ⟨star, star, star_star, star_star⟩
  map_triple' a b c := by
    change star (a * star b * c) = star c * star (star b) * star a
    simp only [star_mul, star_star, mul_assoc]

@[simp, grind =] lemma starSemiheapAntiEquiv_apply (S : Type*) [InverseSemigroup S] (x : S) :
    starSemiheapAntiEquiv S x = star x := rfl

@[simp, grind =] lemma starSemiheapAntiEquiv_symm (S : Type*) [InverseSemigroup S] :
    (starSemiheapAntiEquiv S).symm = starSemiheapAntiEquiv S := by
  ext x; rfl

end CanonicalSemiheap

namespace InverseSubsemigroup

variable {S : Type*} [InverseSemigroup S]

/-- Embed an inverse subsemigroup `T` of $S$ as a `Subsemiheap S`. -/
def toSubsemiheap (T : InverseSubsemigroup S) : Subsemiheap S where
  carrier := T
  triple_mem' _ _ _ ha hb hc := T.mul_mem (T.mul_mem ha (T.star_mem hb)) hc

/-- Coercion from `InverseSubsemigroup S` to `Subsemiheap S`. -/
instance instCoeOutSubsemiheap : CoeOut (InverseSubsemigroup S) (Subsemiheap S) :=
  ⟨toSubsemiheap⟩

@[simp, grind =] lemma coe_toSubsemiheap (T : InverseSubsemigroup S) :
    ((T.toSubsemiheap : Subsemiheap S) : Set S) = T := rfl

@[simp, grind =] lemma mem_toSubsemiheap {T : InverseSubsemigroup S} {x : S} :
    x ∈ T.toSubsemiheap ↔ x ∈ T := Iff.rfl

theorem toSubsemiheap_injective : Function.Injective (toSubsemiheap (S := S)) :=
  fun _ _ h ↦ SetLike.ext fun x ↦ by
    simpa only [mem_toSubsemiheap] using SetLike.ext_iff.mp h x

theorem toSubsemiheap_le_iff {T₁ T₂ : InverseSubsemigroup S} :
    T₁.toSubsemiheap ≤ T₂.toSubsemiheap ↔ T₁ ≤ T₂ := Iff.rfl

/-- Order embedding `InverseSubsemigroup S ↪o Subsemiheap S`. -/
def toSubsemiheapOrderEmbedding : InverseSubsemigroup S ↪o Subsemiheap S where
  toFun := toSubsemiheap
  inj' := toSubsemiheap_injective
  map_rel_iff' := toSubsemiheap_le_iff

/-- Canonical semiheap isomorphism between an inverse subsemigroup `T` (with its intrinsic
inverse-semigroup semiheap structure) and `T.toSubsemiheap`. -/
def subtypeSemiheapEquiv (T : InverseSubsemigroup S) : SemiheapEquiv T T.toSubsemiheap where
  equiv := ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_triple' _ _ _ := rfl

/-- Any inverse subsemigroup is fixed as a subsemiheap by the involution anti-automorphism
`starSemiheapAntiEquiv S`. -/
theorem mapAntiEquiv_star_toSubsemiheap (T : InverseSubsemigroup S) :
    T.toSubsemiheap.mapAntiEquiv (starSemiheapAntiEquiv S) = T.toSubsemiheap := by
  refine Subsemiheap.ext_mem fun x ↦ ?_
  rw [Subsemiheap.mem_mapAntiEquiv]
  refine ⟨?_, fun hx ↦ ⟨star x, T.star_mem hx, by rw [starSemiheapAntiEquiv_apply, star_star]⟩⟩
  rintro ⟨y, hy, rfl⟩
  rw [starSemiheapAntiEquiv_apply]
  exact T.star_mem hy

end InverseSubsemigroup

section IdempotentCuts

variable {S : Type*} [InverseSemigroup S]

/-- The *two-sided idempotent cut* $e S f = \{x \in S \mid \exists s \in S,\; x = e s f\}$
determined by idempotents $e, f \in E(S)$, as a `Subsemiheap S`. -/
def idempotentCut (e f : S) (he : e ∈ idempotents S) (hf : f ∈ idempotents S) :
    Subsemiheap S where
  carrier := {x : S | ∃ s : S, x = e * s * f}
  triple_mem' := by
    rintro _ _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩ ⟨s₃, rfl⟩
    refine ⟨s₁ * f * star s₂ * e * s₃, ?_⟩
    have hes : star e = e := star_eq_self_of_mem_idempotents he
    have hfs : star f = f := star_eq_self_of_mem_idempotents hf
    have he2 : e * e = e := mem_idempotents_iff.mp he
    have hf2 : f * f = f := mem_idempotents_iff.mp hf
    calc
      Semiheap.triple (e * s₁ * f) (e * s₂ * f) (e * s₃ * f)
          = (e * s₁ * f) * (star f * star s₂ * star e) * (e * s₃ * f) := by
            simp only [triple_def, star_mul, mul_assoc]
      _ = e * (s₁ * (f * f) * star s₂ * (e * e) * s₃) * f := by
            rw [hes, hfs]; simp only [mul_assoc]
      _ = e * (s₁ * f * star s₂ * e * s₃) * f := by rw [he2, hf2]

@[simp, grind =] theorem mem_idempotentCut_iff {e f : S} (he : e ∈ idempotents S)
    (hf : f ∈ idempotents S) {x : S} :
    x ∈ idempotentCut e f he hf ↔ ∃ s : S, x = e * s * f := Iff.rfl

/-- Fixed-point characterization of `idempotentCut`: $x \in e S f \iff e x f = x$. -/
theorem mem_idempotentCut_iff_eq {e f : S} (he : e ∈ idempotents S) (hf : f ∈ idempotents S)
    {x : S} : x ∈ idempotentCut e f he hf ↔ e * x * f = x := by
  refine ⟨?_, fun h ↦ ⟨x, h.symm⟩⟩
  rintro ⟨s, rfl⟩
  calc
    e * (e * s * f) * f = (e * e) * s * (f * f) := by simp only [mul_assoc]
    _ = e * s * f := by rw [mem_idempotents_iff.mp he, mem_idempotents_iff.mp hf]

theorem mul_mem_idempotentCut (e f : S) (he : e ∈ idempotents S) (hf : f ∈ idempotents S) :
    e * f ∈ idempotentCut e f he hf :=
  ⟨e, by rw [mem_idempotents_iff.mp he]⟩

/-- The *left idempotent cut* $e S = \{x \in S \mid \exists s \in S,\; x = e s\}$ determined by
an idempotent $e \in E(S)$, as a `Subsemiheap S`. -/
def leftIdempotentCut (e : S) (he : e ∈ idempotents S) : Subsemiheap S where
  carrier := {x : S | ∃ s : S, x = e * s}
  triple_mem' := by
    rintro _ _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩ ⟨s₃, rfl⟩
    refine ⟨s₁ * star s₂ * e * s₃, ?_⟩
    have hes : star e = e := star_eq_self_of_mem_idempotents he
    have he2 : e * e = e := mem_idempotents_iff.mp he
    calc
      Semiheap.triple (e * s₁) (e * s₂) (e * s₃)
          = (e * s₁) * (star s₂ * star e) * (e * s₃) := by
            simp only [triple_def, star_mul, mul_assoc]
      _ = e * (s₁ * star s₂ * (e * e) * s₃) := by rw [hes]; simp only [mul_assoc]
      _ = e * (s₁ * star s₂ * e * s₃) := by rw [he2]

@[simp, grind =] theorem mem_leftIdempotentCut_iff {e : S} (he : e ∈ idempotents S) {x : S} :
    x ∈ leftIdempotentCut e he ↔ ∃ s : S, x = e * s := Iff.rfl

/-- Fixed-point characterization of `leftIdempotentCut`: $x \in e S \iff e x = x$. -/
theorem mem_leftIdempotentCut_iff_eq {e : S} (he : e ∈ idempotents S) {x : S} :
    x ∈ leftIdempotentCut e he ↔ e * x = x := by
  refine ⟨?_, fun h ↦ ⟨x, h.symm⟩⟩
  rintro ⟨s, rfl⟩
  rw [← mul_assoc, mem_idempotents_iff.mp he]

theorem self_mem_leftIdempotentCut (e : S) (he : e ∈ idempotents S) :
    e ∈ leftIdempotentCut e he :=
  ⟨e, (mem_idempotents_iff.mp he).symm⟩

/-- The *right idempotent cut* $S f = \{x \in S \mid \exists s \in S,\; x = s f\}$ determined by
an idempotent $f \in E(S)$, as a `Subsemiheap S`. -/
def rightIdempotentCut (f : S) (hf : f ∈ idempotents S) : Subsemiheap S where
  carrier := {x : S | ∃ s : S, x = s * f}
  triple_mem' := by
    rintro _ _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩ ⟨s₃, rfl⟩
    refine ⟨s₁ * f * star s₂ * s₃, ?_⟩
    have hfs : star f = f := star_eq_self_of_mem_idempotents hf
    have hf2 : f * f = f := mem_idempotents_iff.mp hf
    calc
      Semiheap.triple (s₁ * f) (s₂ * f) (s₃ * f)
          = (s₁ * f) * (star f * star s₂) * (s₃ * f) := by
            simp only [triple_def, star_mul, mul_assoc]
      _ = (s₁ * (f * f) * star s₂ * s₃) * f := by rw [hfs]; simp only [mul_assoc]
      _ = (s₁ * f * star s₂ * s₃) * f := by rw [hf2]

@[simp, grind =] theorem mem_rightIdempotentCut_iff {f : S} (hf : f ∈ idempotents S) {x : S} :
    x ∈ rightIdempotentCut f hf ↔ ∃ s : S, x = s * f := Iff.rfl

/-- Fixed-point characterization of `rightIdempotentCut`: $x \in S f \iff x f = x$. -/
theorem mem_rightIdempotentCut_iff_eq {f : S} (hf : f ∈ idempotents S) {x : S} :
    x ∈ rightIdempotentCut f hf ↔ x * f = x := by
  refine ⟨?_, fun h ↦ ⟨x, h.symm⟩⟩
  rintro ⟨s, rfl⟩
  rw [mul_assoc, mem_idempotents_iff.mp hf]

theorem self_mem_rightIdempotentCut (f : S) (hf : f ∈ idempotents S) :
    f ∈ rightIdempotentCut f hf :=
  ⟨f, (mem_idempotents_iff.mp hf).symm⟩

/-- Decomposition of the two-sided idempotent cut as the lattice meet of the left and right
idempotent cuts: $e S f = e S \cap S f$. -/
theorem idempotentCut_eq_inf (e f : S) (he : e ∈ idempotents S) (hf : f ∈ idempotents S) :
    idempotentCut e f he hf = leftIdempotentCut e he ⊓ rightIdempotentCut f hf := by
  refine Subsemiheap.ext_mem fun x ↦ ?_
  rw [mem_idempotentCut_iff_eq he hf, Subsemiheap.mem_inf,
    mem_leftIdempotentCut_iff_eq he, mem_rightIdempotentCut_iff_eq hf]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hl, hr⟩ ↦ by rw [hl, hr]⟩
  · calc
      e * x = e * (e * x * f) := by rw [h]
      _ = (e * e) * x * f := by simp only [mul_assoc]
      _ = e * x * f := by rw [mem_idempotents_iff.mp he]
      _ = x := h
  · calc
      x * f = (e * x * f) * f := by rw [h]
      _ = e * x * (f * f) := by simp only [mul_assoc]
      _ = e * x * f := by rw [mem_idempotents_iff.mp hf]
      _ = x := h

/-- Under the involution anti-automorphism `starSemiheapAntiEquiv`, `leftIdempotentCut e` maps to
`rightIdempotentCut e`. -/
theorem mapAntiEquiv_star_leftIdempotentCut (e : S) (he : e ∈ idempotents S) :
    (leftIdempotentCut e he).mapAntiEquiv (starSemiheapAntiEquiv S) =
      rightIdempotentCut e he := by
  refine Subsemiheap.ext_mem fun x ↦ ?_
  rw [Subsemiheap.mem_mapAntiEquiv, mem_rightIdempotentCut_iff_eq he]
  refine ⟨?_, fun hx ↦ ⟨star x, (mem_leftIdempotentCut_iff_eq he).mpr ?_, star_star x⟩⟩
  · rintro ⟨y, hy, rfl⟩
    rw [starSemiheapAntiEquiv_apply, ← star_eq_self_of_mem_idempotents he, ← star_mul,
      (mem_leftIdempotentCut_iff_eq he).mp hy]
  · simpa only [star_mul, star_star, star_eq_self_of_mem_idempotents he] using congrArg star hx

/-- Under the involution anti-automorphism `starSemiheapAntiEquiv`, `rightIdempotentCut f` maps to
`leftIdempotentCut f`. -/
theorem mapAntiEquiv_star_rightIdempotentCut (f : S) (hf : f ∈ idempotents S) :
    (rightIdempotentCut f hf).mapAntiEquiv (starSemiheapAntiEquiv S) =
      leftIdempotentCut f hf := by
  refine Subsemiheap.ext_mem fun x ↦ ?_
  rw [Subsemiheap.mem_mapAntiEquiv, mem_leftIdempotentCut_iff_eq hf]
  refine ⟨?_, fun hx ↦ ⟨star x, (mem_rightIdempotentCut_iff_eq hf).mpr ?_, star_star x⟩⟩
  · rintro ⟨y, hy, rfl⟩
    rw [starSemiheapAntiEquiv_apply, ← star_eq_self_of_mem_idempotents hf, ← star_mul,
      (mem_rightIdempotentCut_iff_eq hf).mp hy]
  · simpa only [star_mul, star_star, star_eq_self_of_mem_idempotents hf] using congrArg star hx

/-- Under `starSemiheapAntiEquiv`, `idempotentCut e f` swaps its parameters to
`idempotentCut f e`. -/
theorem mapAntiEquiv_star_idempotentCut (e f : S) (he : e ∈ idempotents S)
    (hf : f ∈ idempotents S) :
    (idempotentCut e f he hf).mapAntiEquiv (starSemiheapAntiEquiv S) =
      idempotentCut f e hf he := by
  refine Subsemiheap.ext_mem fun x ↦ ?_
  rw [Subsemiheap.mem_mapAntiEquiv, mem_idempotentCut_iff_eq hf he]
  refine ⟨?_, fun hx ↦ ⟨star x, (mem_idempotentCut_iff_eq he hf).mpr ?_, star_star x⟩⟩
  · rintro ⟨y, hy, rfl⟩
    have hes : star e = e := star_eq_self_of_mem_idempotents he
    have hfs : star f = f := star_eq_self_of_mem_idempotents hf
    calc
      f * star y * e = star f * star y * star e := by rw [hes, hfs]
      _ = star (e * y * f) := by simp only [star_mul, mul_assoc]
      _ = star y := by rw [(mem_idempotentCut_iff_eq he hf).mp hy]
  · simpa only [star_mul, star_star, star_eq_self_of_mem_idempotents he,
      star_eq_self_of_mem_idempotents hf, mul_assoc] using congrArg star hx

section IdentityCuts

/-- Any two-sided identity element $u$ of an inverse semigroup $S$ is idempotent. -/
theorem mem_idempotents_of_isIdentity {u : S} (hu : ∀ x : S, u * x = x ∧ x * u = x) :
    u ∈ idempotents S :=
  mem_idempotents_iff.mpr (hu u).1

/-- For any two-sided identity element $u \in S$, the left cut $e S$ equals $e S u$. -/
theorem leftIdempotentCut_eq_idempotentCut_of_isIdentity {e u : S} (he : e ∈ idempotents S)
    (hu : ∀ x : S, u * x = x ∧ x * u = x) :
    leftIdempotentCut e he = idempotentCut e u he (mem_idempotents_of_isIdentity hu) :=
  Subsemiheap.ext_mem fun x ↦ by
    rw [mem_leftIdempotentCut_iff_eq he,
      mem_idempotentCut_iff_eq he (mem_idempotents_of_isIdentity hu), (hu (e * x)).2]

/-- For any two-sided identity element $u \in S$, the right cut $S f$ equals $u S f$. -/
theorem rightIdempotentCut_eq_idempotentCut_of_isIdentity {f u : S} (hf : f ∈ idempotents S)
    (hu : ∀ x : S, u * x = x ∧ x * u = x) :
    rightIdempotentCut f hf = idempotentCut u f (mem_idempotents_of_isIdentity hu) hf :=
  Subsemiheap.ext_mem fun x ↦ by
    rw [mem_rightIdempotentCut_iff_eq hf,
      mem_idempotentCut_iff_eq (mem_idempotents_of_isIdentity hu) hf, (hu x).1]

/-- For any two-sided identity element $u \in S$, the cut $u S u$ is the whole semiheap $\top$. -/
theorem idempotentCut_of_isIdentity_eq_top {u : S} (hu : ∀ x : S, u * x = x ∧ x * u = x) :
    idempotentCut u u (mem_idempotents_of_isIdentity hu) (mem_idempotents_of_isIdentity hu) =
      ⊤ :=
  Subsemiheap.ext_mem fun x ↦ by
    rw [mem_idempotentCut_iff_eq (mem_idempotents_of_isIdentity hu)
        (mem_idempotents_of_isIdentity hu),
      (hu x).1, (hu x).2]
    exact ⟨fun _ ↦ Subsemiheap.mem_top x, fun _ ↦ rfl⟩

end IdentityCuts

end IdempotentCuts

end InverseSemigroup

/-! ### 6. Concrete Positive and Negative Witnesses on `BicyclicMonoid` -/

namespace Semigroup

namespace BicyclicMonoid

open InverseSemigroup

/-- Characterization of the left idempotent cut at `idem n = (n, n)` in the bicyclic monoid:
$x \in (n, n) \mathcal{B} \iff n \le x_{\mathrm{left}}$. -/
theorem mem_leftIdempotentCut_idem_iff {n : ℕ} {x : BicyclicMonoid} :
    x ∈ leftIdempotentCut (idem n) (idem_mem_idempotents n) ↔ n ≤ x.left := by
  rw [mem_leftIdempotentCut_iff_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hl := congrArg left h
    simp only [mul_left, idem_left, idem_right] at hl
    omega
  · ext <;> simp only [mul_left, mul_right, idem_left, idem_right] <;> omega

/-- Positive nontrivial subsemiheap witness: `leftIdempotentCut (idem 1)` has carrier
$\{x \in \mathcal{B} \mid 1 \le x_{\mathrm{left}}\}$. -/
theorem coe_leftIdempotentCut_idem_one :
    ((leftIdempotentCut (idem 1) (idem_mem_idempotents 1) : Subsemiheap BicyclicMonoid) :
      Set BicyclicMonoid) = {x : BicyclicMonoid | 1 ≤ x.left} :=
  Set.ext fun _ ↦ mem_leftIdempotentCut_idem_iff

/-- `leftIdempotentCut (idem 1)` is nonempty (e.g., it contains $q = (1, 0)$). -/
theorem leftIdempotentCut_idem_one_ne_bot :
    leftIdempotentCut (idem 1) (idem_mem_idempotents 1) ≠ ⊥ := fun h ↦ by
  have hq : q ∈ leftIdempotentCut (idem 1) (idem_mem_idempotents 1) :=
    mem_leftIdempotentCut_idem_iff.mpr (le_refl 1)
  rw [h] at hq
  exact Subsemiheap.notMem_bot q hq

/-- `leftIdempotentCut (idem 1)` is proper (e.g., $1_{\mathcal{B}} = (0, 0)$ is excluded). -/
theorem leftIdempotentCut_idem_one_ne_top :
    leftIdempotentCut (idem 1) (idem_mem_idempotents 1) ≠ ⊤ := fun h ↦ by
  have h1 : (1 : BicyclicMonoid) ∈ leftIdempotentCut (idem 1) (idem_mem_idempotents 1) := by
    rw [h]; exact Subsemiheap.mem_top 1
  have hle := mem_leftIdempotentCut_idem_iff.mp h1
  simp only [one_left] at hle
  omega

/-- `leftIdempotentCut (idem 1)` is a subsemiheap of `BicyclicMonoid` that is not an inverse
subsemigroup (since $q = (1, 0)$ belongs to it while $q^* = p = (0, 1)$ does not). -/
theorem not_isInverseSubsemigroup_leftIdempotentCut_idem_one :
    ¬ IsInverseSubsemigroup
      (leftIdempotentCut (idem 1) (idem_mem_idempotents 1) : Set BicyclicMonoid) := by
  intro hinv
  have hq : q ∈ leftIdempotentCut (idem 1) (idem_mem_idempotents 1) :=
    mem_leftIdempotentCut_idem_iff.mpr (le_refl 1)
  have hp : star q ∈ (leftIdempotentCut (idem 1) (idem_mem_idempotents 1) : Set BicyclicMonoid) :=
    hinv.star_mem hq
  rw [star_q, SetLike.mem_coe, mem_leftIdempotentCut_idem_iff, p_left] at hp
  omega

/-- The subsemigroup $S_{\le} = \{(a, b) \in \mathcal{B} \mid a \le b\}$ of the bicyclic
monoid. -/
def leSubsemigroup : Subsemigroup BicyclicMonoid where
  carrier := {x : BicyclicMonoid | x.left ≤ x.right}
  mul_mem' {a b} ha hb := by
    change a.left ≤ a.right at ha
    change b.left ≤ b.right at hb
    change (a * b).left ≤ (a * b).right
    simp only [mul_left, mul_right]
    omega

lemma leSubsemigroup_def :
    (leSubsemigroup : Set BicyclicMonoid) = {x : BicyclicMonoid | x.left ≤ x.right} := rfl

@[simp, grind =] theorem mem_leSubsemigroup_iff {x : BicyclicMonoid} :
    x ∈ leSubsemigroup ↔ x.left ≤ x.right := Iff.rfl

theorem one_mem_leSubsemigroup : (1 : BicyclicMonoid) ∈ leSubsemigroup := by
  simp only [mem_leSubsemigroup_iff, one_left, one_right, le_refl]

theorem triple_idem_one_p_idem_one :
    Semiheap.triple (idem 1) p (idem 1) = ⟨2, 1⟩ := by
  rw [triple_def]
  ext <;> simp only [mul_left, mul_right, star_left, star_right, idem_left, idem_right,
    p_left, p_right] <;> omega

/-- Negative witness: `[(1, 1), (0, 1), (1, 1)] = (2, 1) ∉ leSubsemigroup`. -/
theorem triple_idem_one_p_idem_one_notMem_leSubsemigroup :
    Semiheap.triple (idem 1) p (idem 1) ∉ leSubsemigroup := by
  rw [triple_idem_one_p_idem_one, mem_leSubsemigroup_iff]
  decide

/-- The subsemigroup $S_{\le}$ (which even contains $1_{\mathcal{B}}$) is not closed under
`Semiheap.triple`. -/
theorem not_closed_triple_leSubsemigroup :
    ¬ (∀ a b c : BicyclicMonoid, a ∈ leSubsemigroup → b ∈ leSubsemigroup →
      c ∈ leSubsemigroup → Semiheap.triple a b c ∈ leSubsemigroup) := by
  intro h
  exact triple_idem_one_p_idem_one_notMem_leSubsemigroup
    (h (idem 1) p (idem 1) (le_refl 1) (Nat.zero_le 1) (le_refl 1))

/-- There is no `Subsemiheap BicyclicMonoid` with carrier
`(leSubsemigroup : Set BicyclicMonoid)`. -/
theorem not_exists_subsemiheap_carrier_eq_leSubsemigroup :
    ¬ ∃ H : Subsemiheap BicyclicMonoid, (H : Set BicyclicMonoid) = leSubsemigroup := by
  rintro ⟨H, hH⟩
  apply not_closed_triple_leSubsemigroup
  intro a b c ha hb hc
  rw [← SetLike.mem_coe, ← hH, SetLike.mem_coe] at ha hb hc ⊢
  exact H.triple_mem ha hb hc

/-- Bonus separation witness: the odd-parity subset $\{x \in \mathcal{B} \mid \mathrm{Odd}(x_1 +
x_2)\}$ is an infinite `Subsemiheap BicyclicMonoid` that is not closed under multiplication. -/
def oddParitySubsemiheap : Subsemiheap BicyclicMonoid where
  carrier := {x : BicyclicMonoid | Odd (x.left + x.right)}
  triple_mem' := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ ha hb hc
    change Odd (a₁ + a₂) at ha
    change Odd (b₁ + b₂) at hb
    change Odd (c₁ + c₂) at hc
    change Odd ((Semiheap.triple (⟨a₁, a₂⟩ : BicyclicMonoid) ⟨b₁, b₂⟩ ⟨c₁, c₂⟩).left +
      (Semiheap.triple (⟨a₁, a₂⟩ : BicyclicMonoid) ⟨b₁, b₂⟩ ⟨c₁, c₂⟩).right)
    rcases ha with ⟨k₁, hk₁⟩
    rcases hb with ⟨k₂, hk₂⟩
    rcases hc with ⟨k₃, hk₃⟩
    rw [triple_def]
    simp only [mul_left, mul_right, star_left, star_right]
    refine ⟨(a₁ + a₂ + b₁ + b₂ + c₁ + c₂ - 1) / 2 - min a₂ b₂ - min (a₂ + b₁ - min a₂ b₂) c₁, ?_⟩
    have hdiff : ((a₁ + b₂ - min a₂ b₂ + c₁ - min (a₂ + b₁ - min a₂ b₂) c₁) +
        (a₂ + b₁ - min a₂ b₂ + c₂ - min (a₂ + b₁ - min a₂ b₂) c₁)) =
        (a₁ + a₂) + (b₁ + b₂) + (c₁ + c₂) - 2 * min a₂ b₂ -
          2 * min (a₂ + b₁ - min a₂ b₂) c₁ := by omega
    omega

theorem p_mem_oddParitySubsemiheap : p ∈ oddParitySubsemiheap := ⟨0, rfl⟩

theorem p_mul_p_notMem_oddParitySubsemiheap : p * p ∉ oddParitySubsemiheap := by
  intro h
  change Odd ((p * p).left + (p * p).right) at h
  simp only [mul_left, mul_right, p_left, p_right, min_zero, Nat.add_zero, Nat.sub_zero,
    Nat.zero_add] at h
  exact (by decide : ¬ Odd 2) h

/-- Finite truncated idempotent subsemiheaps `boundedIdemSubsemiheap n` consisting of diagonal
idempotents $(k, k)$ with $k \le n$. -/
def boundedIdemSubsemiheap (n : ℕ) : Subsemiheap BicyclicMonoid where
  carrier := {x : BicyclicMonoid | x.left = x.right ∧ x.left ≤ n}
  triple_mem' := by
    rintro a b c ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩ ⟨hc₁, hc₂⟩
    rw [triple_def]
    refine ⟨?_, ?_⟩ <;> simp only [mul_left, mul_right, star_left, star_right] <;> omega

theorem monotone_boundedIdemSubsemiheap : Monotone boundedIdemSubsemiheap := by
  intro m n hmn x ⟨hx₁, hx₂⟩
  exact ⟨hx₁, hx₂.trans hmn⟩

/-- Directed inductive limit of `boundedIdemSubsemiheap n` equals the idempotent inverse
subsemigroup viewed as a subsemiheap. -/
theorem iSup_boundedIdemSubsemiheap_eq :
    (⨆ n : ℕ, boundedIdemSubsemiheap n) =
      (InverseSubsemigroup.ofSet
        (isInverseSubsemigroup_idempotents BicyclicMonoid)).toSubsemiheap := by
  refine Subsemiheap.ext_mem fun x ↦ ?_
  rw [Subsemiheap.mem_iSup_of_monotone monotone_boundedIdemSubsemiheap,
    InverseSubsemigroup.mem_toSubsemiheap, InverseSubsemigroup.mem_ofSet_iff,
    mem_idempotents_iff]
  exact ⟨fun ⟨n, hx, _⟩ ↦ hx, fun hx ↦ ⟨x.left, hx, le_refl _⟩⟩

end BicyclicMonoid

end Semigroup
