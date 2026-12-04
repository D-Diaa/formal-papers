module

public import PaperLib.Algebra.PseudoMVAlgebra.Basic

/-!
# Ideals, Generated Ideals, Functoriality, Infinitesimals, and Radical

This module develops the foundational ideal theory of Georgescu–Iorgulescu pseudo MV-algebras
(`PseudoMVIdeal`), including their complete frame and distributive lattice structure, generated
(`PseudoMVIdeal.span`) and principal (`PseudoMVIdeal.principal`) ideals, functorial preimages
(`PseudoMVIdeal.comap`), generated images (`PseudoMVIdeal.map`), and kernels (`PseudoMVHom.ker`),
together with proper, prime, and maximal ideals, infinitesimals, Archimedean pseudo MV-algebras,
the Jacobson-type radical, and semisimplicity (the inclusion-preserving `OrderIso` bridge
`MVAlgebra.idealOrderIsoPseudoMVIdeal` with commutative Chang `MVAlgebra.Ideal`s is established in
`PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime`).

## Main declarations

- `PseudoMVIdeal`, `PseudoMVIdeal.span`, `PseudoMVIdeal.principal`, `PseudoMVIdeal.gi`,
  `PseudoMVIdeal.instCompleteLattice`, `PseudoMVIdeal.instFrame`,
  `PseudoMVIdeal.instDistribLattice`: ideals of a pseudo MV-algebra, Galois insertion of `span`,
  finite-sum membership characterization, complete Heyting/frame and distributive lattice
  structure, principal meet formula `principal x ⊓ principal y = principal (x ⊓ y)`, and Boolean
  interval characterization `principal e = [0, e]`.
- `PseudoMVIdeal.comap`, `PseudoMVIdeal.map`, `PseudoMVIdeal.gc_map_comap`, `PseudoMVHom.ker`,
  `PseudoMVHom.injective_iff_ker_eq_bot`: functorial ideal operations, surjective image formula,
  and kernel criterion for injectivity.
- `PseudoMVIdeal.IsProper`, `PseudoMVIdeal.IsPrime`, `PseudoMVIdeal.IsMaximal`,
  `PseudoMVAlgebra.maximalIdeals`, `PseudoMVAlgebra.IsInfinitesimal`,
  `PseudoMVAlgebra.IsArchimedeanPseudoMV`, `PseudoMVAlgebra.radical`,
  `PseudoMVAlgebra.IsSemisimplePseudoMV`: proper, prime, and maximal ideals, infinitesimals,
  Archimedeanity, the Jacobson-type radical $\mathrm{Rad}(M) = \bigcap \mathcal{M}(M)$, and
  semisimplicity.
-/

@[expose] public section

section PseudoMVIdealCore

/-- An *ideal* of a Georgescu–Iorgulescu pseudo MV-algebra `M` is an additive submonoid of `M`
that is downward closed with respect to the natural order (`y ≤ x → x ∈ I → y ∈ I`). -/
structure PseudoMVIdeal (M : Type*) [PseudoMVAlgebra M] extends AddSubmonoid M where
  /-- Downward closure under the natural order of `M`. -/
  mem_of_le' : ∀ {x y : M}, y ≤ x → x ∈ carrier → y ∈ carrier

/-- Underlying `AddSubmonoid` of a `PseudoMVIdeal`. -/
add_decl_doc PseudoMVIdeal.toAddSubmonoid

namespace PseudoMVIdeal

variable {M : Type*} [PseudoMVAlgebra M]

/- `PseudoMVIdeal M` is a fresh bundled subobject structure, so registering `SetLike`,
`AddSubmonoidClass`, and `PartialOrder` globally is diamond-free. -/
/-- `SetLike` instance for `PseudoMVIdeal M`. -/
instance instSetLike : SetLike (PseudoMVIdeal M) M where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by cases I₁; cases I₂; congr; exact SetLike.coe_injective h

/-- `AddSubmonoidClass` instance for `PseudoMVIdeal M`. -/
instance instAddSubmonoidClass : AddSubmonoidClass (PseudoMVIdeal M) M where
  add_mem {I} := I.add_mem'
  zero_mem {I} := I.zero_mem'

/-- Inclusion partial order on `PseudoMVIdeal M`. -/
instance instPartialOrder : PartialOrder (PseudoMVIdeal M) :=
  PartialOrder.ofSetLike (PseudoMVIdeal M)

/-- Extensionality for `PseudoMVIdeal M`. -/
@[ext]
lemma ext {I₁ I₂ : PseudoMVIdeal M} (h : ∀ x : M, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

/-- Downward closure of an ideal `I` under `≤`. -/
theorem mem_of_le (I : PseudoMVIdeal M) {x y : M} (hyx : y ≤ x) (hx : x ∈ I) : y ∈ I :=
  I.mem_of_le' hyx hx

/-- Right multiplication absorption under `pMul`: `x ∈ I → pMul x y ∈ I`. -/
theorem pMul_mem_left (I : PseudoMVIdeal M) {x : M} (hx : x ∈ I) (y : M) :
    PseudoMVAlgebra.pMul x y ∈ I :=
  I.mem_of_le (PseudoMVAlgebra.pMul_le_left x y) hx

/-- Left multiplication absorption under `pMul`: `y ∈ I → pMul x y ∈ I`. -/
theorem pMul_mem_right (I : PseudoMVIdeal M) (x : M) {y : M} (hy : y ∈ I) :
    PseudoMVAlgebra.pMul x y ∈ I :=
  I.mem_of_le (PseudoMVAlgebra.pMul_le_right x y) hy

/-- Left meet absorption: `x ∈ I → x ⊓ y ∈ I`. -/
theorem inf_mem_left (I : PseudoMVIdeal M) {x : M} (hx : x ∈ I) (y : M) : x ⊓ y ∈ I :=
  I.mem_of_le inf_le_left hx

/-- Right meet absorption: `y ∈ I → x ⊓ y ∈ I`. -/
theorem inf_mem_right (I : PseudoMVIdeal M) (x : M) {y : M} (hy : y ∈ I) : x ⊓ y ∈ I :=
  I.mem_of_le inf_le_right hy

/-- Left truncated subtraction absorption: `x ∈ I → pSubL x y ∈ I`. -/
theorem pSubL_mem (I : PseudoMVIdeal M) {x : M} (hx : x ∈ I) (y : M) :
    PseudoMVAlgebra.pSubL x y ∈ I :=
  I.pMul_mem_left hx _

/-- Right truncated subtraction absorption: `x ∈ I → pSubR x y ∈ I`. -/
theorem pSubR_mem (I : PseudoMVIdeal M) {x : M} (hx : x ∈ I) (y : M) :
    PseudoMVAlgebra.pSubR x y ∈ I :=
  I.pMul_mem_right _ hx

/-- Join membership equivalence: `x ⊔ y ∈ I ↔ x ∈ I ∧ y ∈ I`. -/
@[simp, grind =]
theorem sup_mem_iff (I : PseudoMVIdeal M) {x y : M} :
    x ⊔ y ∈ I ↔ x ∈ I ∧ y ∈ I :=
  ⟨fun h ↦ ⟨I.mem_of_le le_sup_left h, I.mem_of_le le_sup_right h⟩,
   fun ⟨hx, hy⟩ ↦ I.mem_of_le (sup_le (PseudoMVAlgebra.le_add_right x y)
     (PseudoMVAlgebra.le_add_left x y)) (add_mem hx hy)⟩

/-- Truncated-sum membership equivalence: `x + y ∈ I ↔ x ∈ I ∧ y ∈ I`. -/
@[simp, grind =]
theorem add_mem_iff (I : PseudoMVIdeal M) {x y : M} :
    x + y ∈ I ↔ x ∈ I ∧ y ∈ I :=
  ⟨fun h ↦ ⟨I.mem_of_le (PseudoMVAlgebra.le_add_right x y) h,
     I.mem_of_le (PseudoMVAlgebra.le_add_left x y) h⟩,
   fun ⟨hx, hy⟩ ↦ add_mem hx hy⟩

end PseudoMVIdeal

end PseudoMVIdealCore

section LatticeAndSpan

namespace PseudoMVIdeal

variable {M : Type*} [PseudoMVAlgebra M]

/-- Arbitrary infimum of a set of `PseudoMVIdeal`s given by set intersection. -/
instance instInfSet : InfSet (PseudoMVIdeal M) where
  sInf s :=
    { carrier := ⋂ I ∈ s, (I : Set M)
      zero_mem' := Set.mem_iInter₂.mpr fun I _ ↦ zero_mem I
      add_mem' hx hy := Set.mem_iInter₂.mpr fun I hI ↦
        add_mem (Set.mem_iInter₂.mp hx I hI) (Set.mem_iInter₂.mp hy I hI)
      mem_of_le' hyx hx := Set.mem_iInter₂.mpr fun I hI ↦
        I.mem_of_le hyx (Set.mem_iInter₂.mp hx I hI) }

/-- Membership characterization for an arbitrary infimum `sInf s` of ideals. -/
@[simp, grind =]
lemma mem_sInf {s : Set (PseudoMVIdeal M)} {x : M} : x ∈ sInf s ↔ ∀ I ∈ s, x ∈ I :=
  Set.mem_iInter₂

/-- Carrier of an arbitrary infimum `sInf s` of ideals is the indexed intersection of carriers. -/
@[simp, norm_cast]
lemma coe_sInf (s : Set (PseudoMVIdeal M)) :
    ((sInf s : PseudoMVIdeal M) : Set M) = ⋂ I ∈ s, (I : Set M) := rfl

/-- Membership characterization for an indexed infimum `⨅ i, f i` of ideals. -/
@[simp, grind =]
lemma mem_iInf {ι : Sort*} {f : ι → PseudoMVIdeal M} {x : M} :
    x ∈ (⨅ i, f i) ↔ ∀ i, x ∈ f i := by
  simp [iInf]

/-- Arbitrary supremum of a set of `PseudoMVIdeal`s. -/
instance instSupSet : SupSet (PseudoMVIdeal M) where
  sSup s := sInf {J : PseudoMVIdeal M | ∀ I ∈ s, I ≤ J}

/-- Complete lattice structure on `PseudoMVIdeal M` ordered by inclusion, with bottom `{0}` and
top `M`. -/
instance instCompleteLattice : CompleteLattice (PseudoMVIdeal M) where
  sup I₁ I₂ := sInf {J : PseudoMVIdeal M | I₁ ≤ J ∧ I₂ ≤ J}
  inf I₁ I₂ :=
    { carrier := I₁ ∩ I₂
      zero_mem' := ⟨zero_mem I₁, zero_mem I₂⟩
      add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
      mem_of_le' hyx hx := ⟨I₁.mem_of_le hyx hx.1, I₂.mem_of_le hyx hx.2⟩ }
  sSup := sSup
  sInf := sInf
  top :=
    { carrier := Set.univ
      zero_mem' := trivial
      add_mem' _ _ := trivial
      mem_of_le' _ _ := trivial }
  bot :=
    { carrier := {0}
      zero_mem' := rfl
      add_mem' hx hy := by
        rw [Set.mem_singleton_iff] at hx hy ⊢
        rw [hx, hy, add_zero]
      mem_of_le' hyx hx := by
        rw [Set.mem_singleton_iff] at hx ⊢
        exact (PseudoMVAlgebra.le_zero_iff _).mp (hyx.trans_eq hx) }
  le_sup_left _ _ _ hx := mem_sInf.mpr fun _ hJ ↦ hJ.1 hx
  le_sup_right _ _ _ hx := mem_sInf.mpr fun _ hJ ↦ hJ.2 hx
  sup_le _ _ J h₁ h₂ _ hx := mem_sInf.mp hx J ⟨h₁, h₂⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  le_top _ _ _ := trivial
  bot_le I x hx := by rw [Set.mem_singleton_iff.mp hx]; exact zero_mem I
  isLUB_sSup _ :=
    ⟨fun I hI _ hx ↦ mem_sInf.mpr fun _ hJ ↦ hJ I hI hx,
     fun J hJ _ hx ↦ mem_sInf.mp hx J hJ⟩
  isGLB_sInf _ :=
    ⟨fun I hI _ hx ↦ mem_sInf.mp hx I hI,
     fun _ hJ _ hx ↦ mem_sInf.mpr fun _ hI ↦ hJ hI hx⟩

/-- Every element belongs to the top ideal `⊤`. -/
@[simp] lemma mem_top (x : M) : x ∈ (⊤ : PseudoMVIdeal M) := trivial

/-- Carrier of the top ideal `⊤` is `Set.univ`. -/
@[simp, norm_cast] lemma coe_top : ((⊤ : PseudoMVIdeal M) : Set M) = Set.univ := rfl

/-- Membership in the bottom ideal `⊥` is equivalent to equality with `0`. -/
@[simp, grind =] lemma mem_bot {x : M} : x ∈ (⊥ : PseudoMVIdeal M) ↔ x = 0 :=
  Set.mem_singleton_iff

/-- Carrier of the bottom ideal `⊥` is `{0}`. -/
@[simp, norm_cast] lemma coe_bot : ((⊥ : PseudoMVIdeal M) : Set M) = {0} := rfl

/-- Membership in the binary meet `I₁ ⊓ I₂` is membership in both ideals. -/
@[simp, grind =] lemma mem_inf {I₁ I₂ : PseudoMVIdeal M} {x : M} :
    x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := Iff.rfl

/-- Carrier of the binary meet `I₁ ⊓ I₂` is the set intersection of carriers. -/
@[simp, norm_cast] lemma coe_inf (I₁ I₂ : PseudoMVIdeal M) :
    ((I₁ ⊓ I₂ : PseudoMVIdeal M) : Set M) = (I₁ : Set M) ∩ (I₂ : Set M) := rfl

/-- An ideal equals `⊤` if and only if it contains `1`. -/
theorem eq_top_iff_one_mem (I : PseudoMVIdeal M) : I = ⊤ ↔ (1 : M) ∈ I :=
  ⟨fun h ↦ h ▸ mem_top 1, fun h1 ↦ ext fun x ↦ ⟨fun _ ↦ trivial,
    fun _ ↦ I.mem_of_le (PseudoMVAlgebra.le_one x) h1⟩⟩

/-- Ideal generated by a subset `S : Set M`:
$\langle S \rangle = \bigcap \{I \mid S \subseteq I\}$. -/
def span (S : Set M) : PseudoMVIdeal M :=
  sInf {I : PseudoMVIdeal M | S ⊆ I}

/-- Definitional equality for `PseudoMVIdeal.span S`. -/
lemma span_def (S : Set M) : span S = sInf {I : PseudoMVIdeal M | S ⊆ I} := rfl

/-- Every generating subset `S` is contained in `span S`. -/
lemma subset_span (S : Set M) : S ⊆ span S :=
  fun _ hx ↦ mem_sInf.mpr fun _ hI ↦ hI hx

/-- Universal property of `span`: `span S ≤ I` if and only if `S ⊆ I`. -/
@[simp, grind =]
lemma span_le {S : Set M} {I : PseudoMVIdeal M} : span S ≤ I ↔ S ⊆ I :=
  ⟨fun h _ hx ↦ h (subset_span S hx), fun h _ hx ↦ mem_sInf.mp hx I h⟩

/-- Galois insertion between `PseudoMVIdeal.span` and coercion to `Set M`. -/
def gi : GaloisInsertion (span : Set M → PseudoMVIdeal M) SetLike.coe :=
  GaloisInsertion.monotoneIntro (fun _ _ h ↦ h)
    (fun _ _ h ↦ span_le.mpr (h.trans (subset_span _)))
    subset_span
    fun I ↦ le_antisymm (span_le.mpr Set.Subset.rfl) (subset_span (I : Set M))

/-- The ideal generated by `∅` is `⊥`. -/
@[simp] lemma span_empty : span (∅ : Set M) = ⊥ := gi.gc.l_bot

/-- The ideal generated by `Set.univ` is `⊤`. -/
@[simp] lemma span_univ : span (Set.univ : Set M) = ⊤ :=
  eq_top_iff.mpr (subset_span Set.univ)

/-- The ideal generated by an ideal `I` is `I` itself. -/
@[simp] lemma span_eq_self (I : PseudoMVIdeal M) : span (I : Set M) = I := gi.l_u_eq I

/-- `span` sends set union to ideal join. -/
lemma span_union (S T : Set M) : span (S ∪ T) = span S ⊔ span T := gi.gc.l_sup

/-- The join `I ⊔ J` equals the ideal generated by the union `(I : Set M) ∪ J`. -/
lemma sup_eq_span_union (I J : PseudoMVIdeal M) : I ⊔ J = span ((I : Set M) ∪ J) := by
  rw [span_union, span_eq_self, span_eq_self]

/-- The supremum `sSup s` equals the ideal generated by the union of all ideals in `s`. -/
lemma sSup_eq_span_sUnion (s : Set (PseudoMVIdeal M)) :
    sSup s = span (⋃ I ∈ s, (I : Set M)) := by
  apply le_antisymm
  · exact sSup_le fun I hI x hx ↦ subset_span _ (Set.mem_biUnion hI hx)
  · rw [span_le]
    exact Set.iUnion₂_subset fun I hI ↦ le_sSup hI

/-- Constructive finite-sum characterization of `span S`: `x ∈ span S` if and only if
`x ≤ l.sum` for some `l : List M` with all entries in `S`. -/
theorem mem_span_iff {S : Set M} {x : M} :
    x ∈ span S ↔ ∃ l : List M, (∀ a ∈ l, a ∈ S) ∧ x ≤ l.sum := by
  let J : PseudoMVIdeal M :=
    { carrier := {z : M | ∃ l : List M, (∀ a ∈ l, a ∈ S) ∧ z ≤ l.sum}
      zero_mem' := ⟨[], by simp, PseudoMVAlgebra.zero_le _⟩
      add_mem' := fun ⟨l₁, hl₁, hx₁⟩ ⟨l₂, hl₂, hx₂⟩ ↦
        ⟨l₁ ++ l₂, fun a ha ↦ (List.mem_append.mp ha).elim (hl₁ a) (hl₂ a),
          (PseudoMVAlgebra.add_mono hx₁ hx₂).trans_eq List.sum_append.symm⟩
      mem_of_le' := fun hyx ⟨l, hl, hx⟩ ↦ ⟨l, hl, hyx.trans hx⟩ }
  have hSJ : S ⊆ J := fun a ha ↦ ⟨[a], fun b hb ↦ (List.mem_singleton.mp hb) ▸ ha, by simp⟩
  have hsum_mem : ∀ ys : List M, (∀ a ∈ ys, a ∈ S) → ys.sum ∈ span S := by
    intro ys hys
    induction ys with
    | nil => rw [List.sum_nil]; exact zero_mem _
    | cons a ys ih =>
      rw [List.sum_cons]
      exact add_mem (subset_span S (hys a List.mem_cons_self))
        (ih fun b hb ↦ hys b (List.mem_cons_of_mem a hb))
  have hJ_le : J ≤ span S := fun z ⟨l, hl, hz⟩ ↦ (span S).mem_of_le hz (hsum_mem l hl)
  have heq : span S = J := le_antisymm (span_le.mpr hSJ) hJ_le
  exact SetLike.ext_iff.mp heq x

/-- Membership in a directed supremum of ideals reduces to membership in a single member. -/
theorem mem_sSup_of_directedOn {s : Set (PseudoMVIdeal M)} (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) {x : M} :
    x ∈ sSup s ↔ ∃ I ∈ s, x ∈ I := by
  refine ⟨fun hx ↦ ?_, fun ⟨I, hI, hxI⟩ ↦ le_sSup hI hxI⟩
  have hx' : x ∈ span (⋃ I ∈ s, (I : Set M)) := sSup_eq_span_sUnion s ▸ hx
  obtain ⟨l, hl, hxl⟩ := mem_span_iff.mp hx'
  have hlist : ∀ ys : List M, (∀ a ∈ ys, a ∈ ⋃ I ∈ s, (I : Set M)) →
      ∃ I ∈ s, ys.sum ∈ I := by
    intro ys hys
    induction ys with
    | nil =>
      obtain ⟨I₀, hI₀⟩ := hne
      exact ⟨I₀, hI₀, zero_mem I₀⟩
    | cons a ys ih =>
      obtain ⟨I₁, hI₁, haI₁⟩ := Set.mem_iUnion₂.mp (hys a List.mem_cons_self)
      obtain ⟨I₂, hI₂, hsumI₂⟩ := ih fun b hb ↦ hys b (List.mem_cons_of_mem a hb)
      obtain ⟨K, hK, hI₁K, hI₂K⟩ := hdir I₁ hI₁ I₂ hI₂
      refine ⟨K, hK, ?_⟩
      rw [List.sum_cons]
      exact add_mem (hI₁K haI₁) (hI₂K hsumI₂)
  obtain ⟨I, hI, hsumI⟩ := hlist l hl
  exact ⟨I, hI, I.mem_of_le hxl hsumI⟩

/-- Finite meets distribute over arbitrary suprema in `PseudoMVIdeal M`. -/
theorem inf_sSup_le_iSup_inf (I : PseudoMVIdeal M) (s : Set (PseudoMVIdeal M)) :
    I ⊓ sSup s ≤ ⨆ J ∈ s, I ⊓ J := by
  rintro x ⟨hxI, hxS⟩
  have hxS' : x ∈ span (⋃ J ∈ s, (J : Set M)) := sSup_eq_span_sUnion s ▸ hxS
  obtain ⟨l, hl, hxl⟩ := mem_span_iff.mp hxS'
  have hriesz : ∀ (ys : List M), (∀ a ∈ ys, a ∈ ⋃ J ∈ s, (J : Set M)) →
      ∀ {z : M}, z ∈ I → z ≤ ys.sum → z ∈ (⨆ J ∈ s, I ⊓ J : PseudoMVIdeal M) := by
    intro ys hys
    induction ys with
    | nil =>
      intro z _ hz
      rw [List.sum_nil, PseudoMVAlgebra.le_zero_iff] at hz
      exact hz ▸ zero_mem _
    | cons a ys ih =>
      intro z hzI hzle
      rw [List.sum_cons] at hzle
      obtain ⟨u, v, hua, hvys, rfl⟩ := PseudoMVAlgebra.exists_add_of_le_add hzle
      obtain ⟨J, hJ, haJ⟩ := Set.mem_iUnion₂.mp (hys a List.mem_cons_self)
      have huI : u ∈ I := I.mem_of_le (PseudoMVAlgebra.le_add_right u v) hzI
      have hvI : v ∈ I := I.mem_of_le (PseudoMVAlgebra.le_add_left u v) hzI
      have hle_biSup : I ⊓ J ≤ ⨆ K ∈ s, I ⊓ K := le_biSup (fun K ↦ I ⊓ K) hJ
      have hu_mem : u ∈ (⨆ K ∈ s, I ⊓ K : PseudoMVIdeal M) :=
        hle_biSup ⟨huI, J.mem_of_le hua haJ⟩
      have hv_mem : v ∈ (⨆ K ∈ s, I ⊓ K : PseudoMVIdeal M) :=
        ih (fun b hb ↦ hys b (List.mem_cons_of_mem a hb)) hvI hvys
      exact add_mem hu_mem hv_mem
  exact hriesz l hl hxI hxl

/-- Complete Heyting algebra (`Order.Frame`) structure on `PseudoMVIdeal M`, proving that finite
meets distribute over arbitrary suprema. -/
instance instFrame : Order.Frame (PseudoMVIdeal M) :=
  Order.Frame.ofMinimalAxioms ⟨inf_sSup_le_iSup_inf⟩

/-- Distributive lattice structure on `PseudoMVIdeal M` ordered by inclusion. -/
instance instDistribLattice : DistribLattice (PseudoMVIdeal M) :=
  inferInstance

/-- Principal ideal
$\langle a \rangle = \{x \in M \mid \exists n \in \mathbb{N},\; x \le n \cdot a\}$ generated by a
single element `a : M`. -/
def principal (a : M) : PseudoMVIdeal M where
  carrier := {x : M | ∃ n : ℕ, x ≤ n • a}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦
    ⟨m + n, (PseudoMVAlgebra.add_mono hm hn).trans_eq (add_nsmul a m n).symm⟩
  mem_of_le' := fun hyx ⟨n, hn⟩ ↦ ⟨n, hyx.trans hn⟩

/-- Membership characterization for the principal ideal `principal a`. -/
@[simp, grind =]
theorem mem_principal {a x : M} : x ∈ principal a ↔ ∃ n : ℕ, x ≤ n • a := Iff.rfl

/-- Definitional equality for the underlying carrier of `principal a`. -/
lemma principal_def (a : M) : (principal a : Set M) = {x : M | ∃ n : ℕ, x ≤ n • a} := rfl

/-- Every element lies in its own principal ideal (`a ∈ principal a`). -/
theorem mem_principal_self (a : M) : a ∈ principal a :=
  ⟨1, by rw [one_nsmul]⟩

/-- Universal property of `principal a`: `principal a ≤ I` if and only if `a ∈ I`. -/
@[simp, grind =]
theorem principal_le_iff {a : M} {I : PseudoMVIdeal M} :
    principal a ≤ I ↔ a ∈ I :=
  ⟨fun h ↦ h (mem_principal_self a),
   fun ha _ ⟨n, hx⟩ ↦ I.mem_of_le hx (nsmul_mem ha n)⟩

/-- The principal ideal generated by `0` is `⊥`. -/
@[simp]
theorem principal_zero : principal (0 : M) = ⊥ :=
  le_antisymm (principal_le_iff.mpr (zero_mem ⊥)) bot_le

/-- The principal ideal generated by `1` is `⊤`. -/
@[simp]
theorem principal_one : principal (1 : M) = ⊤ :=
  eq_top_iff.mpr ((eq_top_iff_one_mem _).mpr (mem_principal_self 1)).ge

/-- Singleton `span` coincides with `principal`: $\langle \{a\} \rangle = \langle a \rangle$. -/
@[simp]
theorem span_singleton (a : M) : span ({a} : Set M) = principal a :=
  le_antisymm
    (span_le.mpr (Set.singleton_subset_iff.mpr (mem_principal_self a)))
    (principal_le_iff.mpr (subset_span _ (Set.mem_singleton a)))

/-- Meet of principal ideals equals the principal ideal of the meet:
$\langle x \rangle \sqcap \langle y \rangle = \langle x \sqcap y \rangle$. -/
theorem principal_inf (x y : M) : principal x ⊓ principal y = principal (x ⊓ y) := by
  refine le_antisymm ?_ (le_inf
    (principal_le_iff.mpr ⟨1, by rw [one_nsmul]; exact inf_le_left⟩)
    (principal_le_iff.mpr ⟨1, by rw [one_nsmul]; exact inf_le_right⟩))
  have hstep1 : ∀ (n : ℕ) {z : M}, z ≤ n • x → z ≤ y → z ∈ principal (x ⊓ y) := by
    intro n
    induction n with
    | zero =>
      intro z hz0 _
      rw [zero_nsmul, PseudoMVAlgebra.le_zero_iff] at hz0
      exact hz0 ▸ zero_mem _
    | succ n ih =>
      intro z hzn hzy
      rw [succ_nsmul] at hzn
      obtain ⟨u, v, hun, hvx, rfl⟩ := PseudoMVAlgebra.exists_add_of_le_add hzn
      have huy : u ≤ y := (PseudoMVAlgebra.le_add_right u v).trans hzy
      have hvy : v ≤ y := (PseudoMVAlgebra.le_add_left u v).trans hzy
      exact add_mem (ih hun huy) ⟨1, by rw [one_nsmul]; exact le_inf hvx hvy⟩
  have hstep2 : ∀ (m : ℕ) {z : M}, z ∈ principal x → z ≤ m • y → z ∈ principal (x ⊓ y) := by
    intro m
    induction m with
    | zero =>
      intro z _ hz0
      rw [zero_nsmul, PseudoMVAlgebra.le_zero_iff] at hz0
      exact hz0 ▸ zero_mem _
    | succ m ih =>
      intro z hzx hzm
      rw [succ_nsmul] at hzm
      obtain ⟨u, v, hum, hvy, rfl⟩ := PseudoMVAlgebra.exists_add_of_le_add hzm
      have hux : u ∈ principal x := (principal x).mem_of_le (PseudoMVAlgebra.le_add_right u v) hzx
      obtain ⟨n, hvn⟩ : v ∈ principal x :=
        (principal x).mem_of_le (PseudoMVAlgebra.le_add_left u v) hzx
      exact add_mem (ih hux hum) (hstep1 n hvn hvy)
  rintro z ⟨hzx, ⟨m, hzm⟩⟩
  exact hstep2 m hzx hzm

/-- For any Boolean element $e \in \mathcal{B}(M)$, the order interval $[0, e]$ is an ideal equal
to $\langle e \rangle$ (`x ∈ principal e ↔ x ≤ e`). -/
theorem mem_principal_iff_le_of_isBooleanElement {e : M} (he : IsBooleanElement e) {x : M} :
    x ∈ principal e ↔ x ≤ e := by
  have hnsmul : ∀ n : ℕ, n • e ≤ e := by
    intro n
    induction n with
    | zero => rw [zero_nsmul]; exact PseudoMVAlgebra.zero_le e
    | succ n ih => rw [succ_nsmul]; exact (PseudoMVAlgebra.add_mono ih le_rfl).trans_eq he
  exact ⟨fun ⟨n, hn⟩ ↦ hn.trans (hnsmul n), fun hx ↦ ⟨1, by rwa [one_nsmul]⟩⟩

/-- Carrier of `principal e` for a Boolean element `e` is `Set.Iic e = [0, e]`. -/
theorem coe_principal_of_isBooleanElement {e : M} (he : IsBooleanElement e) :
    (principal e : Set M) = Set.Iic e :=
  Set.ext fun _ ↦ mem_principal_iff_le_of_isBooleanElement he

end PseudoMVIdeal

end LatticeAndSpan

section FunctorialIdealsAndKernels

namespace PseudoMVIdeal

variable {M N P : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N] [PseudoMVAlgebra P]

/-- Preimage $\varphi^{-1}(J)$ of an ideal `J` of `N` along `φ : PseudoMVHom M N`. -/
def comap (φ : PseudoMVHom M N) (J : PseudoMVIdeal N) : PseudoMVIdeal M where
  carrier := φ ⁻¹' J
  zero_mem' := by rw [Set.mem_preimage, map_zero]; exact zero_mem J
  add_mem' hx hy := by rw [Set.mem_preimage, map_add]; exact add_mem hx hy
  mem_of_le' hyx hx := J.mem_of_le (OrderHomClass.mono φ hyx) hx

/-- Membership characterization for the preimage ideal `J.comap φ`. -/
@[simp, grind =]
lemma mem_comap {φ : PseudoMVHom M N} {J : PseudoMVIdeal N} {x : M} :
    x ∈ J.comap φ ↔ φ x ∈ J := Iff.rfl

/-- Definitional equality for the underlying carrier of `J.comap φ`. -/
lemma comap_def (φ : PseudoMVHom M N) (J : PseudoMVIdeal N) :
    (J.comap φ : Set M) = φ ⁻¹' J := rfl

/-- Preimage along the identity homomorphism is the identity on ideals. -/
@[simp] lemma comap_id (I : PseudoMVIdeal M) : I.comap (PseudoMVHom.id M) = I := rfl

/-- Contravariant functoriality of `PseudoMVIdeal.comap` under homomorphism composition. -/
lemma comap_comp (ψ : PseudoMVHom N P) (φ : PseudoMVHom M N) (K : PseudoMVIdeal P) :
    K.comap (ψ.comp φ) = (K.comap ψ).comap φ := rfl

/-- Preimage of the top ideal `⊤` is `⊤`. -/
@[simp] lemma comap_top (φ : PseudoMVHom M N) : (⊤ : PseudoMVIdeal N).comap φ = ⊤ := rfl

/-- Preimage preserves binary meets of ideals. -/
lemma comap_inf (φ : PseudoMVHom M N) (J₁ J₂ : PseudoMVIdeal N) :
    (J₁ ⊓ J₂).comap φ = J₁.comap φ ⊓ J₂.comap φ := rfl

/-- Generated image ideal $\langle \varphi(I) \rangle$ of an ideal `I` of `M` along
`φ : PseudoMVHom M N`. -/
def map (φ : PseudoMVHom M N) (I : PseudoMVIdeal M) : PseudoMVIdeal N :=
  span (φ '' I)

/-- Definitional equality `I.map φ = span (φ '' I)`. -/
lemma map_def (φ : PseudoMVHom M N) (I : PseudoMVIdeal M) :
    I.map φ = span (φ '' I) := rfl

/-- Explicit membership formula for `I.map φ`: `y ∈ I.map φ ↔ ∃ x ∈ I, y ≤ φ x`. -/
theorem mem_map_iff {φ : PseudoMVHom M N} {I : PseudoMVIdeal M} {y : N} :
    y ∈ I.map φ ↔ ∃ x ∈ I, y ≤ φ x := by
  rw [map_def, mem_span_iff]
  refine ⟨fun ⟨l, hl, hyl⟩ ↦ ?_, fun ⟨x, hxI, hyx⟩ ↦
    ⟨[φ x], fun a ha ↦ (List.mem_singleton.mp ha) ▸ ⟨x, hxI, rfl⟩, by simpa using hyx⟩⟩
  have hsum : ∀ ys : List N, (∀ b ∈ ys, b ∈ φ '' I) → ∃ x ∈ I, ys.sum = φ x := by
    intro ys hys
    induction ys with
    | nil => exact ⟨0, zero_mem I, (map_zero φ).symm⟩
    | cons c ys ih =>
      have hc := hys c List.mem_cons_self
      have hys' : ∀ d ∈ ys, d ∈ φ '' I := fun d hd ↦ hys d (List.mem_cons_of_mem c hd)
      obtain ⟨x₁, hx₁, hcx₁⟩ := hc
      obtain ⟨x₂, hx₂, hx₂eq⟩ := ih hys'
      exact ⟨x₁ + x₂, add_mem hx₁ hx₂, by rw [List.sum_cons, ← hcx₁, hx₂eq, map_add]⟩
  obtain ⟨x, hxI, hxeq⟩ := hsum l hl
  exact ⟨x, hxI, hyl.trans_eq hxeq⟩

/-- `(map φ, comap φ)` forms a Galois connection between `PseudoMVIdeal M` and
`PseudoMVIdeal N`. -/
theorem gc_map_comap (φ : PseudoMVHom M N) :
    GaloisConnection (PseudoMVIdeal.map φ) (PseudoMVIdeal.comap φ) :=
  fun _ _ ↦ span_le.trans Set.image_subset_iff

/-- Generated image along the identity homomorphism is the identity on ideals. -/
@[simp]
lemma map_id (I : PseudoMVIdeal M) : I.map (PseudoMVHom.id M) = I := by
  rw [map_def, PseudoMVHom.id_def, Set.image_id, span_eq_self]

/-- Covariant functoriality of `PseudoMVIdeal.map` under homomorphism composition. -/
lemma map_comp (ψ : PseudoMVHom N P) (φ : PseudoMVHom M N) (I : PseudoMVIdeal M) :
    I.map (ψ.comp φ) = (I.map φ).map ψ := by
  apply le_antisymm
  · rw [gc_map_comap, comap_comp]
    exact (gc_map_comap φ _ _).mp ((gc_map_comap ψ _ _).mp le_rfl)
  · rw [gc_map_comap, gc_map_comap, ← comap_comp]
    exact (gc_map_comap (ψ.comp φ)).le_u_l I

/-- Generated image of the bottom ideal `⊥` is `⊥`. -/
@[simp]
lemma map_bot (φ : PseudoMVHom M N) : (⊥ : PseudoMVIdeal M).map φ = ⊥ :=
  (gc_map_comap φ).l_bot

/-- When `φ : PseudoMVHom M N` is surjective, the generated image ideal `I.map φ` equals the set
image `φ '' I` as sets. -/
theorem coe_map_of_surjective {φ : PseudoMVHom M N} (hφ : Function.Surjective φ)
    (I : PseudoMVIdeal M) :
    (I.map φ : Set N) = φ '' I := by
  ext y
  change y ∈ I.map φ ↔ y ∈ φ '' I
  rw [mem_map_iff]
  refine ⟨fun ⟨x, hxI, hyx⟩ ↦ ?_, fun ⟨x, hxI, hxy⟩ ↦ ⟨x, hxI, hxy.symm.le⟩⟩
  obtain ⟨z, rfl⟩ := hφ y
  refine ⟨z ⊓ x, I.inf_mem_right z hxI, ?_⟩
  rw [map_inf]
  exact inf_eq_left.mpr hyx

/-- Membership characterization for `I.map φ` when `φ` is surjective. -/
theorem mem_map_iff_of_surjective {φ : PseudoMVHom M N} (hφ : Function.Surjective φ)
    {I : PseudoMVIdeal M} {y : N} :
    y ∈ I.map φ ↔ ∃ x ∈ I, φ x = y := by
  change y ∈ (I.map φ : Set N) ↔ ∃ x ∈ I, φ x = y
  rw [coe_map_of_surjective hφ]
  rfl

end PseudoMVIdeal

namespace PseudoMVHom

variable {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]

/-- Kernel ideal $\ker(\varphi) = \varphi^{-1}(\{0\})$ of a pseudo MV-algebra homomorphism
`φ : PseudoMVHom M N`. -/
def ker (φ : PseudoMVHom M N) : PseudoMVIdeal M :=
  (⊥ : PseudoMVIdeal N).comap φ

/-- Membership characterization for the kernel ideal `φ.ker`. -/
@[simp, grind =]
theorem mem_ker {φ : PseudoMVHom M N} {x : M} : x ∈ φ.ker ↔ φ x = 0 :=
  PseudoMVIdeal.mem_bot

/-- Definitional equality `φ.ker = ⊥.comap φ`. -/
lemma ker_def (φ : PseudoMVHom M N) : φ.ker = (⊥ : PseudoMVIdeal N).comap φ := rfl

/-- The kernel of the identity homomorphism is `⊥`. -/
@[simp]
theorem ker_id : (PseudoMVHom.id M).ker = ⊥ := rfl

/-- Two elements have the same image under `φ` iff both truncated differences `pSubL x y` and
`pSubL y x` belong to `φ.ker`. -/
theorem map_eq_iff_pSubL_mem_ker (φ : PseudoMVHom M N) (x y : M) :
    φ x = φ y ↔ PseudoMVAlgebra.pSubL x y ∈ φ.ker ∧ PseudoMVAlgebra.pSubL y x ∈ φ.ker := by
  rw [mem_ker, mem_ker, map_pSubL, map_pSubL, PseudoMVAlgebra.pSubL_def,
    PseudoMVAlgebra.pSubL_def, ← PseudoMVAlgebra.le_iff_pMul_pNegL_eq_zero,
    ← PseudoMVAlgebra.le_iff_pMul_pNegL_eq_zero]
  exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂⟩

/-- A pseudo MV-algebra homomorphism `φ` is injective if and only if `φ.ker = ⊥`. -/
theorem injective_iff_ker_eq_bot (φ : PseudoMVHom M N) :
    Function.Injective φ ↔ φ.ker = ⊥ := by
  refine ⟨fun hinj ↦ PseudoMVIdeal.ext fun x ↦ ?_, fun hker x y hxy ↦ ?_⟩
  · rw [mem_ker, PseudoMVIdeal.mem_bot, ← map_zero φ, hinj.eq_iff]
  · obtain ⟨h₁, h₂⟩ := (φ.map_eq_iff_pSubL_mem_ker x y).mp hxy
    rw [hker, PseudoMVIdeal.mem_bot, PseudoMVAlgebra.pSubL_def,
      ← PseudoMVAlgebra.le_iff_pMul_pNegL_eq_zero] at h₁ h₂
    exact le_antisymm h₁ h₂

end PseudoMVHom

end FunctorialIdealsAndKernels

section ClassesInfinitesimalsAndRadical

namespace PseudoMVIdeal

variable {M : Type*} [PseudoMVAlgebra M]

/-- An ideal `I` of `M` is *proper* if `(1 : M) ∉ I` (equivalently `I ≠ ⊤`). -/
def IsProper (I : PseudoMVIdeal M) : Prop :=
  (1 : M) ∉ I

/-- Unfolding characterization of `PseudoMVIdeal.IsProper`. -/
@[simp, grind =]
theorem isProper_iff (I : PseudoMVIdeal M) : I.IsProper ↔ (1 : M) ∉ I := Iff.rfl

/-- Properness is equivalent to `I ≠ ⊤`. -/
theorem isProper_iff_ne_top (I : PseudoMVIdeal M) : I.IsProper ↔ I ≠ ⊤ :=
  not_congr I.eq_top_iff_one_mem.symm

/-- `⊤` is never proper. -/
theorem not_isProper_top : ¬ (⊤ : PseudoMVIdeal M).IsProper :=
  fun h ↦ h (mem_top 1)

/-- `⊥` is proper iff `M` is `Nontrivial`. -/
theorem isProper_bot_iff_nontrivial :
    (⊥ : PseudoMVIdeal M).IsProper ↔ Nontrivial M := by
  rw [isProper_iff, mem_bot, PseudoMVAlgebra.nontrivial_iff_one_ne_zero]

/-- An ideal `P` of `M` is *prime* if `P ≠ ⊤` and `x ⊓ y ∈ P → x ∈ P ∨ y ∈ P` for all `x, y`. -/
def IsPrime (P : PseudoMVIdeal M) : Prop :=
  P ≠ ⊤ ∧ ∀ ⦃x y : M⦄, x ⊓ y ∈ P → x ∈ P ∨ y ∈ P

/-- Unfolding characterization of `PseudoMVIdeal.IsPrime`. -/
@[simp, grind =]
theorem isPrime_iff (P : PseudoMVIdeal M) :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ ⦃x y : M⦄, x ⊓ y ∈ P → x ∈ P ∨ y ∈ P := Iff.rfl

/-- Every prime ideal is distinct from `⊤`. -/
theorem IsPrime.ne_top {P : PseudoMVIdeal M} (hP : P.IsPrime) : P ≠ ⊤ := hP.1

/-- Every prime ideal is proper. -/
theorem IsPrime.isProper {P : PseudoMVIdeal M} (hP : P.IsPrime) : P.IsProper :=
  (P.isProper_iff_ne_top).mpr hP.ne_top

/-- If `x ⊓ y` belongs to a prime ideal `P`, then either `x ∈ P` or `y ∈ P`. -/
theorem IsPrime.mem_or_mem {P : PseudoMVIdeal M} (hP : P.IsPrime) {x y : M}
    (hxy : x ⊓ y ∈ P) : x ∈ P ∨ y ∈ P :=
  hP.2 hxy

/-- `⊤` is never prime. -/
theorem not_isPrime_top : ¬ (⊤ : PseudoMVIdeal M).IsPrime :=
  fun h ↦ h.ne_top rfl

/-- An ideal `I` of `M` is *maximal* if `I ≠ ⊤` and every ideal strictly containing `I` equals
`⊤`. -/
def IsMaximal (I : PseudoMVIdeal M) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃J : PseudoMVIdeal M⦄, I < J → J = ⊤

/-- Unfolding characterization of `PseudoMVIdeal.IsMaximal`. -/
@[simp, grind =]
theorem isMaximal_iff (I : PseudoMVIdeal M) :
    I.IsMaximal ↔ I ≠ ⊤ ∧ ∀ ⦃J : PseudoMVIdeal M⦄, I < J → J = ⊤ := Iff.rfl

/-- Every maximal ideal is distinct from `⊤`. -/
theorem IsMaximal.ne_top {I : PseudoMVIdeal M} (hI : I.IsMaximal) : I ≠ ⊤ := hI.1

/-- Every maximal ideal is proper. -/
theorem IsMaximal.isProper {I : PseudoMVIdeal M} (hI : I.IsMaximal) : I.IsProper :=
  (I.isProper_iff_ne_top).mpr hI.ne_top

/-- Any ideal containing a maximal ideal `I` equals either `I` or `⊤`. -/
theorem IsMaximal.eq_or_eq_top {I : PseudoMVIdeal M} (hI : I.IsMaximal) {J : PseudoMVIdeal M}
    (hIJ : I ≤ J) : J = I ∨ J = ⊤ := by
  rcases eq_or_lt_of_le hIJ with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (hI.2 hlt)

/-- `⊤` is never maximal. -/
theorem not_isMaximal_top : ¬ (⊤ : PseudoMVIdeal M).IsMaximal :=
  fun h ↦ h.ne_top rfl

end PseudoMVIdeal

namespace PseudoMVAlgebra

variable {M : Type*} [PseudoMVAlgebra M]

variable (M) in
/-- Set $\mathcal{M}(M)$ of maximal ideals of a pseudo MV-algebra `M`. -/
def maximalIdeals : Set (PseudoMVIdeal M) :=
  {I : PseudoMVIdeal M | I.IsMaximal}

variable (M) in
/-- Definitional equality for the set `maximalIdeals M` of maximal ideals of `M`. -/
lemma maximalIdeals_def :
    maximalIdeals M = {I : PseudoMVIdeal M | I.IsMaximal} := rfl

/-- Membership in `maximalIdeals M` is equivalent to `I.IsMaximal`. -/
@[simp, grind =]
lemma mem_maximalIdeals {I : PseudoMVIdeal M} :
    I ∈ maximalIdeals M ↔ I.IsMaximal := Iff.rfl

/-- An element `x : M` is *infinitesimal* if `(n + 1) x` is defined as a partial multiple in `M`
for every `n : ℕ`. -/
def IsInfinitesimal (x : M) : Prop :=
  ∀ n : ℕ, IsPartialNSMulDefined (n + 1) x

/-- Unfolding characterization of `IsInfinitesimal`. -/
@[simp, grind =]
theorem isInfinitesimal_iff (x : M) :
    IsInfinitesimal x ↔ ∀ n : ℕ, IsPartialNSMulDefined (n + 1) x := Iff.rfl

/-- `0` is always infinitesimal. -/
theorem isInfinitesimal_zero : IsInfinitesimal (0 : M) :=
  fun n ↦ isPartialNSMulDefined_zero_right (n + 1)

/-- In a nontrivial pseudo MV-algebra, `1` is not infinitesimal. -/
theorem not_isInfinitesimal_one [Nontrivial M] : ¬ IsInfinitesimal (1 : M) :=
  fun h ↦ not_isPartialNSMulDefined_two_one (h 1)

/-- Equivalently, `x` is infinitesimal iff `n • x ≤ pNegL x` for all `n : ℕ`. -/
theorem isInfinitesimal_iff_forall_nsmul_le_pNegL (x : M) :
    IsInfinitesimal x ↔ ∀ n : ℕ, n • x ≤ pNegL x :=
  forall_congr' fun n ↦ isPartialNSMulDefined_succ_iff_nsmul_le_pNegL n x

variable (M) in
/-- A pseudo MV-algebra `M` is *Archimedean* if `0` is its only infinitesimal element. -/
def IsArchimedeanPseudoMV : Prop :=
  ∀ ⦃x : M⦄, IsInfinitesimal x → x = 0

/-- Unfolding characterization of `IsArchimedeanPseudoMV`. -/
@[simp, grind =]
theorem isArchimedeanPseudoMV_iff :
    IsArchimedeanPseudoMV M ↔ ∀ ⦃x : M⦄, IsInfinitesimal x → x = 0 := Iff.rfl

variable (M) in
/-- Radical $\mathrm{Rad}(M) = \bigcap \mathcal{M}(M)$ of a pseudo MV-algebra `M` (equal to `⊤`
when `M` is a singleton and $\mathcal{M}(M) = \emptyset$). -/
def radical : PseudoMVIdeal M :=
  sInf (maximalIdeals M)

variable (M) in
/-- Definitional equality for `PseudoMVAlgebra.radical M`. -/
lemma radical_def :
    radical M = sInf (maximalIdeals M) := rfl

/-- Membership characterization for `radical M`: an element lies in the radical iff it belongs to
every maximal ideal. -/
@[simp, grind =]
theorem mem_radical {x : M} :
    x ∈ radical M ↔ ∀ I : PseudoMVIdeal M, I.IsMaximal → x ∈ I :=
  PseudoMVIdeal.mem_sInf

variable (M) in
/-- A pseudo MV-algebra `M` is *semisimple* if $\mathrm{Rad}(M) = \{0\}$. -/
def IsSemisimplePseudoMV : Prop :=
  radical M = ⊥

/-- Unfolding characterization of `IsSemisimplePseudoMV`. -/
@[simp, grind =]
theorem isSemisimplePseudoMV_iff :
    IsSemisimplePseudoMV M ↔ radical M = ⊥ := Iff.rfl

end PseudoMVAlgebra

export PseudoMVAlgebra (IsInfinitesimal IsArchimedeanPseudoMV IsSemisimplePseudoMV)

namespace PseudoMVEquiv

variable {M : Type*} [PseudoMVAlgebra M]

/-- Isomorphisms preserve and reflect `IsInfinitesimal`. -/
@[grind =]
theorem isInfinitesimal_map_iff {N : Type*} [PseudoMVAlgebra N]
    (e : PseudoMVEquiv M N) (x : M) :
    IsInfinitesimal (e x) ↔ IsInfinitesimal x :=
  forall_congr' fun n ↦ e.isPartialNSMulDefined_map_iff (n + 1) x

/-- Isomorphisms preserve and reflect `IsArchimedeanPseudoMV`. -/
theorem isArchimedeanPseudoMV_iff {N : Type*} [PseudoMVAlgebra N]
    (e : PseudoMVEquiv M N) :
    IsArchimedeanPseudoMV M ↔ IsArchimedeanPseudoMV N := by
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · have h0 := h ((e.symm.isInfinitesimal_map_iff y).mpr hy)
    simpa [h0] using (e.apply_symm_apply y).symm
  · exact EquivLike.injective e ((h ((e.isInfinitesimal_map_iff x).mpr hx)).trans (map_zero e).symm)

end PseudoMVEquiv

end ClassesInfinitesimalsAndRadical
