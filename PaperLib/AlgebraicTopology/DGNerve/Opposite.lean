module

public import TauCeti.AlgebraicTopology.DGNerve.Functor
public import TauCeti.AlgebraicTopology.DGNerve.Nerve
public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.Algebra.Homology.LinearHomComplex.Enrichment
public import TauCeti.CategoryTheory.DG.Opposite.Basic
public import TauCeti.CategoryTheory.Enriched.OppositeFunctor

import TauCeti.AlgebraicTopology.DGNerve.TerminalVertex
import TauCeti.CategoryTheory.DG.CochainComplex.Basic
import TauCeti.CategoryTheory.DG.HomComplexData
import TauCeti.CategoryTheory.DG.Opposite.Functor
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Finset.Basic

/-!
# Opposite Duality, Sharp Initiality, and Zero-Object Rigidity for the Differential Graded Nerve

In an $R$-linear differential graded category $\mathcal{C}$, the opposite differential graded
category $\mathcal{C}^{\mathrm{op}}$ keeps the differentials and identities of $\mathcal{C}$ on
reversed Hom complexes while twisting composition by $(-1)^{pq}$. Reversing vertex order on $[n]$
via $\rho_n(k) = n - k$ and twisting each $r$-ary coherence ($r = \#S$) by
$\varepsilon(r) = (-1)^{\binom{r}{2}}$ reconciles face signs and absorbs the Koszul braiding
(`DGNerve.rev_face_sign`, `DGNerve.rev_koszul_sign`), yielding a natural isomorphism
`DGNerve.opIso : TauCeti.dgNerve R Cᵒᵖ ≅ (TauCeti.dgNerve R C).op`.

Transporting `TauCeti.dgNerve.isTerminalVertex_iff` along `DGNerve.opIso` via
`SSet.isInitialVertex_iff_isTerminalVertex_op` yields the sharp initial-vertex criterion
`DGNerve.isInitialVertex_iff` (outgoing exactness in degrees $d \le 0$). Because
$\mathrm{H}^0(\mathcal{C})$ is enriched in $R$-modules, initiality or terminality of $X$ in
`TauCeti.dgNerve R C` forces $\mathrm{id}_X$ to be a coboundary and makes every incoming and
outgoing Hom complex of $X$ exact in *all* integer degrees (`DGNerve.isZeroVertex_tfae`).

## Main declarations

* `DGNerve.opSign`, `DGNerve.rev_face_sign`, `DGNerve.rev_koszul_sign`: quadratic reversal sign
  $\varepsilon(r) = (-1)^{\binom{r}{2}}$ and its face and Koszul sign laws.
* `DGNerve.Simplex.toOp`, `DGNerve.Simplex.fromOp`, `DGNerve.Simplex.opEquiv`: Koszul-signed
  simplex reversal equivalence `TauCeti.DGNerve.Simplex R C n ≃ TauCeti.DGNerve.Simplex R Cᵒᵖ n`
  compatible with simplicial pullback.
* `DGNerve.opIso`, `DGNerve.mapDGNerve_op_comp_opIso_hom`, `DGNerve.fromNerve_comp_opIso_hom`,
  `DGNerve.opEdgeEquiv`: opposite duality isomorphism
  `TauCeti.dgNerve R Cᵒᵖ ≅ (TauCeti.dgNerve R C).op`, functorial naturality, ordinary-nerve
  compatibility, and action on vertices and edges.
* `DGNerve.isInitialVertex_iff`, `DGNerve.isZeroVertex_tfae`: sharp initial-vertex criterion
  and six-way zero-object / contractibility equivalence, together with non-degeneracy and
  separating examples `DGNerve.idConeInt` and `DGNerve.asymBoolDGCategory`.
-/

public section

open CategoryTheory Limits Opposite Finset Simplicial CochainComplex CochainComplex.HomComplex
  HomologicalComplex TauCeti TauCeti.DGNerve

universe v u

namespace DGNerve

/-! ### Quadratic reversal sign calculus -/

/-- The quadratic Koszul reversal sign $\varepsilon(r) = (-1)^{\binom{r}{2}} \in \mathbb{Z}^\times$
twisting $r$-ary coherences of the differential graded nerve under vertex-order reversal. -/
def opSign (r : ℕ) : ℤˣ := ((r.choose 2 : ℕ) : ℤ).negOnePow

/-- Definitional formula `opSign r = (-1) ^ (r.choose 2)`. -/
lemma opSign_def (r : ℕ) : opSign r = ((r.choose 2 : ℕ) : ℤ).negOnePow := by rfl

/-- The reversal sign at cardinality `0` is `1`. -/
@[simp, grind =] lemma opSign_zero : opSign 0 = 1 := by rfl

/-- The reversal sign at cardinality `1` is `1`. -/
@[simp, grind =] lemma opSign_one : opSign 1 = 1 := by rfl

/-- Every reversal sign `opSign r` squares to `1` in `ℤˣ`. -/
@[grind =] lemma opSign_mul_self (r : ℕ) : opSign r * opSign r = 1 := Int.units_mul_self _

private lemma choose_two_add_add_one (p q : ℕ) :
    (p + q + 1).choose 2 = p.choose 2 + q.choose 2 + p * q + p + q := by
  induction q with
  | zero => simp [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  | succ q ih =>
    rw [show p + (q + 1) + 1 = (p + q + 1) + 1 by omega,
      Nat.choose_succ_succ (p + q + 1), Nat.choose_succ_succ q, Nat.choose_one_right,
      Nat.choose_one_right, ih]
    ring

private lemma card_filter_rev_le {n : ℕ} (S : Finset (Fin (n + 1))) (t : Fin (n + 1)) :
    #{u ∈ S.image Fin.rev | t.rev ≤ u} = #{s ∈ S | s ≤ t} := by
  rw [filter_image, card_image_of_injective _ Fin.rev_injective]
  exact congrArg card (filter_congr fun _ _ ↦ Fin.rev_le_rev)

private lemma card_filter_splits {n : ℕ} {S : Finset (Fin (n + 1))} {t : Fin (n + 1)}
    (ht : t ∈ S) :
    #{s ∈ S | s ≤ t} = #{s ∈ S | s < t} + 1 ∧
      #{s ∈ S | t ≤ s} = #{s ∈ S | t < s} + 1 ∧
      #(S.erase t) = #{s ∈ S | s < t} + #{s ∈ S | t < s} ∧
      #S = #{s ∈ S | s < t} + #{s ∈ S | t < s} + 1 := by
  have hle : {s ∈ S | s ≤ t} = insert t {s ∈ S | s < t} := by
    ext s; simp only [mem_filter, mem_insert, le_iff_lt_or_eq]; grind
  have hge : {s ∈ S | t ≤ s} = insert t {s ∈ S | t < s} := by
    ext s; simp only [mem_filter, mem_insert, le_iff_lt_or_eq]; grind
  have hcard_er : #(S.erase t) = #{s ∈ S | s < t} + #{s ∈ S | t < s} := by
    have her : S.erase t = {s ∈ S | s < t} ∪ {s ∈ S | t < s} := by
      ext s; simp only [mem_erase, mem_union, mem_filter, ne_iff_lt_or_gt]; tauto
    rw [her, card_union_of_disjoint (disjoint_filter.2 fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
  exact ⟨by rw [hle, card_insert_of_notMem (by simp)],
    by rw [hge, card_insert_of_notMem (by simp)], hcard_er,
    by rw [← card_erase_add_one ht, hcard_er]⟩

/-- **Reversed face sign identity**: for $t \in S \subseteq \mathrm{Fin}(n + 1)$, the face sign of
$t^{\mathrm{rev}}$ in $S^{\mathrm{rev}}$ multiplied by $\varepsilon(\#(S \setminus \{t\}))$ equals
$\varepsilon(\#S)$ multiplied by the face sign of $t$ in $S$. -/
theorem rev_face_sign {n : ℕ} {S : Finset (Fin (n + 1))} {t : Fin (n + 1)} (ht : t ∈ S) :
    (#{u ∈ S.image Fin.rev | t.rev ≤ u} : ℤ).negOnePow * opSign #(S.erase t) =
      opSign #S * (#{s ∈ S | t ≤ s} : ℤ).negOnePow := by
  obtain ⟨hle, hge, herase, hS⟩ := card_filter_splits ht
  rw [card_filter_rev_le, hle, hge, herase, hS, opSign_def, opSign_def, Nat.choose_succ_succ,
    Nat.choose_one_right, ← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨-(#{s ∈ S | t < s} : ℤ), by push_cast; ring⟩

/-- **Reversed Koszul composition sign identity**: for $t \in S \subseteq \mathrm{Fin}(n + 1)$
splitting $S \setminus \{t\}$ into $p = \#\{s \in S \mid s < t\}$ and
$q = \#\{s \in S \mid t < s\}$ elements, $\varepsilon$ absorbs the Koszul braiding sign
$(-1)^{(-q)(-p)}$ of opposite differential graded composition. -/
theorem rev_koszul_sign {n : ℕ} {S : Finset (Fin (n + 1))} {t : Fin (n + 1)} (ht : t ∈ S) :
    let p := #{s ∈ S | s < t}
    let q := #{s ∈ S | t < s}
    (#{u ∈ S.image Fin.rev | t.rev ≤ u} : ℤ).negOnePow * ((q : ℤ) * p).negOnePow *
        opSign q * opSign p * ((-(q : ℤ)) * (-(p : ℤ))).negOnePow =
      opSign #S * (#{s ∈ S | t ≤ s} : ℤ).negOnePow * ((p : ℤ) * q).negOnePow := by
  intro p q; obtain ⟨hle, hge, -, hS⟩ := card_filter_splits ht
  rw [card_filter_rev_le, hle, hge, hS, opSign_def, opSign_def, opSign_def, choose_two_add_add_one]
  simp only [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨-(q : ℤ), by push_cast; ring⟩

private lemma rev_face_sign_rearranged {n : ℕ} {S : Finset (Fin (n + 1))} {t : Fin (n + 1)}
    (ht : t ∈ S) :
    (#{s ∈ S | t ≤ s} : ℤ).negOnePow * opSign #(S.erase t) =
      opSign #S * (#{u ∈ S.image Fin.rev | t.rev ≤ u} : ℤ).negOnePow := by
  obtain ⟨hle, hge, herase, hS⟩ := card_filter_splits ht
  rw [card_filter_rev_le, hle, hge, herase, hS, opSign_def, opSign_def, Nat.choose_succ_succ,
    Nat.choose_one_right, ← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨-(#{s ∈ S | s < t} : ℤ), by push_cast; ring⟩

private lemma rev_koszul_sign_toOp {n : ℕ} {S : Finset (Fin (n + 1))} {t : Fin (n + 1)}
    (ht : t ∈ S) :
    (#{s ∈ S | t ≤ s} : ℤ).negOnePow * (((#{s ∈ S | s < t} : ℤ) * #{s ∈ S | t < s}).negOnePow *
        (((-(#{s ∈ S | s < t} : ℤ)) * (-(#{s ∈ S | t < s} : ℤ))).negOnePow *
          (opSign #{s ∈ S | t < s} * opSign #{s ∈ S | s < t}))) =
      opSign #S * ((#{u ∈ S.image Fin.rev | t.rev ≤ u} : ℤ).negOnePow *
        ((#{s ∈ S | t < s} : ℤ) * #{s ∈ S | s < t}).negOnePow) := by
  obtain ⟨hle, hge, -, hS⟩ := card_filter_splits ht
  rw [card_filter_rev_le, hle, hge, hS, opSign_def, opSign_def, opSign_def, choose_two_add_add_one]
  simp only [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨-(#{s ∈ S | s < t} : ℤ), by push_cast; ring⟩

private lemma rev_koszul_sign_fromOp {n : ℕ} {S : Finset (Fin (n + 1))} {t : Fin (n + 1)}
    (ht : t ∈ S) :
    (#{s ∈ S | t ≤ s} : ℤ).negOnePow * (((#{s ∈ S | s < t} : ℤ) * #{s ∈ S | t < s}).negOnePow *
        (opSign #{s ∈ S | s < t} * opSign #{s ∈ S | t < s})) =
      opSign #S * ((#{u ∈ S.image Fin.rev | t.rev ≤ u} : ℤ).negOnePow *
        (((#{s ∈ S | t < s} : ℤ) * #{s ∈ S | s < t}).negOnePow *
          ((-(#{s ∈ S | t < s} : ℤ)) * (-(#{s ∈ S | s < t} : ℤ))).negOnePow)) := by
  obtain ⟨hle, hge, -, hS⟩ := card_filter_splits ht
  rw [card_filter_rev_le, hle, hge, hS, opSign_def, opSign_def, opSign_def, choose_two_add_add_one]
  simp only [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨-((#{s ∈ S | s < t} : ℤ) * #{s ∈ S | t < s} + #{s ∈ S | s < t}), by push_cast; ring⟩

/-! ### Simplex reversal between `C` and `Cᵒᵖ` -/

namespace Simplex

section Op

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C] {m n : ℕ}

/-- Reversing the order on `Fin (n + 1)` maps `Ioo i j` into `Ioo j.rev i.rev`. -/
lemma image_rev_subset_Ioo {i j : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (hS : S ⊆ Ioo i j) : S.image Fin.rev ⊆ Ioo j.rev i.rev := fun _ hu ↦ by
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hu
  exact mem_Ioo.2 ⟨Fin.rev_lt_rev.2 (mem_Ioo.1 (hS hs)).2, Fin.rev_lt_rev.2 (mem_Ioo.1 (hS hs)).1⟩

private lemma image_rev_image_rev (S : Finset (Fin (n + 1))) :
    (S.image Fin.rev).image Fin.rev = S := by
  ext s; simp only [mem_image]
  exact ⟨by rintro ⟨u, ⟨t, ht, rfl⟩, rfl⟩; rwa [Fin.rev_rev],
    fun hs ↦ ⟨s.rev, ⟨s, hs, rfl⟩, Fin.rev_rev s⟩⟩

private lemma rev_filter_sets {S : Finset (Fin (n + 1))} (t : Fin (n + 1)) :
    (S.erase t).image Fin.rev = (S.image Fin.rev).erase t.rev ∧
      {s ∈ S | s < t}.image Fin.rev = {u ∈ S.image Fin.rev | t.rev < u} ∧
      {s ∈ S | t < s}.image Fin.rev = {u ∈ S.image Fin.rev | u < t.rev} ∧
      #{u ∈ S.image Fin.rev | u < t.rev} = #{s ∈ S | t < s} ∧
      #{u ∈ S.image Fin.rev | t.rev < u} = #{s ∈ S | s < t} := by
  have hlt : {s ∈ S | s < t}.image Fin.rev = {u ∈ S.image Fin.rev | t.rev < u} := by
    rw [filter_image]; exact congrArg (image Fin.rev) (filter_congr fun _ _ ↦ Fin.rev_lt_rev.symm)
  have hgt : {s ∈ S | t < s}.image Fin.rev = {u ∈ S.image Fin.rev | u < t.rev} := by
    rw [filter_image]; exact congrArg (image Fin.rev) (filter_congr fun _ _ ↦ Fin.rev_lt_rev.symm)
  exact ⟨image_erase Fin.rev_injective S t, hlt, hgt,
    by rw [← hgt, card_image_of_injective _ Fin.rev_injective],
    by rw [← hlt, card_image_of_injective _ Fin.rev_injective]⟩

private noncomputable def toOpCoh (x : Simplex R C n) :
    Coherences R (fun i : Fin (n + 1) ↦ op (x.obj i.rev)) :=
  fun i j S d hij hS hd ↦
    opSign #S • (x.coh j.rev i.rev (S.image Fin.rev) d (Fin.rev_le_rev.2 hij)
      (image_rev_subset_Ioo hS) (by rwa [card_image_of_injective _ Fin.rev_injective]) :
        DGHom R d (op (x.obj i.rev)) (op (x.obj j.rev)))

private theorem dgDifferential_toOpCoh (x : Simplex R C n) (i j : Fin (n + 1))
    (S : Finset (Fin (n + 1))) (d : ℤ) (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    dgDifferential R d (toOpCoh x i j S d hij hS hd) =
      boundary R (toOpCoh x) i j S d hij hS hd := by
  dsimp only [toOpCoh]
  rw [map_zsmul_unit, dgDifferential_op, x.dgDifferential_coh, boundary_def, boundary_def, smul_sum]
  symm
  refine sum_bij (fun t _ ↦ ⟨t.1.rev, mem_image_of_mem _ t.2⟩) (fun _ _ ↦ mem_attach _ _)
    (fun a _ b _ h ↦ Subtype.ext (Fin.rev_injective (congrArg Subtype.val h)))
    (fun u _ ↦ let ⟨t, ht, htu⟩ := mem_image.1 u.2; ⟨⟨t, ht⟩, mem_attach _ _, Subtype.ext htu⟩)
    fun ⟨t, ht⟩ _ ↦ ?_
  dsimp only [toOpCoh]
  obtain ⟨herase, hlt, hgt, hclt, hcgt⟩ := rev_filter_sets (S := S) t
  rw [dgComp_op R, units_smul_dgComp, dgComp_units_smul]
  simp only [smul_sub, smul_smul]
  refine congrArg₂ (· - ·)
    (congrArg₂ (· • ·) (rev_face_sign_rearranged ht) (Coherences.congr x.coh herase))
    (congrArg₂ (· • ·) ?_ (Coherences.dgComp_congr x.coh hgt hlt))
  rw [hclt, hcgt]; exact rev_koszul_sign_toOp ht

/-- Map an `n`-simplex of `dgNerve R C` to an `n`-simplex of `dgNerve R Cᵒᵖ` by reversing vertex
order via `Fin.rev` and twisting each coherence indexed by `S` by `opSign #S`. -/
noncomputable def toOp (x : Simplex R C n) : Simplex R Cᵒᵖ n where
  obj i := op (x.obj i.rev)
  coh := toOpCoh x
  coh_self i := by
    dsimp only [toOpCoh]
    rw [show opSign #(∅ : Finset (Fin (n + 1))) = 1 from rfl, one_smul, dgId_op]
    exact (Coherences.congr x.coh (image_empty _)).trans (x.coh_self i.rev)
  dgDifferential_coh := dgDifferential_toOpCoh x

/-- The `i`-th vertex of `Simplex.toOp x` is `op (x.obj i.rev)`. -/
@[simp, grind =]
theorem toOp_obj (x : Simplex R C n) (i : Fin (n + 1)) : (toOp x).obj i = op (x.obj i.rev) := by
  rfl

/-- Coherence formula for `Simplex.toOp x` up to heterogeneous equality: the coherence indexed by
`S` is the reversed coherence of `x` indexed by `S.image Fin.rev`, twisted by `opSign #S`. -/
theorem toOp_coh_heq (x : Simplex R C n) (i j : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ)
    (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    (toOp x).coh i j S d hij hS hd ≍
      opSign #S • (x.coh j.rev i.rev (S.image Fin.rev) d (Fin.rev_le_rev.2 hij)
        (image_rev_subset_Ioo hS) (by rwa [card_image_of_injective _ Fin.rev_injective]) :
          DGHom R d (op (x.obj i.rev)) (op (x.obj j.rev))) := HEq.rfl

/-- `DGNerve.Simplex.toOp` sends `TauCeti.DGNerve.Simplex.vertex X` to
`TauCeti.DGNerve.Simplex.vertex (op X)`. -/
@[simp, grind =] theorem toOp_vertex (X : C) :
    toOp (TauCeti.DGNerve.Simplex.vertex (R := R) X) =
      TauCeti.DGNerve.Simplex.vertex (op X) :=
  TauCeti.DGNerve.Simplex.ext_zero rfl

private noncomputable def fromOpCoh (y : Simplex R Cᵒᵖ n) :
    Coherences R (fun i : Fin (n + 1) ↦ (y.obj i.rev).unop) :=
  fun i j S d hij hS hd ↦
    opSign #S • (y.coh j.rev i.rev (S.image Fin.rev) d (Fin.rev_le_rev.2 hij)
      (image_rev_subset_Ioo hS) (by rwa [card_image_of_injective _ Fin.rev_injective]) :
        DGHom R d (y.obj i.rev).unop (y.obj j.rev).unop)

private theorem dgDifferential_fromOpCoh (y : Simplex R Cᵒᵖ n) (i j : Fin (n + 1))
    (S : Finset (Fin (n + 1))) (d : ℤ) (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    dgDifferential R d (fromOpCoh y i j S d hij hS hd) =
      boundary R (fromOpCoh y) i j S d hij hS hd := by
  dsimp only [fromOpCoh]
  rw [map_zsmul_unit]
  have hd_eq := y.dgDifferential_coh j.rev i.rev (S.image Fin.rev) d (Fin.rev_le_rev.2 hij)
    (image_rev_subset_Ioo hS) (by rwa [card_image_of_injective _ Fin.rev_injective])
  rw [dgDifferential_op] at hd_eq
  change opSign #S • dgDifferential (R := R) (C := C) d _ = _
  rw [hd_eq, boundary_def, boundary_def, smul_sum]
  symm
  refine sum_bij (fun t _ ↦ ⟨t.1.rev, mem_image_of_mem _ t.2⟩) (fun _ _ ↦ mem_attach _ _)
    (fun a _ b _ h ↦ Subtype.ext (Fin.rev_injective (congrArg Subtype.val h)))
    (fun u _ ↦ let ⟨t, ht, htu⟩ := mem_image.1 u.2; ⟨⟨t, ht⟩, mem_attach _ _, Subtype.ext htu⟩)
    fun ⟨t, ht⟩ _ ↦ ?_
  dsimp only [fromOpCoh]
  obtain ⟨herase, hlt, hgt, hclt, hcgt⟩ := rev_filter_sets (S := S) t
  rw [units_smul_dgComp, dgComp_units_smul]
  have hdeg_rev : d + #(S.image Fin.rev) = 0 := by rwa [card_image_of_injective _ Fin.rev_injective]
  have hcongr_op := Coherences.dgComp_congr y.coh hgt.symm hlt.symm
    (hit := (mem_Ioo.1 (image_rev_subset_Ioo hS (mem_image_of_mem _ ht))).1.le)
    (htj := (mem_Ioo.1 (image_rev_subset_Ioo hS (mem_image_of_mem _ ht))).2.le)
    (hS₁ := filter_lt_subset_Ioo (image_rev_subset_Ioo hS))
    (hS₁' := image_rev_subset_Ioo (filter_gt_subset_Ioo hS))
    (hS₂ := filter_gt_subset_Ioo (image_rev_subset_Ioo hS))
    (hS₂' := image_rev_subset_Ioo (filter_lt_subset_Ioo hS)) (hp₁ := neg_add_cancel _)
    (hp₁' := by rw [card_image_of_injective _ Fin.rev_injective]; exact neg_add_cancel _)
    (hq₂ := neg_add_cancel _)
    (hq₂' := by rw [card_image_of_injective _ Fin.rev_injective]; exact neg_add_cancel _)
    (e := neg_card_filter_lt_add_neg_card_filter_gt (mem_image_of_mem _ ht) hdeg_rev)
    (e' := by have := neg_card_filter_lt_add_neg_card_filter_gt ht hd; omega)
  rw [hcongr_op,
    dgComp_op R (X := (y.obj j.rev).unop) (Y := (y.obj t.rev).unop) (Z := (y.obj i.rev).unop)]
  simp only [smul_sub, smul_smul]
  refine congrArg₂ (· - ·)
    (congrArg₂ (· • ·) (rev_face_sign_rearranged ht) (Coherences.congr y.coh herase))
    (congrArg₂ (· • ·) ?_ rfl)
  rw [hclt, hcgt]; exact rev_koszul_sign_fromOp ht

/-- Map an `n`-simplex of `dgNerve R Cᵒᵖ` to an `n`-simplex of `dgNerve R C` by unwrapping
reversed objects and twisting each reversed coherence indexed by `S` by `opSign #S`. -/
noncomputable def fromOp (y : Simplex R Cᵒᵖ n) : Simplex R C n where
  obj i := (y.obj i.rev).unop
  coh := fromOpCoh y
  coh_self i := by
    dsimp only [fromOpCoh]
    rw [show opSign #(∅ : Finset (Fin (n + 1))) = 1 from rfl, one_smul]
    exact (Coherences.congr y.coh (image_empty _)).trans
      ((y.coh_self i.rev).trans (dgId_op R (y.obj i.rev).unop))
  dgDifferential_coh := dgDifferential_fromOpCoh y

/-- The `i`-th vertex of `Simplex.fromOp y` is `(y.obj i.rev).unop`. -/
@[simp, grind =]
theorem fromOp_obj (y : Simplex R Cᵒᵖ n) (i : Fin (n + 1)) :
    (fromOp y).obj i = (y.obj i.rev).unop := by rfl

/-- Coherence formula for `Simplex.fromOp y` up to heterogeneous equality: the coherence indexed by
`S` is the reversed coherence of `y` indexed by `S.image Fin.rev`, twisted by `opSign #S`. -/
theorem fromOp_coh_heq (y : Simplex R Cᵒᵖ n) (i j : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ)
    (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    (fromOp y).coh i j S d hij hS hd ≍
      opSign #S • (y.coh j.rev i.rev (S.image Fin.rev) d (Fin.rev_le_rev.2 hij)
        (image_rev_subset_Ioo hS) (by rwa [card_image_of_injective _ Fin.rev_injective]) :
          DGHom R d (y.obj i.rev).unop (y.obj j.rev).unop) := HEq.rfl

/-- `DGNerve.Simplex.fromOp` sends `TauCeti.DGNerve.Simplex.vertex X` to
`TauCeti.DGNerve.Simplex.vertex X.unop`. -/
@[simp, grind =] theorem fromOp_vertex (X : Cᵒᵖ) :
    fromOp (TauCeti.DGNerve.Simplex.vertex (R := R) X) =
      TauCeti.DGNerve.Simplex.vertex X.unop :=
  TauCeti.DGNerve.Simplex.ext_zero rfl

/-- Applying `Simplex.fromOp` after `Simplex.toOp` recovers the original `n`-simplex. -/
@[simp, grind =] theorem fromOp_toOp (x : Simplex R C n) : fromOp (toOp x) = x := by
  refine TauCeti.DGNerve.Simplex.ext (funext fun i ↦ congrArg x.obj (Fin.rev_rev i))
    fun i j S d hij hS hd ↦ ?_
  change opSign #S • (opSign #(S.image Fin.rev) •
    (x.coh i.rev.rev j.rev.rev ((S.image Fin.rev).image Fin.rev) d _ _ _ :
      DGHom R d (x.obj i.rev.rev) (x.obj j.rev.rev))) ≍ x.coh i j S d hij hS hd
  rw [smul_smul, card_image_of_injective _ Fin.rev_injective, opSign_mul_self, one_smul]
  exact x.coh_heq (Fin.rev_rev i) (Fin.rev_rev j) (image_rev_image_rev S)

/-- Applying `Simplex.toOp` after `Simplex.fromOp` recovers the original `n`-simplex of `Cᵒᵖ`. -/
@[simp, grind =] theorem toOp_fromOp (y : Simplex R Cᵒᵖ n) : toOp (fromOp y) = y := by
  refine TauCeti.DGNerve.Simplex.ext (funext fun i ↦ congrArg y.obj (Fin.rev_rev i))
    fun i j S d hij hS hd ↦ ?_
  change opSign #S • (opSign #(S.image Fin.rev) •
    (y.coh i.rev.rev j.rev.rev ((S.image Fin.rev).image Fin.rev) d _ _ _ :
      DGHom R d (op (y.obj i.rev.rev).unop) (op (y.obj j.rev.rev).unop))) ≍ y.coh i j S d hij hS hd
  rw [smul_smul, card_image_of_injective _ Fin.rev_injective, opSign_mul_self, one_smul]
  exact y.coh_heq (Fin.rev_rev i) (Fin.rev_rev j) (image_rev_image_rev S)

/-- Bijection between `n`-simplices of `dgNerve R C` and `n`-simplices of `dgNerve R Cᵒᵖ` given by
Koszul-signed vertex reversal. -/
noncomputable def opEquiv : Simplex R C n ≃ Simplex R Cᵒᵖ n where
  toFun := toOp
  invFun := fromOp
  left_inv := fromOp_toOp
  right_inv := toOp_fromOp

/-- Definitional expansion of `Simplex.opEquiv`. -/
lemma opEquiv_def :
    (opEquiv : Simplex R C n ≃ Simplex R Cᵒᵖ n) = ⟨toOp, fromOp, fromOp_toOp, toOp_fromOp⟩ := by rfl

/-- Forward evaluation of `Simplex.opEquiv` is `Simplex.toOp`. -/
@[simp, grind =] lemma opEquiv_apply (x : Simplex R C n) : opEquiv x = toOp x := by rfl

/-- Inverse evaluation of `Simplex.opEquiv` is `Simplex.fromOp`. -/
@[simp, grind =]
lemma opEquiv_symm_apply (y : Simplex R Cᵒᵖ n) : opEquiv.symm y = fromOp y := by rfl

private def revConjOrderHom (α : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 1) →o Fin (n + 1) where
  toFun k := (α k.rev).rev
  monotone' _ _ h := Fin.rev_le_rev.2 (α.monotone (Fin.rev_le_rev.2 h))

private lemma revConjOrderHom_apply (α : Fin (m + 1) →o Fin (n + 1)) (k : Fin (m + 1)) :
    revConjOrderHom α k = (α k.rev).rev := rfl

private lemma revConjOrderHom_revConjOrderHom (α : Fin (m + 1) →o Fin (n + 1)) :
    revConjOrderHom (revConjOrderHom α) = α := by ext k; simp [revConjOrderHom_apply]

private theorem fromOp_map_orderHom (y : Simplex R Cᵒᵖ n) (α : Fin (m + 1) →o Fin (n + 1)) :
    fromOp (y.map α) = (fromOp y).map (revConjOrderHom α) := by
  have hrev : ∀ k : Fin (m + 1), (revConjOrderHom α k).rev = α k.rev := fun _ ↦ Fin.rev_rev _
  refine TauCeti.DGNerve.Simplex.ext
    (funext fun i ↦ congrArg (fun k ↦ (y.obj k).unop) (hrev i).symm)
    fun i j S d hij hS hd ↦ ?_
  have himg : (S.image (revConjOrderHom α)).image Fin.rev = (S.image Fin.rev).image α := by
    rw [image_image, image_image]; exact image_congr fun k _ ↦ hrev k
  have hcond : (#((S.image Fin.rev).image α) = #(S.image Fin.rev) ∧
      (S.image Fin.rev).image α ⊆ Ioo (α j.rev) (α i.rev)) ↔
      (#(S.image (revConjOrderHom α)) = #S ∧
        S.image (revConjOrderHom α) ⊆ Ioo (revConjOrderHom α i) (revConjOrderHom α j)) := by
    rw [← himg, card_image_of_injective _ Fin.rev_injective,
      card_image_of_injective _ Fin.rev_injective]
    refine and_congr_right fun _ ↦ ⟨fun hsub u hu ↦ ?_, fun hsub u hu ↦ ?_⟩
    · have hmem := mem_Ioo.1 (hsub (mem_image_of_mem Fin.rev hu))
      rw [← hrev j, ← hrev i, Fin.rev_lt_rev, Fin.rev_lt_rev] at hmem
      exact mem_Ioo.2 ⟨hmem.2, hmem.1⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
      rw [← hrev j, ← hrev i]
      exact mem_Ioo.2 ⟨Fin.rev_lt_rev.2 (mem_Ioo.1 (hsub hv)).2,
        Fin.rev_lt_rev.2 (mem_Ioo.1 (hsub hv)).1⟩
  change opSign #S • ((y.map α).coh j.rev i.rev (S.image Fin.rev) d _ _ _ :
      DGHom R d (y.obj (α i.rev)).unop (y.obj (α j.rev)).unop) ≍
    ((fromOp y).map (revConjOrderHom α)).coh i j S d hij hS hd
  rw [TauCeti.DGNerve.Simplex.map_coh, TauCeti.DGNerve.Simplex.map_coh]
  by_cases hc : #(S.image (revConjOrderHom α)) = #S ∧
      S.image (revConjOrderHom α) ⊆ Ioo (revConjOrderHom α i) (revConjOrderHom α j)
  · rw [TauCeti.DGNerve.Simplex.mapCoh_eq_coh _ _ (hcond.2 hc),
      TauCeti.DGNerve.Simplex.mapCoh_eq_coh _ _ hc]
    have hsmul : ∀ {A A' B B' : C} (_ : A = A') (_ : B = B') {s₁ s₂ : ℤˣ} (_ : s₁ = s₂)
        (u : DGHom R d A B) (v : DGHom R d A' B'), u ≍ v → s₁ • u ≍ s₂ • v := by
      rintro _ _ _ _ rfl rfl _ _ rfl u v huv; rw [eq_of_heq huv]
    exact hsmul (congrArg (fun k ↦ (y.obj k).unop) (hrev i).symm)
      (congrArg (fun k ↦ (y.obj k).unop) (hrev j).symm) (congrArg opSign hc.1).symm _ _
      (y.coh_heq (hrev j).symm (hrev i).symm himg.symm)
  · rw [TauCeti.DGNerve.Simplex.mapCoh_eq_zero _ _ (mt hcond.1 hc),
      TauCeti.DGNerve.Simplex.mapCoh_eq_zero _ _ hc]
    have h0 : ∀ {A A' B B' : C}, A = A' → B = B' →
        opSign #S • (0 : DGHom R d A B) ≍ (0 : DGHom R d A' B') := by
      rintro _ _ _ _ rfl rfl; exact heq_of_eq (smul_zero _)
    exact h0 (congrArg (fun k ↦ (y.obj k).unop) (hrev i).symm)
      (congrArg (fun k ↦ (y.obj k).unop) (hrev j).symm)

private theorem toOp_map_orderHom (x : Simplex R C n) (α : Fin (m + 1) →o Fin (n + 1)) :
    toOp (x.map α) = (toOp x).map (revConjOrderHom α) := by
  apply Function.LeftInverse.injective toOp_fromOp
  rw [fromOp_toOp, fromOp_map_orderHom, fromOp_toOp, revConjOrderHom_revConjOrderHom]

/-- `Simplex.fromOp` intertwines simplicial pullback along `f : ⦋m⦌ ⟶ ⦋n⦌` with pullback along the
reversed operator `SimplexCategory.rev.map f`. -/
theorem fromOp_map (y : Simplex R Cᵒᵖ n) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    fromOp (y.map f.toOrderHom) = (fromOp y).map (SimplexCategory.rev.map f).toOrderHom := by
  rw [fromOp_map_orderHom]; rfl

/-- `Simplex.toOp` intertwines simplicial pullback along `f : ⦋m⦌ ⟶ ⦋n⦌` with pullback along the
reversed operator `SimplexCategory.rev.map f`. -/
theorem toOp_map (x : Simplex R C n) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    toOp (x.map f.toOrderHom) = (toOp x).map (SimplexCategory.rev.map f).toOrderHom := by
  rw [toOp_map_orderHom]; rfl

end Op

end Simplex

/-! ### Opposite duality isomorphism for `dgNerve` -/

section OpIso

/-- **Opposite duality isomorphism for the differential graded nerve**: for every commutative ring
`R` and `R`-linear differential graded category `C`, `dgNerve R Cᵒᵖ` is naturally isomorphic to
`(dgNerve R C).op`. -/
noncomputable def opIso (R : Type v) [CommRing R] (C : Type u) [DGCategory R C] :
    dgNerve R Cᵒᵖ ≅ (dgNerve R C).op :=
  NatIso.ofComponents
    (fun Δ ↦ ((Simplex.opEquiv (R := R) (C := C) (n := Δ.unop.len)).symm.trans
      (dgNerve R C).opObjEquiv.symm).toIso)
    (fun {Δ₁ Δ₂} f ↦ by
      ext y
      induction Δ₁ using Opposite.rec with | op m
      induction Δ₂ using Opposite.rec with | op n
      induction m using SimplexCategory.rec with | _ m
      induction n using SimplexCategory.rec with | _ n
      obtain ⟨g, rfl⟩ : ∃ g : ⦋n⦌ ⟶ ⦋m⦌, g.op = f := ⟨f.unop, rfl⟩
      apply (dgNerve R C).opObjEquiv.injective
      change Simplex.fromOp ((dgNerve R Cᵒᵖ).map g.op y) =
        (dgNerve R C).opObjEquiv
          ((dgNerve R C).op.map g.op ((dgNerve R C).opObjEquiv.symm (Simplex.fromOp y)))
      rw [SSet.op_map, Quiver.Hom.unop_op, Equiv.apply_symm_apply, dgNerve_map_apply,
        dgNerve_map_apply]
      exact Simplex.fromOp_map y g)

section API

variable {R : Type v} [CommRing R] {C D : Type u} [DGCategory R C] [DGCategory R D]

/-- Componentwise evaluation of `(opIso R C).hom` at `Δ` applies `Simplex.fromOp` followed by
`SSet.opObjEquiv.symm`. -/
@[simp, grind =] theorem opIso_hom_app {Δ : SimplexCategoryᵒᵖ} (y : (dgNerve R Cᵒᵖ).obj Δ) :
    (opIso R C).hom.app Δ y =
      ((dgNerve R C).opObjEquiv (n := Δ)).symm
        (Simplex.fromOp (y : Simplex R Cᵒᵖ Δ.unop.len) : (dgNerve R C).obj Δ) := by rfl

/-- Componentwise evaluation of `(opIso R C).inv` at `Δ` applies `SSet.opObjEquiv` followed by
`Simplex.toOp`. -/
@[simp, grind =] theorem opIso_inv_app {Δ : SimplexCategoryᵒᵖ} (x : (dgNerve R C).op.obj Δ) :
    (opIso R C).inv.app Δ x =
      (Simplex.toOp (((dgNerve R C).opObjEquiv (n := Δ) x : (dgNerve R C).obj Δ) :
        Simplex R C Δ.unop.len) : (dgNerve R Cᵒᵖ).obj Δ) := by rfl

/-- Naturality of `DGNerve.opIso` with respect to an `R`-linear differential graded functor
`F : C ⥤ D`: `F.op.mapDGNerve` corresponds under `opIso` to `SSet.opFunctor.map F.mapDGNerve`. -/
@[reassoc (attr := simp)] theorem mapDGNerve_op_comp_opIso_hom
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.op.mapDGNerve ≫ (opIso R D).hom =
      (opIso R C).hom ≫ SSet.opFunctor.map F.mapDGNerve := by
  ext ⟨n⟩ y
  induction n using SimplexCategory.rec with | _ n
  apply (dgNerve R D).opObjEquiv.injective
  simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    SSet.opFunctor_map, opIso_hom_app, EnrichedFunctor.mapDGNerve_app]
  let y' : Simplex R Cᵒᵖ n := y
  change Simplex.fromOp (F.op.mapDGNerveSimplex y') = F.mapDGNerveSimplex (Simplex.fromOp y')
  refine TauCeti.DGNerve.Simplex.ext rfl fun i j S d hij hS hd ↦ heq_of_eq ?_
  change opSign #S • (F.op.dgMap d (y'.coh j.rev i.rev (S.image Fin.rev) d _ _ _) :
      DGHom R d (F.obj (y'.obj i.rev).unop) (F.obj (y'.obj j.rev).unop)) =
    F.dgMap d (opSign #S • (y'.coh j.rev i.rev (S.image Fin.rev) d _ _ _ :
      DGHom R d (y'.obj i.rev).unop (y'.obj j.rev).unop))
  rw [map_zsmul_unit]
  exact congrArg (opSign #S • ·) (F.op_dgMap d _)

/-- Inverse naturality of `DGNerve.opIso` with respect to an `R`-linear differential graded functor
`F : C ⥤ D`. -/
@[reassoc (attr := simp)] theorem opIso_inv_comp_mapDGNerve_op
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    (opIso R C).inv ≫ F.op.mapDGNerve =
      SSet.opFunctor.map F.mapDGNerve ≫ (opIso R D).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, mapDGNerve_op_comp_opIso_hom]

variable (R C) in
/-- Compatibility of `DGNerve.opIso` with the ordinary nerve comparison `TauCeti.dgNerve.fromNerve`,
`forgetEnrichmentOppositeEquivalence`, and `CategoryTheory.nerve.opIso`. -/
@[reassoc (attr := simp)] theorem fromNerve_comp_opIso_hom :
    dgNerve.fromNerve R Cᵒᵖ ≫ (opIso R C).hom =
      nerveMap
        (forgetEnrichmentOppositeEquivalence (CochainComplex (ModuleCat.{v} R) ℤ) C).functor ≫
        (nerve.opIso (ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) C)).hom ≫
          SSet.opFunctor.map (dgNerve.fromNerve R C) := by
  ext ⟨m⟩ G
  induction m using SimplexCategory.rec with | _ m
  apply (dgNerve R C).opObjEquiv.injective
  simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    SSet.opFunctor_map, dgNerve.fromNerve_app_apply, nerveMap_app]
  let E := (forgetEnrichmentOppositeEquivalence (CochainComplex (ModuleCat.{v} R) ℤ) C).functor
  let G' : ComposableArrows (ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) Cᵒᵖ) m := G
  let H := (E.mapComposableArrows m).obj G'
  have hH : (nerve (ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) C)).opObjEquiv
      ((nerve.opIso (ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) C)).hom.app (op ⦋m⦌) H) =
      ((ComposableArrows.opEquivalence _ m).inverse.obj H).unop :=
    CategoryTheory.Functor.ext (fun i ↦ nerve.opIso_hom_app_obj _ H i) (fun _ _ f ↦ by
      rw [Subsingleton.elim f (homOfLE (leOfHom f)), nerve.opIso_hom_app_map _ H (leOfHom f)]; rfl)
  refine (?_ : Simplex.fromOp (TauCeti.DGNerve.Simplex.ofComposableArrows G') =
      TauCeti.DGNerve.Simplex.ofComposableArrows
        (((ComposableArrows.opEquivalence _ m).inverse.obj H).unop)).trans
    (congrArg (fun K ↦
      (TauCeti.DGNerve.Simplex.ofComposableArrows (n := m) K : (dgNerve R C) _⦋m⦌)) hH.symm)
  refine TauCeti.DGNerve.Simplex.ext rfl fun i j S d hij hS hd ↦ heq_of_eq ?_
  change opSign #S • ((TauCeti.DGNerve.Simplex.ofComposableArrows G').coh j.rev i.rev
      (S.image Fin.rev) d _ _ _ :
      DGHom R d ((ForgetEnrichment.to _ (G'.obj i.rev)).unop)
        ((ForgetEnrichment.to _ (G'.obj j.rev)).unop)) =
    (TauCeti.DGNerve.Simplex.ofComposableArrows
      (((ComposableArrows.opEquivalence _ m).inverse.obj H).unop)).coh i j S d hij hS hd
  by_cases hS₀ : S = ∅
  · subst hS₀; obtain rfl : d = 0 := by simpa using hd
    rw [show opSign #(∅ : Finset (Fin (m + 1))) = 1 from rfl, one_smul,
      Coherences.congr (TauCeti.DGNerve.Simplex.ofComposableArrows G').coh (image_empty _)
        (hS' := empty_subset _) (hd' := by simp),
      TauCeti.DGNerve.Simplex.ofComposableArrows_coh_empty,
      Coherences.congr (TauCeti.DGNerve.Simplex.ofComposableArrows
        (((ComposableArrows.opEquivalence _ m).inverse.obj H).unop)).coh rfl
        (hS' := empty_subset _) (hd' := by simp),
      TauCeti.DGNerve.Simplex.ofComposableArrows_coh_empty]
    exact (dgClosedHom_def (C := Cᵒᵖ) R (G'.map (Fin.rev_le_rev.2 hij).hom)).trans
      (dgClosedHom_def (C := C) R
        ((((ComposableArrows.opEquivalence _ m).inverse.obj H).unop).map hij.hom)).symm
  · rw [TauCeti.DGNerve.Simplex.ofComposableArrows_coh_of_ne_empty G' (by rwa [Ne, image_eq_empty]),
      TauCeti.DGNerve.Simplex.ofComposableArrows_coh_of_ne_empty _ hS₀]
    exact smul_zero (opSign #S)

/-- On `0`-simplices in normal form, `(opIso R C).hom` sends `TauCeti.DGNerve.Simplex.vertex X`
without sign to `TauCeti.DGNerve.Simplex.vertex X.unop` across `SSet.opObjEquiv`. -/
@[simp, grind =] theorem opIso_hom_app_vertex (X : Cᵒᵖ) :
    (opIso R C).hom.app (op ⦋0⦌) (TauCeti.DGNerve.Simplex.vertex X : Simplex R Cᵒᵖ 0) =
      ((dgNerve R C).opObjEquiv (n := op ⦋0⦌)).symm
        (TauCeti.DGNerve.Simplex.vertex X.unop : Simplex R C 0) :=
  (opIso_hom_app (R := R) (C := C) (Δ := op ⦋0⦌) (TauCeti.DGNerve.Simplex.vertex X)).trans
    (congrArg ((dgNerve R C).opObjEquiv (n := op ⦋0⦌)).symm (Simplex.fromOp_vertex X))

/-- On vertices, `(opIso R C).hom` identifies `(dgNerveEquiv R Cᵒᵖ).symm X` with
`(dgNerveEquiv R C).symm X.unop` across `SSet.opObjEquiv`. -/
@[grind =] theorem opIso_hom_app_dgNerveEquiv_symm (X : Cᵒᵖ) :
    (opIso R C).hom.app (op ⦋0⦌) ((dgNerveEquiv R Cᵒᵖ).symm X) =
      (dgNerve R C).opObjEquiv.symm ((dgNerveEquiv R C).symm X.unop) := by
  simp only [dgNerveEquiv_symm_apply, opIso_hom_app_vertex]

/-- Inverse vertex action of `(opIso R C).inv` on `(dgNerveEquiv R C).symm X`. -/
@[grind =] theorem opIso_inv_app_opObjEquiv_symm_dgNerveEquiv_symm (X : C) :
    (opIso R C).inv.app (op ⦋0⦌) ((dgNerve R C).opObjEquiv.symm ((dgNerveEquiv R C).symm X)) =
      (dgNerveEquiv R Cᵒᵖ).symm (op X) := by
  rw [opIso_inv_app, Equiv.apply_symm_apply, dgNerveEquiv_symm_apply, dgNerveEquiv_symm_apply]
  exact Simplex.toOp_vertex X

/-- Identifying a `0`-simplex `v` of `dgNerve R Cᵒᵖ` via `(opIso R C).hom` and `SSet.opObjEquiv`
recovers the unwrapped object `(dgNerveEquiv R Cᵒᵖ v).unop` in `C`. -/
@[grind =] theorem dgNerveEquiv_opObjEquiv_opIso_hom_app (v : (dgNerve R Cᵒᵖ) _⦋0⦌) :
    dgNerveEquiv R C ((dgNerve R C).opObjEquiv ((opIso R C).hom.app (op ⦋0⦌) v)) =
      (dgNerveEquiv R Cᵒᵖ v).unop := by
  obtain ⟨X, rfl⟩ := (dgNerveEquiv R Cᵒᵖ).symm.surjective v
  simp only [opIso_hom_app_dgNerveEquiv_symm, Equiv.apply_symm_apply]

/-- Identifying a `0`-simplex `v` of `(dgNerve R C).op` via `(opIso R C).inv` recovers the opposite
object `op (dgNerveEquiv R C ((dgNerve R C).opObjEquiv v))` in `Cᵒᵖ`. -/
@[grind =] theorem dgNerveEquiv_opIso_inv_app (v : (dgNerve R C).op _⦋0⦌) :
    dgNerveEquiv R Cᵒᵖ ((opIso R C).inv.app (op ⦋0⦌) v) =
      op (dgNerveEquiv R C ((dgNerve R C).opObjEquiv v)) := by
  obtain ⟨u, rfl⟩ := (dgNerve R C).opObjEquiv.symm.surjective v
  obtain ⟨X, rfl⟩ := (dgNerveEquiv R C).symm.surjective u
  simp only [opIso_inv_app_opObjEquiv_symm_dgNerveEquiv_symm, Equiv.apply_symm_apply]

/-- Degree-zero cocycles in `Cᵒᵖ` from `op X` to `op Y` coincide with degree-zero cocycles in `C`
from `Y` to `X`. -/
@[scoped grind =] theorem mem_dgCycles_op_iff {X Y : C} {f : DGHom R 0 Y X} :
    (f : DGHom R 0 (op X) (op Y)) ∈ dgCycles R (op X) (op Y) ↔ f ∈ dgCycles R Y X := by
  rw [mem_dgCycles, mem_dgCycles, dgDifferential_op]

/-- Equivalence between `0`-cocycles in `C` from `Y` to `X` and `0`-cocycles in `Cᵒᵖ` from `op X`
to `op Y`. -/
def dgCyclesOpEquiv (X Y : C) : dgCycles R Y X ≃ dgCycles R (op X) (op Y) where
  toFun f := ⟨f.1, mem_dgCycles_op_iff.2 f.2⟩
  invFun g := ⟨g.1, mem_dgCycles_op_iff.1 g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `dgCyclesOpEquiv`. -/
lemma dgCyclesOpEquiv_def (X Y : C) :
    dgCyclesOpEquiv (R := R) X Y =
      ⟨fun f ↦ ⟨f.1, mem_dgCycles_op_iff.2 f.2⟩, fun g ↦ ⟨g.1, mem_dgCycles_op_iff.1 g.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- The underlying degree-`0` morphism of `dgCyclesOpEquiv X Y f` equals `f.1`. -/
@[simp, grind =] lemma dgCyclesOpEquiv_coe {X Y : C} (f : dgCycles R Y X) :
    ((dgCyclesOpEquiv (R := R) X Y f).1 : DGHom R 0 Y X) = f.1 := by rfl

/-- Inverse evaluation of `dgCyclesOpEquiv X Y` unwraps a `0`-cocycle in `Cᵒᵖ` to the same
underlying morphism viewed as a `0`-cocycle in `C`. -/
@[simp, grind =] lemma dgCyclesOpEquiv_symm_coe {X Y : C} (g : dgCycles R (op X) (op Y)) :
    (dgCyclesOpEquiv (R := R) X Y).symm g = ⟨g.1, mem_dgCycles_op_iff.1 g.2⟩ := by rfl

/-- `DGNerve.Simplex.fromOp` sends `TauCeti.DGNerve.Simplex.edge (dgCyclesOpEquiv X Y f)` without
sign to `TauCeti.DGNerve.Simplex.edge f`. -/
@[simp, grind =] theorem fromOp_edge_dgCyclesOpEquiv {X Y : C} (f : dgCycles R Y X) :
    Simplex.fromOp (TauCeti.DGNerve.Simplex.edge (dgCyclesOpEquiv X Y f)) =
      TauCeti.DGNerve.Simplex.edge f := by
  let fop : dgCycles R (op X) (op Y) := dgCyclesOpEquiv X Y f
  have hobj : (Simplex.fromOp (TauCeti.DGNerve.Simplex.edge fop)).obj =
      (TauCeti.DGNerve.Simplex.edge f).obj := by
    funext (i : Fin 2); fin_cases i <;> rfl
  refine TauCeti.DGNerve.Simplex.ext hobj fun (i j : Fin 2) S d hij hS hd ↦ ?_
  obtain rfl := Fin.eq_empty_of_subset_Ioo_of_le_two (by decide) hS
  obtain rfl : d = 0 := by simpa using hd
  fin_cases i <;> fin_cases j
  · rw [(Simplex.fromOp _).coh_self, (TauCeti.DGNerve.Simplex.edge f).coh_self]; rfl
  · refine heq_of_eq ?_
    change opSign #(∅ : Finset (Fin 2)) •
        ((TauCeti.DGNerve.Simplex.edge fop).coh (1 : Fin 2).rev (0 : Fin 2).rev
          ((∅ : Finset (Fin 2)).image Fin.rev) 0 (by decide) (by decide) (by simp) :
            DGHom R 0 Y X) =
      (TauCeti.DGNerve.Simplex.edge f).coh 0 1 ∅ 0 (by decide) (empty_subset _) (by simp)
    rw [show opSign #(∅ : Finset (Fin 2)) = 1 from rfl, one_smul,
      TauCeti.DGNerve.Simplex.edge_coh_zero_one]
    exact (Coherences.congr (TauCeti.DGNerve.Simplex.edge fop).coh (image_empty _)).trans
      (TauCeti.DGNerve.Simplex.edge_coh_zero_one fop)
  · exact absurd hij (by decide)
  · rw [(Simplex.fromOp _).coh_self, (TauCeti.DGNerve.Simplex.edge f).coh_self]; rfl

/-- `DGNerve.Simplex.toOp` sends `TauCeti.DGNerve.Simplex.edge f` without sign to
`TauCeti.DGNerve.Simplex.edge (dgCyclesOpEquiv X Y f)`. -/
@[simp, grind =] theorem toOp_edge {X Y : C} (f : dgCycles R Y X) :
    Simplex.toOp (TauCeti.DGNerve.Simplex.edge f) =
      TauCeti.DGNerve.Simplex.edge (dgCyclesOpEquiv X Y f) := by
  rw [← fromOp_edge_dgCyclesOpEquiv f, Simplex.toOp_fromOp]

/-- On `1`-simplices in normal form, `(opIso R C).hom` sends
`TauCeti.DGNerve.Simplex.edge (dgCyclesOpEquiv X Y f)` without sign to
`TauCeti.DGNerve.Simplex.edge f` across `SSet.opObjEquiv`. -/
@[simp, grind =] theorem opIso_hom_app_edge {X Y : C} (f : dgCycles R Y X) :
    (opIso R C).hom.app (op ⦋1⦌)
        (TauCeti.DGNerve.Simplex.edge (dgCyclesOpEquiv X Y f) : Simplex R Cᵒᵖ 1) =
      ((dgNerve R C).opObjEquiv (n := op ⦋1⦌)).symm
        (TauCeti.DGNerve.Simplex.edge f : Simplex R C 1) :=
  (opIso_hom_app (R := R) (C := C) (Δ := op ⦋1⦌)
    (TauCeti.DGNerve.Simplex.edge (dgCyclesOpEquiv X Y f))).trans
      (congrArg ((dgNerve R C).opObjEquiv (n := op ⦋1⦌)).symm (fromOp_edge_dgCyclesOpEquiv f))

/-- On `1`-simplices, `(opIso R C).hom` maps the edge of an opposite `0`-cocycle
`dgCyclesOpEquiv X Y f` without sign to `SSet.Edge.opEquiv (dgNerve.edgeMk R C f)` in
`(dgNerve R C).op`. -/
@[grind =] theorem opIso_hom_app_edgeMk_edge {X Y : C} (f : dgCycles R Y X) :
    (opIso R C).hom.app (op ⦋1⦌) (dgNerve.edgeMk R Cᵒᵖ (dgCyclesOpEquiv X Y f)).edge =
      (SSet.Edge.opEquiv (dgNerve.edgeMk R C f)).edge := by
  simp only [dgNerve.edgeMk_edge, SSet.Edge.opEquiv_edge, opIso_hom_app_edge]

/-- Inverse action of `(opIso R C).inv` on `SSet.Edge.opEquiv (dgNerve.edgeMk R C f)`. -/
@[grind =] theorem opIso_inv_app_opEquiv_edgeMk_edge {X Y : C} (f : dgCycles R Y X) :
    (opIso R C).inv.app (op ⦋1⦌) (SSet.Edge.opEquiv (dgNerve.edgeMk R C f)).edge =
      (dgNerve.edgeMk R Cᵒᵖ (dgCyclesOpEquiv X Y f)).edge := by
  rw [← opIso_hom_app_edgeMk_edge f, Iso.hom_inv_id_app_apply]

/-- Equivalence between edges in `dgNerve R Cᵒᵖ` from `op X` to `op Y` and edges in
`(dgNerve R C).op` from `X` to `Y`, induced by `DGNerve.opIso`. -/
noncomputable def opEdgeEquiv {X Y : C} :
    (dgNerve R Cᵒᵖ).Edge ((dgNerveEquiv R Cᵒᵖ).symm (op X)) ((dgNerveEquiv R Cᵒᵖ).symm (op Y)) ≃
      (dgNerve R C).op.Edge
        ((dgNerve R C).opObjEquiv.symm ((dgNerveEquiv R C).symm X))
        ((dgNerve R C).opObjEquiv.symm ((dgNerveEquiv R C).symm Y)) where
  toFun e := SSet.Edge.mk ((opIso R C).hom.app (op ⦋1⦌) e.edge)
    (by rw [← SSet.δ_naturality_apply, e.src_eq]; exact opIso_hom_app_dgNerveEquiv_symm (op X))
    (by rw [← SSet.δ_naturality_apply, e.tgt_eq]; exact opIso_hom_app_dgNerveEquiv_symm (op Y))
  invFun e := SSet.Edge.mk ((opIso R C).inv.app (op ⦋1⦌) e.edge)
    (by rw [← SSet.δ_naturality_apply, e.src_eq]
        exact opIso_inv_app_opObjEquiv_symm_dgNerveEquiv_symm X)
    (by rw [← SSet.δ_naturality_apply, e.tgt_eq]
        exact opIso_inv_app_opObjEquiv_symm_dgNerveEquiv_symm Y)
  left_inv e := SSet.Edge.ext (Iso.hom_inv_id_app_apply (opIso R C) (op ⦋1⦌) e.edge)
  right_inv e := SSet.Edge.ext (Iso.inv_hom_id_app_apply (opIso R C) (op ⦋1⦌) e.edge)

/-- The underlying `1`-simplex of `opEdgeEquiv e` is `(opIso R C).hom.app (op ⦋1⦌) e.edge`. -/
@[simp, grind =] lemma opEdgeEquiv_edge {X Y : C}
    (e : (dgNerve R Cᵒᵖ).Edge ((dgNerveEquiv R Cᵒᵖ).symm (op X))
      ((dgNerveEquiv R Cᵒᵖ).symm (op Y))) :
    (opEdgeEquiv e).edge = (opIso R C).hom.app (op ⦋1⦌) e.edge := by rfl

/-- The underlying `1`-simplex of `opEdgeEquiv.symm e` is `(opIso R C).inv.app (op ⦋1⦌) e.edge`. -/
@[simp, grind =] lemma opEdgeEquiv_symm_edge {X Y : C}
    (e : (dgNerve R C).op.Edge
      ((dgNerve R C).opObjEquiv.symm ((dgNerveEquiv R C).symm X))
      ((dgNerve R C).opObjEquiv.symm ((dgNerveEquiv R C).symm Y))) :
    (opEdgeEquiv.symm e).edge = (opIso R C).inv.app (op ⦋1⦌) e.edge := by rfl

/-- `opEdgeEquiv` maps the opposite edge `dgNerve.edgeMk R Cᵒᵖ (dgCyclesOpEquiv X Y f)` to the
reversed edge `SSet.Edge.opEquiv (dgNerve.edgeMk R C f)`. -/
@[simp, grind =] theorem opEdgeEquiv_edgeMk {X Y : C} (f : dgCycles R Y X) :
    opEdgeEquiv (dgNerve.edgeMk R Cᵒᵖ (dgCyclesOpEquiv X Y f)) =
      SSet.Edge.opEquiv (dgNerve.edgeMk R C f) :=
  SSet.Edge.ext (opIso_hom_app_edgeMk_edge f)

/-- `opEdgeEquiv.symm` maps the reversed edge `SSet.Edge.opEquiv (dgNerve.edgeMk R C f)` back to
the opposite edge `dgNerve.edgeMk R Cᵒᵖ (dgCyclesOpEquiv X Y f)`. -/
@[simp, grind =] theorem opEdgeEquiv_symm_opEquiv_edgeMk {X Y : C} (f : dgCycles R Y X) :
    opEdgeEquiv.symm (SSet.Edge.opEquiv (dgNerve.edgeMk R C f)) =
      dgNerve.edgeMk R Cᵒᵖ (dgCyclesOpEquiv X Y f) :=
  SSet.Edge.ext (opIso_inv_app_opEquiv_edgeMk_edge f)

end API

end OpIso

/-! ### Sharp initial-vertex criterion and six-way zero-object rigidity -/

section InitialAndZero

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]

/-- **Sharp initial-vertex characterization for the differential graded nerve**: the vertex at `X`
is initial in `dgNerve R C` if and only if for every object `Y : C` and every integer `d ≤ 0`, the
outgoing Hom complex `dgHomComplex R X Y` is exact in degree `d`. -/
theorem isInitialVertex_iff (X : C) :
    (dgNerve R C).IsInitialVertex ((dgNerveEquiv R C).symm X) ↔
      ∀ (Y : C) (d : ℤ), d ≤ 0 → (dgHomComplex R X Y).ExactAt d := by
  have h := SSet.isTerminalVertex_iff_of_iso (opIso R C) ((dgNerveEquiv R Cᵒᵖ).symm (op X))
  rw [opIso_hom_app_dgNerveEquiv_symm, ← SSet.isInitialVertex_iff_isTerminalVertex_op] at h
  rw [h, dgNerve.isTerminalVertex_iff]
  exact ⟨fun hop Y d hd ↦ hop (op Y) d hd, fun hout Y d hd ↦ hout Y.unop d hd⟩

private lemma dgId_mem_dgBoundaries_of_exactAt_zero {X : C}
    (hex0 : (dgHomComplex R X X).ExactAt 0) : dgId R X ∈ dgBoundaries R X X := by
  have hmem : ∀ z : DGHom R 0 X X,
      dgDifferential R 0 z = 0 → ∃ g : DGHom R (-1) X X, dgDifferential R (-1) g = z := by
    simpa using (exactAt_iff_forall_exists_dgDifferential_eq (p := -1) R).1 (by simpa using hex0)
  exact (mem_dgBoundaries R).2 (hmem (dgId R X) (dgDifferential_dgId R X))

/-- An object `X` has coboundary identity (`dgId R X ∈ dgBoundaries R X X`) if and only if both
outgoing and incoming Hom complexes `dgHomComplex R X Y` and `dgHomComplex R Y X` are exact in
*every* integer degree `d : ℤ` for all objects `Y : C`. -/
theorem mem_dgBoundaries_dgId_iff_forall_exactAt (X : C) :
    dgId R X ∈ dgBoundaries R X X ↔
      ∀ (Y : C) (d : ℤ), (dgHomComplex R X Y).ExactAt d ∧ (dgHomComplex R Y X).ExactAt d := by
  refine ⟨fun hmem Y d ↦ ?_, fun hexact ↦ dgId_mem_dgBoundaries_of_exactAt_zero (hexact X 0).1⟩
  obtain ⟨h, hh⟩ := (mem_dgBoundaries R).1 hmem
  obtain ⟨p, rfl⟩ : ∃ p : ℤ, d = p + 1 := ⟨d - 1, by omega⟩
  refine ⟨(exactAt_iff_forall_exists_dgDifferential_eq (X := X) (Y := Y) (p := p) R).2 fun u hu ↦
    ⟨dgComp R h u (by omega : -1 + (p + 1) = p), ?_⟩,
    (exactAt_iff_forall_exists_dgDifferential_eq (X := Y) (Y := X) (p := p) R).2 fun v hv ↦
    ⟨(p + 1).negOnePow • dgComp R v h (by omega : p + 1 + -1 = p), ?_⟩⟩
  · change ((dgHomComplex R X Y).d p (p + 1)).hom (dgComp R h u _) = u
    have hdu : ((dgHomComplex R X Y).d (p + 1) (p + 1 + 1)).hom u = 0 := hu
    rw [dgHomComplex_d_dgComp R rfl rfl rfl h u (by omega), hh, hdu, dgComp_zero, smul_zero,
      add_zero, dgId_dgComp_eq_castDeg, castDeg_self]
  · change ((dgHomComplex R Y X).d p (p + 1)).hom ((p + 1).negOnePow • dgComp R v h _) = v
    have hdv : ((dgHomComplex R Y X).d (p + 1) (p + 1 + 1)).hom v = 0 := hv
    rw [map_zsmul_unit, dgHomComplex_d_dgComp R rfl rfl rfl v h (by omega), hdv, zero_dgComp,
      zero_add, hh, smul_smul, Int.units_mul_self, one_smul, dgComp_dgId_eq_castDeg, castDeg_self]

/-- The vertex at `X` is initial in `dgNerve R C` if and only if `dgId R X` is a coboundary. -/
theorem isInitialVertex_iff_mem_dgBoundaries_dgId (X : C) :
    (dgNerve R C).IsInitialVertex ((dgNerveEquiv R C).symm X) ↔ dgId R X ∈ dgBoundaries R X X :=
  ⟨fun h ↦ dgId_mem_dgBoundaries_of_exactAt_zero ((isInitialVertex_iff X).1 h X 0 le_rfl),
    fun h ↦ (isInitialVertex_iff X).2 fun Y d _ ↦
      ((mem_dgBoundaries_dgId_iff_forall_exactAt X).1 h Y d).1⟩

/-- The vertex at `X` is terminal in `dgNerve R C` if and only if `dgId R X` is a coboundary. -/
theorem isTerminalVertex_iff_mem_dgBoundaries_dgId (X : C) :
    (dgNerve R C).IsTerminalVertex ((dgNerveEquiv R C).symm X) ↔ dgId R X ∈ dgBoundaries R X X :=
  ⟨fun h ↦ dgId_mem_dgBoundaries_of_exactAt_zero ((dgNerve.isTerminalVertex_iff X).1 h X 0 le_rfl),
    fun h ↦ (dgNerve.isTerminalVertex_iff X).2 fun Y d _ ↦
      ((mem_dgBoundaries_dgId_iff_forall_exactAt X).1 h Y d).2⟩

/-- In `dgNerve R C`, initiality and terminality of a vertex coincide. -/
theorem isInitialVertex_iff_isTerminalVertex (X : C) :
    (dgNerve R C).IsInitialVertex ((dgNerveEquiv R C).symm X) ↔
      (dgNerve R C).IsTerminalVertex ((dgNerveEquiv R C).symm X) :=
  (isInitialVertex_iff_mem_dgBoundaries_dgId X).trans
    (isTerminalVertex_iff_mem_dgBoundaries_dgId X).symm

/-- **Six-way zero-object and contractibility rigidity** for an object `X` of a differential graded
category `C` over `R`:
1. `(dgNerveEquiv R C).symm X` is an initial vertex of `dgNerve R C`;
2. `(dgNerveEquiv R C).symm X` is a terminal vertex of `dgNerve R C`;
3. `(dgNerveEquiv R C).symm X` is both initial and terminal in `dgNerve R C`;
4. `DGHomotopyCategory.of R X` is a zero object of `H⁰(C)`;
5. `dgId R X` is a degree-zero coboundary (`dh = id_X` for some `h` of degree `-1`);
6. for every object `Y : C` and every integer `d : ℤ`, both `dgHomComplex R X Y` and
   `dgHomComplex R Y X` are exact in degree `d`. -/
theorem isZeroVertex_tfae (X : C) :
    List.TFAE
      [ (dgNerve R C).IsInitialVertex ((dgNerveEquiv R C).symm X),
        (dgNerve R C).IsTerminalVertex ((dgNerveEquiv R C).symm X),
        (dgNerve R C).IsInitialVertex ((dgNerveEquiv R C).symm X) ∧
          (dgNerve R C).IsTerminalVertex ((dgNerveEquiv R C).symm X),
        Limits.IsZero (DGHomotopyCategory.of R X),
        dgId R X ∈ dgBoundaries R X X,
        ∀ (Y : C) (d : ℤ), (dgHomComplex R X Y).ExactAt d ∧ (dgHomComplex R Y X).ExactAt d ] := by
  tfae_have 1 ↔ 5 := isInitialVertex_iff_mem_dgBoundaries_dgId X
  tfae_have 2 ↔ 5 := isTerminalVertex_iff_mem_dgBoundaries_dgId X
  tfae_have 3 ↔ 5 := by
    rw [isInitialVertex_iff_mem_dgBoundaries_dgId, isTerminalVertex_iff_mem_dgBoundaries_dgId,
      and_self_iff]
  tfae_have 4 ↔ 5 := DGHomotopyCategory.isZero_of_iff_dgId_mem_dgBoundaries R X
  tfae_have 5 ↔ 6 := mem_dgBoundaries_dgId_iff_forall_exactAt X
  tfae_finish

end InitialAndZero

/-! ### Nontrivial positive, negative, and asymmetric witnesses -/

section Witnesses

/-- Contractible two-term identity cone cochain complex `Cone(id_ℤ)` over `ℤ`, concentrated in
degrees `-1` and `0` with `ℤ` in both degrees and identity differential `ℤ ⟶ ℤ`. -/
def idConeInt : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X i := if i = -1 ∨ i = 0 then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit
  d i j :=
    if h : i = -1 ∧ j = 0 then
      eqToHom (by simp [h.1]) ≫ 𝟙 (ModuleCat.of ℤ ℤ) ≫ eqToHom (by simp [h.2])
    else 0
  shape i j hij := dite_eq_right fun ⟨hi, hj⟩ ↦ absurd (by omega : i + 1 = j) hij
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij; change j + 1 = k at hjk
    by_cases h1 : i = -1 ∧ j = 0
    · rw [dite_eq_right (by omega : ¬(j = -1 ∧ k = 0)), Limits.comp_zero]
    · rw [dite_eq_right h1, Limits.zero_comp]

/-- Definitional formula for the degree-`i` module of `idConeInt`. -/
lemma idConeInt_X_def (i : ℤ) :
    idConeInt.X i = if i = -1 ∨ i = 0 then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit := by rfl

/-- The degree-`0` module of `idConeInt` is `ℤ`. -/
@[simp, grind =] lemma idConeInt_X_zero : idConeInt.X 0 = ModuleCat.of ℤ ℤ := by rfl

/-- The degree-`-1` module of `idConeInt` is `ℤ`. -/
@[simp, grind =] lemma idConeInt_X_neg_one : idConeInt.X (-1) = ModuleCat.of ℤ ℤ := by rfl

/-- `idConeInt` has nontrivial degree-`0` underlying module `ℤ`. -/
scoped instance instNontrivialIdConeIntXZero : Nontrivial (idConeInt.X 0) :=
  inferInstanceAs (Nontrivial ℤ)

/-- `idConeInt` is not a strict zero object of `CochainComplex (ModuleCat.{0} ℤ) ℤ`. -/
theorem not_isZero_idConeInt : ¬ Limits.IsZero idConeInt := fun hZ ↦ by
  have hid := Limits.IsZero.eq_of_src ((HomologicalComplex.eval _ _ 0).map_isZero hZ)
    (𝟙 (idConeInt.X 0)) 0
  have h10 : (1 : ℤ) = 0 := congrArg (fun φ : idConeInt.X 0 ⟶ idConeInt.X 0 ↦ φ.hom (1 : ℤ)) hid
  omega

private noncomputable def idConeIntContractingCochain : DGHom ℤ (-1) idConeInt idConeInt :=
  (Cochain.mk fun p q _ ↦
    if h : p = 0 ∧ q = -1 then
      eqToHom (by rw [h.1]; rfl) ≫ 𝟙 (ModuleCat.of ℤ ℤ) ≫ eqToHom (by rw [h.2]; rfl)
    else 0 : ModuleCat.of ℤ (Cochain idConeInt idConeInt (-1)))

private lemma dgDifferential_idConeIntContractingCochain :
    dgDifferential ℤ (-1) idConeIntContractingCochain = dgId ℤ idConeInt := by
  rw [dgDifferential_linearHomComplex, dgId_linearHomComplex]
  apply Cochain.ext; intro p q hpq; obtain rfl : p = q := by omega
  rw [δ_v (-1) (-1 + 1) rfl idConeIntContractingCochain p p hpq (p - 1) (p + 1) (by omega) rfl,
    Cochain.ofHom_v]
  dsimp only [idConeIntContractingCochain]; rw [Cochain.mk_v, Cochain.mk_v]
  by_cases hp0 : p = 0
  · subst hp0
    rw [dite_eq_left (⟨rfl, rfl⟩ : (0 : ℤ) = 0 ∧ (0 : ℤ) - 1 = -1),
      dite_eq_right (by omega : ¬((0 : ℤ) + 1 = 0 ∧ (0 : ℤ) = -1)),
      Limits.comp_zero, smul_zero, add_zero]; rfl
  · by_cases hp1 : p = -1
    · subst hp1
      rw [dite_eq_right (by omega : ¬((-1 : ℤ) = 0 ∧ (-1 : ℤ) - 1 = -1)),
        dite_eq_left (⟨rfl, rfl⟩ : (-1 : ℤ) + 1 = 0 ∧ (-1 : ℤ) = -1),
        Limits.zero_comp, zero_add, show (-1 + 1 : ℤ).negOnePow = 1 from rfl, one_smul]; rfl
    · have hX : idConeInt.X p = ModuleCat.of ℤ PUnit :=
        ite_eq_right_iff.2 fun h ↦ absurd h (by omega)
      apply ModuleCat.hom_ext; ext x
      exact (by rw [hX]; intro a b; cases a; cases b; rfl : ∀ a b : idConeInt.X p, a = b) _ _

/-- The identity morphism of `idConeInt` is a degree-zero coboundary. -/
theorem dgId_idConeInt_mem_dgBoundaries : dgId ℤ idConeInt ∈ dgBoundaries ℤ idConeInt idConeInt :=
  (mem_dgBoundaries ℤ).2 ⟨idConeIntContractingCochain, dgDifferential_idConeIntContractingCochain⟩

/-- Despite having nontrivial degree-`0` underlying module (`¬ IsZero idConeInt`), `idConeInt` is an
initial vertex of `dgNerve ℤ (CochainComplex (ModuleCat.{0} ℤ) ℤ)` and satisfies all six equivalent
conditions of `isZeroVertex_tfae`. -/
theorem isInitialVertex_idConeInt :
    (dgNerve ℤ (CochainComplex (ModuleCat.{0} ℤ) ℤ)).IsInitialVertex
      ((dgNerveEquiv ℤ (CochainComplex (ModuleCat.{0} ℤ) ℤ)).symm idConeInt) :=
  (isInitialVertex_iff_mem_dgBoundaries_dgId idConeInt).2 dgId_idConeInt_mem_dgBoundaries

/-- `idConeInt` is also a terminal vertex of `dgNerve ℤ (CochainComplex (ModuleCat.{0} ℤ) ℤ)`,
making it a zero vertex in the quasicategory of cochain complexes without being strictly zero. -/
theorem isTerminalVertex_idConeInt :
    (dgNerve ℤ (CochainComplex (ModuleCat.{0} ℤ) ℤ)).IsTerminalVertex
      ((dgNerveEquiv ℤ (CochainComplex (ModuleCat.{0} ℤ) ℤ)).symm idConeInt) :=
  (isTerminalVertex_iff_mem_dgBoundaries_dgId idConeInt).2 dgId_idConeInt_mem_dgBoundaries

/-- The degree-`0` complex `ℤ[0]` has nontrivial degree-`0` underlying module. -/
scoped instance instNontrivialSingleZeroIntXZero :
    Nontrivial (((HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).X 0) :=
  (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of ℤ ℤ)).toLinearEquiv.toEquiv.nontrivial

private lemma dgId_single_zero_int_notMem_dgBoundaries :
    let Z0 := (HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)
    dgId ℤ Z0 ∉ dgBoundaries ℤ Z0 Z0 := by
  intro Z0; rw [mem_dgBoundaries]; rintro ⟨h, hh⟩
  rw [dgDifferential_linearHomComplex, dgId_linearHomComplex] at hh
  have hv := Cochain.congr_v hh 0 0 (add_zero 0)
  rw [δ_v (-1) (-1 + 1) rfl h 0 0 (add_zero 0) (-1) 1 (by omega) rfl, Cochain.ofHom_v,
    HomologicalComplex.single_obj_d (.up ℤ) 0 (ModuleCat.of ℤ ℤ) (-1) 0,
    HomologicalComplex.single_obj_d (.up ℤ) 0 (ModuleCat.of ℤ ℤ) 0 1,
    Limits.comp_zero, Limits.zero_comp, smul_zero, add_zero] at hv
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (Z0.X 0)
  exact hxy ((by simpa using congrArg (fun φ : Z0.X 0 ⟶ Z0.X 0 ↦ φ.hom x) hv.symm : x = 0).trans
    (by simpa using congrArg (fun φ : Z0.X 0 ⟶ Z0.X 0 ↦ φ.hom y) hv.symm : y = 0).symm)

/-- Negative witness: the complex `ℤ[0]` concentrated in degree `0` is not an initial vertex of
`dgNerve ℤ (CochainComplex (ModuleCat.{0} ℤ) ℤ)`. -/
theorem not_isInitialVertex_single_zero_int :
    ¬ (dgNerve ℤ (CochainComplex (ModuleCat.{0} ℤ) ℤ)).IsInitialVertex
      ((dgNerveEquiv ℤ (CochainComplex (ModuleCat.{0} ℤ) ℤ)).symm
        ((HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).obj (ModuleCat.of ℤ ℤ))) :=
  mt (isInitialVertex_iff_mem_dgBoundaries_dgId _).1 dgId_single_zero_int_notMem_dgBoundaries

/-- Negative witness: the complex `ℤ[0]` concentrated in degree `0` is not a terminal vertex of
`dgNerve ℤ (CochainComplex (ModuleCat.{0} ℤ) ℤ)`. -/
theorem not_isTerminalVertex_single_zero_int :
    ¬ (dgNerve ℤ (CochainComplex (ModuleCat.{0} ℤ) ℤ)).IsTerminalVertex
      ((dgNerveEquiv ℤ (CochainComplex (ModuleCat.{0} ℤ) ℤ)).symm
        ((HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).obj (ModuleCat.of ℤ ℤ))) :=
  mt (isTerminalVertex_iff_mem_dgBoundaries_dgId _).1 dgId_single_zero_int_notMem_dgBoundaries

private def asymBoolHom (X Y : Bool) : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X i := if ¬(X = true ∧ Y = false) ∧ i = 0 then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

private lemma asymBoolHom_d (X Y : Bool) (i j : ℤ) : (asymBoolHom X Y).d i j = 0 := rfl

private def toIntProj {X Y : Bool} (p : ℤ) : (asymBoolHom X Y).X p →ₗ[ℤ] ℤ :=
  if h : ¬(X = true ∧ Y = false) ∧ p = 0 then
    (eqToHom (ite_eq_left_iff.2 fun hc ↦ (hc h).elim) :
      (asymBoolHom X Y).X p ⟶ ModuleCat.of ℤ ℤ).hom
  else 0

private def fromIntInj {X Y : Bool} (n : ℤ) : ℤ →ₗ[ℤ] (asymBoolHom X Y).X n :=
  if h : ¬(X = true ∧ Y = false) ∧ n = 0 then
    (eqToHom (ite_eq_left_iff.2 fun hc ↦ (hc h).elim).symm :
      ModuleCat.of ℤ ℤ ⟶ (asymBoolHom X Y).X n).hom
  else 0

private lemma toIntProj_apply_of_ne {X Y : Bool} {p : ℤ} (hp : p ≠ 0)
    (f : (asymBoolHom X Y).X p) : toIntProj p f = 0 := by simp [toIntProj, hp]

private lemma toIntProj_fromIntInj {X Y : Bool} (z : ℤ) :
    toIntProj (X := X) (Y := Y) 0 (fromIntInj (X := X) (Y := Y) 0 z) =
      if X = true ∧ Y = false then 0 else z := by cases X <;> cases Y <;> rfl

private lemma fromIntInj_toIntProj {X Y : Bool} (f : (asymBoolHom X Y).X 0) :
    fromIntInj (X := X) (Y := Y) 0 (toIntProj (X := X) (Y := Y) 0 f) = f := by
  rcases X with _ | _ <;> rcases Y with _ | _ <;> [rfl; rfl; (cases f; rfl); rfl]

private lemma asymBoolHom_X_subsingleton_of_ne (X Y : Bool) {p : ℤ} (hp : p ≠ 0) :
    Subsingleton ((asymBoolHom X Y).X p) := by
  have h : (asymBoolHom X Y).X p = ModuleCat.of ℤ PUnit :=
    ite_eq_right_iff.2 fun hc : ¬(X = true ∧ Y = false) ∧ p = 0 ↦ (hp hc.2).elim
  rw [h]; exact ⟨fun a b ↦ by cases a; cases b; rfl⟩

private noncomputable def asymBoolData : DGCategoryData ℤ Bool where
  hom := asymBoolHom
  comp {_ _ _} p q n _ :=
    LinearMap.mk₂ ℤ (fun f g ↦ fromIntInj n (toIntProj p f * toIntProj q g))
      (fun _ _ _ ↦ by rw [map_add, add_mul, map_add])
      (fun r f _ ↦ by rw [(toIntProj p).map_smul r f, smul_eq_mul, mul_assoc, ← smul_eq_mul r,
        (fromIntInj n).map_smul r])
      (fun _ _ _ ↦ by rw [map_add, mul_add, map_add])
      (fun r _ g ↦ by rw [(toIntProj q).map_smul r g, smul_eq_mul, mul_left_comm, ← smul_eq_mul r,
        (fromIntInj n).map_smul r])
  id _ := fromIntInj 0 1
  d_comp _ _ _ := by
    simp only [asymBoolHom_d, ModuleCat.hom_zero, LinearMap.zero_apply, LinearMap.mk₂_apply,
      map_zero, Units.smul_def, zsmul_zero, add_zero]
  comp_assoc {W X Y Z p q r pq qr n} _ _ _ _ _ _ := by
    simp only [LinearMap.mk₂_apply]
    by_cases hp0 : p = 0
    · by_cases hq0 : q = 0
      · by_cases hr0 : r = 0
        · subst hp0 hq0 hr0
          obtain ⟨rfl, rfl, rfl⟩ : pq = 0 ∧ qr = 0 ∧ n = 0 := ⟨by omega, by omega, by omega⟩
          rw [toIntProj_fromIntInj, toIntProj_fromIntInj]
          cases W <;> cases X <;> cases Y <;> cases Z <;> simp [toIntProj, fromIntInj, mul_assoc]
        · rw [toIntProj_apply_of_ne hr0]; simp only [mul_zero, map_zero]
      · rw [toIntProj_apply_of_ne hq0]; simp only [mul_zero, zero_mul, map_zero]
    · rw [toIntProj_apply_of_ne hp0]; simp only [zero_mul, map_zero]
  id_comp {X Y q} g := by
    simp only [LinearMap.mk₂_apply]; by_cases hq0 : q = 0
    · subst hq0
      rw [show toIntProj (X := X) (Y := X) 0 (fromIntInj 0 1) = 1 by
        rw [toIntProj_fromIntInj]; cases X <;> rfl, one_mul, fromIntInj_toIntProj]
    · exact @Subsingleton.elim _ (asymBoolHom_X_subsingleton_of_ne X Y hq0) _ _
  comp_id {X Y p} f := by
    simp only [LinearMap.mk₂_apply]; by_cases hp0 : p = 0
    · subst hp0
      rw [show toIntProj (X := Y) (Y := Y) 0 (fromIntInj 0 1) = 1 by
        rw [toIntProj_fromIntInj]; cases Y <;> rfl, mul_one, fromIntInj_toIntProj]
    · exact @Subsingleton.elim _ (asymBoolHom_X_subsingleton_of_ne X Y hp0) _ _

/-- Asymmetric `ℤ`-linear differential graded category structure on the two-element type `Bool`
with `Hom(true, false) = 0` and `Hom(false, false) = Hom(true, true) = Hom(false, true) = ℤ[0]`,
built via `DGCategoryData.toDGCategory`. -/
@[instance_reducible] noncomputable def asymBoolDGCategory : DGCategory ℤ Bool :=
  asymBoolData.toDGCategory

/-- **Asymmetric two-object witness** on the `[Nontrivial]` carrier `Bool`: in
`asymBoolDGCategory`, `(dgHomComplex ℤ true false).ExactAt d` holds for every `d : ℤ`, whereas
neither `false` nor `true` is initial or terminal in `dgNerve`. -/
theorem exactAt_asymBool_true_false_and_not_initial_or_terminal :
    let _ : DGCategory ℤ Bool := asymBoolDGCategory
    (∀ d : ℤ, (dgHomComplex ℤ true false).ExactAt d) ∧
      (∀ X : Bool,
        ¬ (dgNerve ℤ Bool).IsInitialVertex ((dgNerveEquiv ℤ Bool).symm X) ∧
          ¬ (dgNerve ℤ Bool).IsTerminalVertex ((dgNerveEquiv ℤ Bool).symm X)) := by
  let _ : DGCategory ℤ Bool := asymBoolDGCategory
  refine ⟨fun d ↦ HomologicalComplex.ExactAt.of_isZero ?_, fun X ↦ ?_⟩
  · rw [Limits.IsZero.iff_id_eq_zero]; apply ModuleCat.hom_ext; ext x
    have hX : (asymBoolHom true false).X d = ModuleCat.of ℤ PUnit := by simp [asymBoolHom]
    exact (by rw [hX]; intro a b; cases a; cases b; rfl :
      ∀ a b : (asymBoolHom true false).X d, a = b) _ _
  · rw [isInitialVertex_iff_mem_dgBoundaries_dgId, isTerminalVertex_iff_mem_dgBoundaries_dgId,
      ← not_or, or_self, mem_dgBoundaries]
    rintro ⟨h, hh⟩
    rw [show dgDifferential ℤ (-1) h = 0 by rw [asymBoolData.dgDifferential_toDGCategory]; rfl,
      asymBoolData.dgId_toDGCategory] at hh
    have h01 : toIntProj (X := X) (Y := X) 0 (0 : (asymBoolHom X X).X 0) =
        toIntProj (X := X) (Y := X) 0 (fromIntInj 0 1) :=
      congrArg (toIntProj (X := X) (Y := X) 0) hh
    rw [(toIntProj (X := X) (Y := X) 0).map_zero, toIntProj_fromIntInj] at h01
    cases X <;> simp at h01

end Witnesses

end DGNerve
