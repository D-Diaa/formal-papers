module

public import PaperLib.Combinatorics.SymmetricFunction.QuasisymmetricFunction.Hopf
public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Bialgebra

/-!
# Canonical Embedding of Symmetric Functions into Quasisymmetric Functions

Over any commutative ring $R$, the cocommutative bialgebra `TauCeti.SymmetricFunction R` embeds
canonically into `PaperLib.QuasisymmetricFunction R` as a graded $R$-bialgebra subalgebra via
$$m_\mu \longmapsto \sum_{\mathrm{sort}(\alpha) = \mu} M_\alpha.$$

## Main declarations

- `PaperLib.QuasisymmetricFunction.compToPartition`,
  `PaperLib.QuasisymmetricFunction.partitionToComp`,
  `PaperLib.QuasisymmetricFunction.compsOfPartition`: correspondence between strong compositions
  `List ℕ+` and integer partitions `Nat.Partition n`.
- `PaperLib.QuasisymmetricFunction.ofSymmetricFunction`: canonical injective graded $R$-bialgebra
  homomorphism `TauCeti.SymmetricFunction R →ₐc[R] PaperLib.QuasisymmetricFunction R`.
- `PaperLib.QuasisymmetricFunction.ofSymmetricFunction_of_stableMsymm`,
  `PaperLib.QuasisymmetricFunction.truncVars_ofSymmetricFunction`,
  `PaperLib.QuasisymmetricFunction.ofSymmetricFunction_injective`,
  `PaperLib.QuasisymmetricFunction.ofSymmetricFunction_mem_grade`,
  `PaperLib.QuasisymmetricFunction.evalFirstOne_ofSymmetricFunction_of_stableMsymm`: explicit
  action, truncation compatibility, injectivity, grading, and fundamental character evaluation.
- `PaperLib.QuasisymmetricFunction.mem_range_ofSymmetricFunction_iff_perm`,
  `PaperLib.QuasisymmetricFunction.mem_range_baseChange_ofSymmetricFunction_iff_perm`,
  `PaperLib.QuasisymmetricFunction.baseChange_ofSymmetricFunction_injective`: characterization of
  the symmetric subalgebra $\Lambda_R \subseteq \mathrm{QSym}(R)$ and its scalar extension
  $A \otimes_R \Lambda_R \subseteq A \otimes_R \mathrm{QSym}(R)$ via permutation invariance of
  monomial-basis coordinates.
-/

public section

open scoped DirectSum TensorProduct

namespace PaperLib.QuasisymmetricFunction

section PartitionCorrespondence

/-- The underlying partition of a strong composition `α : List ℕ+`, obtained by forgetting the
ordering of its parts. -/
@[expose] def compToPartition (α : List ℕ+) : (NSym.compWeight α).Partition where
  parts := Multiset.ofList (α.map PNat.val)
  parts_pos hi := by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hi)
    exact a.pos
  parts_sum := by
    rw [Multiset.sum_coe, NSym.compWeight_def]

/-- The parts multiset of `QuasisymmetricFunction.compToPartition α` is the multiset of underlying
natural numbers of `α`. -/
@[simp] theorem compToPartition_parts (α : List ℕ+) :
    (compToPartition α).parts = Multiset.ofList (α.map PNat.val) := rfl

/-- Two compositions define the same parts multiset iff one is a permutation of the other. -/
theorem compToPartition_parts_eq_iff {α β : List ℕ+} :
    (compToPartition α).parts = (compToPartition β).parts ↔ List.Perm α β := by
  rw [compToPartition_parts, compToPartition_parts]
  constructor
  · intro h
    refine Multiset.coe_eq_coe.mp (Multiset.ext.mpr fun a ↦ ?_)
    have hc := congrArg (Multiset.count (a : ℕ)) h
    change (Multiset.map PNat.val (↑α : Multiset ℕ+)).count (a : ℕ) =
        (Multiset.map PNat.val (↑β : Multiset ℕ+)).count (a : ℕ) at hc
    rwa [Multiset.count_map_eq_count' PNat.val _ Subtype.val_injective,
      Multiset.count_map_eq_count' PNat.val _ Subtype.val_injective] at hc
  · intro h
    exact Multiset.coe_eq_coe.mpr (h.map PNat.val)

private lemma map_val_pmap_toPNat (l : List ℕ) (hl : ∀ k ∈ l, 0 < k) :
    (l.pmap (fun k hk ↦ Nat.toPNat k hk) hl).map PNat.val = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.pmap_cons, List.map_cons, ih fun k hk ↦ hl k (List.mem_cons_of_mem a hk)]
    rfl

/-- Canonical weakly decreasing composition associated to a partition `μ : n.Partition`. -/
@[expose] def partitionToComp {n : ℕ} (μ : n.Partition) : List ℕ+ :=
  (μ.parts.sort (· ≥ ·)).pmap (fun k hk ↦ Nat.toPNat k hk)
    fun _ hk ↦ μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hk)

/-- The natural-number entries of `QuasisymmetricFunction.partitionToComp μ` are the parts of `μ`
sorted in weakly decreasing order. -/
theorem map_val_partitionToComp {n : ℕ} (μ : n.Partition) :
    (partitionToComp μ).map PNat.val = μ.parts.sort (· ≥ ·) :=
  map_val_pmap_toPNat _ _

/-- The parts multiset of `compToPartition (partitionToComp μ)` equals `μ.parts`. -/
theorem compToPartition_parts_partitionToComp {n : ℕ} (μ : n.Partition) :
    (compToPartition (partitionToComp μ)).parts = μ.parts := by
  rw [compToPartition_parts, map_val_partitionToComp, Multiset.sort_eq]

/-- The composition weight of `QuasisymmetricFunction.partitionToComp μ` is `n`. -/
@[simp] theorem compWeight_partitionToComp {n : ℕ} (μ : n.Partition) :
    NSym.compWeight (partitionToComp μ) = n := by
  rw [NSym.compWeight_def, map_val_partitionToComp, ← Multiset.sum_coe, Multiset.sort_eq,
    μ.parts_sum]

/-- `QuasisymmetricFunction.partitionToComp (compToPartition α)` is a permutation of `α`. -/
theorem perm_partitionToComp_compToPartition (α : List ℕ+) :
    List.Perm (partitionToComp (compToPartition α)) α :=
  compToPartition_parts_eq_iff.mp (compToPartition_parts_partitionToComp (compToPartition α))

/-- Two partitions of `n` have equal canonical compositions iff they are equal. -/
@[simp] theorem partitionToComp_inj {n : ℕ} {μ ν : n.Partition} :
    partitionToComp μ = partitionToComp ν ↔ μ = ν := by
  constructor
  · intro h
    refine Nat.Partition.ext ?_
    have hp := congrArg (fun α ↦ (compToPartition α).parts) h
    simpa only [compToPartition_parts_partitionToComp] using hp
  · rintro rfl; rfl

/-- The finite set of all strong compositions of weight `n` whose parts permute to
`ν : n.Partition`. -/
@[expose] def compsOfPartition {n : ℕ} (ν : n.Partition) : Finset (List ℕ+) :=
  (NSym.compsOfWeight n).filter fun α ↦ (compToPartition α).parts = ν.parts

/-- Membership in `QuasisymmetricFunction.compsOfPartition ν`. -/
@[simp] theorem mem_compsOfPartition_iff {n : ℕ} {ν : n.Partition} {α : List ℕ+} :
    α ∈ compsOfPartition ν ↔ (compToPartition α).parts = ν.parts := by
  rw [compsOfPartition, Finset.mem_filter, NSym.mem_compsOfWeight_iff, and_iff_right_iff_imp]
  intro h
  have hs := congrArg Multiset.sum h
  rw [compToPartition_parts, Multiset.sum_coe, ← NSym.compWeight_def, ν.parts_sum] at hs
  exact hs

/-- Every partition's canonical composition belongs to `compsOfPartition ν`. -/
theorem partitionToComp_mem_compsOfPartition {n : ℕ} (ν : n.Partition) :
    partitionToComp ν ∈ compsOfPartition ν :=
  mem_compsOfPartition_iff.mpr (compToPartition_parts_partitionToComp ν)

/-- Membership in `compsOfPartition ν` is permutation equivalence with `partitionToComp ν`. -/
theorem mem_compsOfPartition_iff_perm {n : ℕ} {ν : n.Partition} {α : List ℕ+} :
    α ∈ compsOfPartition ν ↔ List.Perm α (partitionToComp ν) := by
  rw [mem_compsOfPartition_iff, ← compToPartition_parts_partitionToComp ν,
    compToPartition_parts_eq_iff]

/-- Composition classes of distinct partitions of `n` are disjoint. -/
theorem compsOfPartition_disjoint {n : ℕ} {μ ν : n.Partition} (h : μ ≠ ν) :
    Disjoint (compsOfPartition μ) (compsOfPartition ν) := by
  rw [Finset.disjoint_left]
  intro α hμ hν
  rw [mem_compsOfPartition_iff] at hμ hν
  exact h (Nat.Partition.ext (hμ.symm.trans hν))

/-- Every composition of weight `n` belongs to `compsOfPartition ν` for a unique `ν : n.Partition`.
-/
theorem biUnion_compsOfPartition (n : ℕ) :
    (Finset.univ : Finset n.Partition).biUnion compsOfPartition = NSym.compsOfWeight n := by
  ext α
  rw [Finset.mem_biUnion, NSym.mem_compsOfWeight_iff]
  constructor
  · rintro ⟨ν, -, hα⟩
    have hs := congrArg Multiset.sum (mem_compsOfPartition_iff.mp hα)
    rw [compToPartition_parts, Multiset.sum_coe, ← NSym.compWeight_def, ν.parts_sum] at hs
    exact hs
  · intro hw
    subst hw
    exact ⟨compToPartition α, Finset.mem_univ _, mem_compsOfPartition_iff.mpr rfl⟩

end PartitionCorrespondence

section Embedding

variable {R : Type*} [CommRing R]

private def truncEmb (d : ℕ) : Fin d ↪o ℕ+ :=
  OrderEmbedding.ofStrictMono (truncIncl d) fun _ _ h ↦ Nat.succ_lt_succ h

private lemma compToPartition_monomProfile_mapDomain {d : ℕ} (u : Fin d →₀ ℕ) :
    (compToPartition (monomProfile (Finsupp.mapDomain (truncIncl d) u))).parts =
      Multiset.map u u.support.val := by
  let e : Fin d ↪o ℕ+ := truncEmb d
  have hsupp : (Finsupp.mapDomain e u).support = u.support.map e.toEmbedding :=
    Finsupp.support_mapDomain_embedding e.toEmbedding u
  have hsort : (u.support.map e.toEmbedding).sort (· ≤ ·) = (u.support.sort (· ≤ ·)).map e :=
    (StrictMonoOn.map_finsetSort e.toEmbedding u.support (e.strictMono.strictMonoOn _)).symm
  have hprof : monomProfile (Finsupp.mapDomain (truncIncl d) u) =
      (u.support.sort (· ≤ ·)).map fun r ↦
        Nat.toPNat (max 1 (u r)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (u r))) := by
    change monomProfile (Finsupp.mapDomain e u) = _
    rw [monomProfile_def, hsupp, hsort, List.map_map]
    refine List.map_congr_left fun r _ ↦ PNat.eq ?_
    change max 1 ((Finsupp.mapDomain e u) (e r)) = max 1 (u r)
    rw [Finsupp.mapDomain_apply_of_injective e.injective]
  have hmap : (monomProfile (Finsupp.mapDomain (truncIncl d) u)).map PNat.val =
      (u.support.sort (· ≤ ·)).map u := by
    rw [hprof, List.map_map]
    refine List.map_congr_left fun r hr ↦ ?_
    have hr_pos : 0 < u r :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((Finset.mem_sort _).mp hr))
    change max 1 (u r) = u r
    omega
  rw [compToPartition_parts, hmap]
  change Multiset.map u ↑(u.support.sort (· ≤ ·)) = Multiset.map u u.support.val
  rw [Finset.sort_eq]

variable (R) in
private noncomputable def symToQSymGrade (n : ℕ) :
    TauCeti.stableSymmetricSubmodule R n →ₗ[R] QuasisymmetricFunction R :=
  (TauCeti.stableMsymmBasis R n).constr R fun ν ↦
    ∑ α ∈ compsOfPartition ν, (monomial α : QuasisymmetricFunction R)

private lemma symToQSymGrade_stableMsymm {n : ℕ} (ν : n.Partition) :
    symToQSymGrade R n (TauCeti.stableMsymm R ν) =
      ∑ α ∈ compsOfPartition ν, (monomial α : QuasisymmetricFunction R) := by
  conv_lhs => rw [symToQSymGrade]; arg 2; rw [← TauCeti.stableMsymmBasis_apply (R := R) ν]
  rw [Module.Basis.constr_basis]

variable (R) in
private noncomputable def symToQSymLin :
    TauCeti.SymmetricFunction R →ₗ[R] QuasisymmetricFunction R :=
  DirectSum.toModule R ℕ (QuasisymmetricFunction R) (symToQSymGrade R)

private lemma symToQSymLin_of {n : ℕ} (f : TauCeti.stableSymmetricSubmodule R n) :
    symToQSymLin R (DirectSum.of _ n f) = symToQSymGrade R n f := by
  rw [symToQSymLin, ← DirectSum.lof_eq_of (R := R), DirectSum.toModule_lof]

private lemma truncVars_symToQSymLin (d : ℕ) (x : TauCeti.SymmetricFunction R) :
    truncVars d (symToQSymLin R x) = TauCeti.SymmetricFunction.specialization R d x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | of n f =>
    conv_lhs => rw [← (TauCeti.stableMsymmBasis R n).linearCombination_repr f,
      Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, map_sum]
    conv_rhs => rw [← (TauCeti.stableMsymmBasis R n).linearCombination_repr f,
      Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [TauCeti.stableMsymmBasis_apply, DirectSum.of_smul, map_smul, map_smul, map_smul,
      symToQSymLin_of, symToQSymGrade_stableMsymm, TauCeti.SymmetricFunction.specialization_of]
    congr 1
    refine MvPolynomial.ext _ _ fun u ↦ ?_
    rw [map_sum, MvPolynomial.coeff_sum, TauCeti.coe_stableSymmetricProj_stableMsymm]
    have hcoeff : ∀ α ∈ compsOfPartition ν,
        (truncVars d (monomial α : QuasisymmetricFunction R)).coeff u =
          if α = monomProfile (Finsupp.mapDomain (truncIncl d) u) then (1 : R) else 0 := by
      intro α _
      rw [coeff_truncVars, toPowerSeries_monomial, coeff_monomSeries]
      exact if_congr eq_comm rfl rfl
    rw [Finset.sum_congr rfl hcoeff]
    by_cases hu : u.degree = n
    · rw [TauCeti.coeff_msymm R ν hu]
      by_cases hwp : TauCeti.weightPartition u hu = ν
      · have hmem : monomProfile (Finsupp.mapDomain (truncIncl d) u) ∈ compsOfPartition ν := by
          rw [mem_compsOfPartition_iff, compToPartition_monomProfile_mapDomain,
            ← TauCeti.weightPartition_parts u hu, hwp]
        rw [ite_eq_left hwp, Finset.sum_eq_single (monomProfile (Finsupp.mapDomain (truncIncl d) u))
          (fun _ _ hne ↦ ite_eq_right hne) (fun hnot ↦ absurd hmem hnot), ite_eq_left rfl]
      · have hnot : monomProfile (Finsupp.mapDomain (truncIncl d) u) ∉ compsOfPartition ν := by
          rw [mem_compsOfPartition_iff, compToPartition_monomProfile_mapDomain,
            ← TauCeti.weightPartition_parts u hu]
          exact fun hparts ↦ hwp (Nat.Partition.ext hparts)
        rw [ite_eq_right hwp]
        exact Finset.sum_eq_zero fun α hα ↦ ite_eq_right (fun hEq ↦ hnot (by subst hEq; exact hα))
    · rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne R ν hu]
      refine Finset.sum_eq_zero fun α hα ↦ ite_eq_right fun hEq ↦ hu ?_
      have hw1 := (NSym.mem_compsOfWeight_iff.mp (Finset.mem_filter.mp hα).1)
      have hw2 : NSym.compWeight (monomProfile (Finsupp.mapDomain (truncIncl d) u)) = u.degree := by
        rw [compWeight_monomProfile, monomWeight_mapDomain]
      rw [← hEq] at hw2
      exact hw2.symm.trans hw1

variable (R) in
private noncomputable def symToQSymAlgHom :
    TauCeti.SymmetricFunction R →ₐ[R] QuasisymmetricFunction R where
  __ := symToQSymLin R
  map_zero' := map_zero (symToQSymLin R)
  map_add' := map_add (symToQSymLin R)
  map_one' := ext_truncVars fun d ↦ by
    change truncVars d (symToQSymLin R 1) = truncVars d 1
    rw [truncVars_symToQSymLin, map_one, map_one]
  map_mul' x y := ext_truncVars fun d ↦ by
    change truncVars d (symToQSymLin R (x * y)) =
      truncVars d (symToQSymLin R x * symToQSymLin R y)
    rw [truncVars_symToQSymLin, map_mul, map_mul, truncVars_symToQSymLin, truncVars_symToQSymLin]
  commutes' r := ext_truncVars fun d ↦ by
    change truncVars d (symToQSymLin R (algebraMap R _ r)) =
      truncVars d (algebraMap R _ r)
    rw [truncVars_symToQSymLin, AlgHom.commutes, AlgHom.commutes]

variable (R) in
/-- Canonical injective, graded $R$-bialgebra embedding of `TauCeti.SymmetricFunction R` into
`QuasisymmetricFunction R`, sending each monomial symmetric function $m_\mu$ ($\mu \vdash n$) to
$\sum_{\mathrm{sort}(\alpha) = \mu} M_\alpha$. -/
noncomputable def ofSymmetricFunction :
    TauCeti.SymmetricFunction R →ₐc[R] QuasisymmetricFunction R :=
  BialgHom.ofAlgHom (symToQSymAlgHom R)
    (AlgHom.ext fun x ↦ by
      change (MvPolynomial.isEmptyAlgEquiv R (Fin 0)) (truncVars 0 (symToQSymLin R x)) =
        Coalgebra.counit (R := R) (A := TauCeti.SymmetricFunction R) x
      rw [truncVars_symToQSymLin, ← TauCeti.SymmetricFunction.C_counit R x,
        ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Algebra.algebraMap_self_apply])
    (AlgHom.ext fun x ↦ ext_splitTrunc fun d e ↦ by
      have hsplit : (splitTrunc d e).comp (Algebra.TensorProduct.map
          (symToQSymAlgHom R) (symToQSymAlgHom R)) =
          TauCeti.SymmetricFunction.splitSpecialization R d e := by
        apply Algebra.TensorProduct.ext'
        intro a b
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, splitTrunc_tmul,
          TauCeti.SymmetricFunction.splitSpecialization_tmul]
        change MvPolynomial.rename Sum.inl (truncVars d (symToQSymLin R a)) *
            MvPolynomial.rename Sum.inr (truncVars e (symToQSymLin R b)) =
          MvPolynomial.rename Sum.inl (TauCeti.SymmetricFunction.specialization R d a) *
            MvPolynomial.rename Sum.inr (TauCeti.SymmetricFunction.specialization R e b)
        rw [truncVars_symToQSymLin, truncVars_symToQSymLin]
      change splitTrunc d e ((Algebra.TensorProduct.map (symToQSymAlgHom R)
          (symToQSymAlgHom R)) (Coalgebra.comul x)) =
        splitTrunc d e (Coalgebra.comul (symToQSymLin R x))
      rw [← AlgHom.comp_apply, hsplit, TauCeti.SymmetricFunction.splitSpecialization_comul,
        splitTrunc_comul, truncVars_symToQSymLin])

/-- Action of `QuasisymmetricFunction.ofSymmetricFunction R` on a monomial symmetric function
$m_\nu$ ($\nu \vdash n$). -/
@[simp] theorem ofSymmetricFunction_of_stableMsymm {n : ℕ} (ν : n.Partition) :
    ofSymmetricFunction R (DirectSum.of _ n (TauCeti.stableMsymm R ν)) =
      ∑ α ∈ compsOfPartition ν, (monomial α : QuasisymmetricFunction R) :=
  (symToQSymLin_of _).trans (symToQSymGrade_stableMsymm ν)

/-- Truncation of `ofSymmetricFunction R x` to `d` variables equals `specialization R d x`. -/
@[simp] theorem truncVars_ofSymmetricFunction (d : ℕ) (x : TauCeti.SymmetricFunction R) :
    truncVars d (ofSymmetricFunction R x) = TauCeti.SymmetricFunction.specialization R d x :=
  truncVars_symToQSymLin d x

/-- Injectivity of `QuasisymmetricFunction.ofSymmetricFunction R`. -/
theorem ofSymmetricFunction_injective : Function.Injective (ofSymmetricFunction R) := by
  intro x y h
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [← truncVars_ofSymmetricFunction, ← truncVars_ofSymmetricFunction, h]

@[simp] theorem ofSymmetricFunction_inj {x y : TauCeti.SymmetricFunction R} :
    ofSymmetricFunction R x = ofSymmetricFunction R y ↔ x = y :=
  ofSymmetricFunction_injective.eq_iff

/-- `QuasisymmetricFunction.ofSymmetricFunction R` maps degree-`n` symmetric functions into
`grade R n`. -/
theorem ofSymmetricFunction_mem_grade (n : ℕ) (f : TauCeti.stableSymmetricSubmodule R n) :
    ofSymmetricFunction R (DirectSum.of _ n f) ∈ grade R n := by
  rw [← (TauCeti.stableMsymmBasis R n).linearCombination_repr f, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_sum]
  refine sum_mem fun ν _ ↦ ?_
  rw [TauCeti.stableMsymmBasis_apply, DirectSum.of_smul, map_smul,
    ofSymmetricFunction_of_stableMsymm]
  refine Submodule.smul_mem _ _ (sum_mem fun α hα ↦ ?_)
  exact monomial_mem_grade (NSym.mem_compsOfWeight_iff.mp (Finset.mem_filter.mp hα).1)

/-- Action of `evalFirstOne` on the image of `m_ν` under `ofSymmetricFunction R`. -/
theorem evalFirstOne_ofSymmetricFunction_of_stableMsymm {n : ℕ} (ν : n.Partition) :
    evalFirstOne (ofSymmetricFunction R (DirectSum.of _ n (TauCeti.stableMsymm R ν))) =
      if ν.parts.card ≤ 1 then 1 else 0 := by
  rw [ofSymmetricFunction_of_stableMsymm, map_sum]
  have hterm : ∀ α ∈ compsOfPartition ν,
      evalFirstOne (monomial α : QuasisymmetricFunction R) =
        if α.length ≤ 1 then (1 : R) else 0 := fun α _ ↦ evalFirstOne_monomial α
  rw [Finset.sum_congr rfl hterm]
  have hlen (α : List ℕ+) (hα : α ∈ compsOfPartition ν) : α.length = ν.parts.card := by
    have hparts := mem_compsOfPartition_iff.mp hα
    have hcard := congrArg Multiset.card hparts
    simpa only [compToPartition_parts, Multiset.coe_card, List.length_map] using hcard
  by_cases hle : ν.parts.card ≤ 1
  · rw [ite_eq_left hle]
    have huniq : compsOfPartition ν = {partitionToComp ν} := by
      ext α
      rw [Finset.mem_singleton]
      constructor
      · intro hα
        have hl1 : α.length ≤ 1 := by rw [hlen α hα]; exact hle
        have hperm := mem_compsOfPartition_iff_perm.mp hα
        rcases α with _ | ⟨a, t⟩
        · have h0 : (partitionToComp ν).length = 0 := hperm.symm.length_eq
          exact (List.length_eq_zero_iff.mp h0).symm
        · have ht : t = [] := by
            simp only [List.length_cons] at hl1
            exact List.length_eq_zero_iff.mp (by omega)
          subst ht
          have hlen2 : (partitionToComp ν).length = 1 := hperm.symm.length_eq
          rcases hpc : partitionToComp ν with _ | ⟨b, u⟩
          · simp [hpc] at hlen2
          · simp only [hpc, List.length_cons] at hlen2
            have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
            subst hu
            have hb : b = a := by
              have hmem := hperm.mem_iff.mp List.mem_cons_self
              rw [hpc] at hmem
              exact (List.mem_singleton.mp hmem).symm
            rw [hb]
      · rintro rfl; exact partitionToComp_mem_compsOfPartition ν
    rw [huniq, Finset.sum_singleton,
      ite_eq_left (by rw [hlen _ (partitionToComp_mem_compsOfPartition ν)]; exact hle)]
  · rw [ite_eq_right hle]
    exact Finset.sum_eq_zero fun α hα ↦ ite_eq_right fun h1 ↦ hle (hlen α hα ▸ h1)

/-- Monomial coordinates of `ofSymmetricFunction R (DirectSum.of _ n (stableMsymm R ν))`. -/
theorem coeffM_ofSymmetricFunction_of_stableMsymm (α : List ℕ+) {n : ℕ} (ν : n.Partition) :
    coeffM α (ofSymmetricFunction R (DirectSum.of _ n (TauCeti.stableMsymm R ν))) =
      if α ∈ compsOfPartition ν then 1 else 0 := by
  classical
  rw [ofSymmetricFunction_of_stableMsymm, map_sum]
  simp only [coeffM_monomial]
  by_cases h : α ∈ compsOfPartition ν
  · rw [ite_eq_left h, Finset.sum_eq_single α (fun _ _ hne ↦ ite_eq_right hne)
      (fun hnot ↦ absurd h hnot), ite_eq_left rfl]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun β hβ ↦ ite_eq_right (fun hEq ↦ h (by subst hEq; exact hβ))

/-- A quasisymmetric function lies in the range of `ofSymmetricFunction R` if and only if its
monomial-basis coordinates are invariant under permutation of compositions. -/
theorem mem_range_ofSymmetricFunction_iff_perm (f : QuasisymmetricFunction R) :
    f ∈ Set.range (ofSymmetricFunction R) ↔
      ∀ α β : List ℕ+, List.Perm α β → coeffM α f = coeffM β f := by
  classical
  constructor
  · rintro ⟨x, rfl⟩ α β hperm
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | of n g =>
      rw [← (TauCeti.stableMsymmBasis R n).linearCombination_repr g,
        Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      simp only [TauCeti.stableMsymmBasis_apply, DirectSum.of_smul, map_smul,
        coeffM_ofSymmetricFunction_of_stableMsymm]
      have hiff : α ∈ compsOfPartition ν ↔ β ∈ compsOfPartition ν := by
        rw [mem_compsOfPartition_iff, mem_compsOfPartition_iff,
          compToPartition_parts_eq_iff.mpr hperm]
      simp only [hiff]
  · intro hperm
    let S : Finset ℕ := (((basisM R).repr f).support).image NSym.compWeight
    let y : TauCeti.SymmetricFunction R :=
      ∑ n ∈ S, ∑ ν : n.Partition,
        coeffM (partitionToComp ν) f • DirectSum.of _ n (TauCeti.stableMsymm R ν)
    refine ⟨y, ?_⟩
    rw [map_sum]
    have hsum_y :
        (∑ n ∈ S, ofSymmetricFunction R (∑ ν : n.Partition,
            coeffM (partitionToComp ν) f • DirectSum.of _ n (TauCeti.stableMsymm R ν))) =
          ∑ n ∈ S, ∑ α ∈ NSym.compsOfWeight n, coeffM α f • (monomial α :
            QuasisymmetricFunction R) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_sum, ← biUnion_compsOfPartition n, Finset.sum_biUnion
        (fun μ _ ν _ hne ↦ compsOfPartition_disjoint hne)]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [map_smul, ofSymmetricFunction_of_stableMsymm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [hperm (partitionToComp ν) α (mem_compsOfPartition_iff_perm.mp hα).symm]
    rw [hsum_y, ← Finset.sum_biUnion (fun n₁ _ n₂ _ hne ↦ by
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro α h1 h2
      exact hne ((NSym.mem_compsOfWeight_iff.mp h1).symm.trans (NSym.mem_compsOfWeight_iff.mp h2)))]
    conv_rhs => rw [eq_sum_coeffM_smul_monomial f]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro α hα
      exact Finset.mem_biUnion.mpr ⟨NSym.compWeight α,
        Finset.mem_image_of_mem NSym.compWeight hα, NSym.mem_compsOfWeight_iff.mpr rfl⟩
    · intro α _ hnot
      rw [← basisM_repr_apply f α, Finsupp.notMem_support_iff.mp hnot, zero_smul]

end Embedding

section BaseChange

variable {R : Type*} [CommRing R]

/-- Coefficient functoriality `QuasisymmetricFunction.mapRingHom φ` intertwines
`ofSymmetricFunction` on monomial symmetric functions $m_\nu$. -/
theorem mapRingHom_ofSymmetricFunction_of_stableMsymm {S : Type*} [CommRing S]
    (φ : R →+* S) {n : ℕ} (ν : n.Partition) :
    mapRingHom φ (ofSymmetricFunction R (DirectSum.of _ n (TauCeti.stableMsymm R ν))) =
      ofSymmetricFunction S (DirectSum.of _ n (TauCeti.stableMsymm S ν)) := by
  rw [ofSymmetricFunction_of_stableMsymm, ofSymmetricFunction_of_stableMsymm, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ mapRingHom_monomial φ α

/-- Compatibility of `baseChangeBialgEquiv R A` with `id_A ⊗ ofSymmetricFunction R` on pure
tensors $a \otimes m_\nu$. -/
theorem baseChangeBialgEquiv_map_ofSymmetricFunction_tmul {A : Type*} [CommRing A]
    [Algebra R A] (a : A) {n : ℕ} (ν : n.Partition) :
    baseChangeBialgEquiv R A
        ((Algebra.TensorProduct.map (AlgHom.id R A) (ofSymmetricFunction R).toAlgHom)
          (a ⊗ₜ[R] DirectSum.of _ n (TauCeti.stableMsymm R ν))) =
      a • ofSymmetricFunction A (DirectSum.of _ n (TauCeti.stableMsymm A ν)) := by
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, BialgHom.coe_toAlgHom,
    baseChangeBialgEquiv_tmul, mapRingHom_ofSymmetricFunction_of_stableMsymm]

/-- Inverse form of `baseChangeBialgEquiv_map_ofSymmetricFunction_tmul` on `ofSymmetricFunction A`.
-/
theorem baseChangeBialgEquiv_symm_ofSymmetricFunction {A : Type*} [CommRing A]
    [Algebra R A] {n : ℕ} (ν : n.Partition) :
    (baseChangeBialgEquiv R A).symm
        (ofSymmetricFunction A (DirectSum.of _ n (TauCeti.stableMsymm A ν))) =
      (1 : A) ⊗ₜ[R] ofSymmetricFunction R (DirectSum.of _ n (TauCeti.stableMsymm R ν)) := by
  apply EquivLike.injective (baseChangeBialgEquiv R A)
  rw [BialgEquiv.apply_symm_apply, baseChangeBialgEquiv_tmul, one_smul,
    mapRingHom_ofSymmetricFunction_of_stableMsymm]

/-- An element `z : A ⊗[R] QuasisymmetricFunction R` lies in the range of
`id_A ⊗ ofSymmetricFunction R` iff the monomial-basis coordinates of `baseChangeBialgEquiv R A z`
are permutation-invariant. -/
theorem mem_range_baseChange_ofSymmetricFunction_iff_perm {A : Type*} [CommRing A] [Algebra R A]
    (z : A ⊗[R] QuasisymmetricFunction R) :
    z ∈ Set.range
        (Algebra.TensorProduct.map (AlgHom.id R A) (ofSymmetricFunction R).toAlgHom) ↔
      ∀ α β : List ℕ+, List.Perm α β →
        coeffM α (baseChangeBialgEquiv R A z) = coeffM β (baseChangeBialgEquiv R A z) := by
  classical
  let ιA := Algebra.TensorProduct.map (AlgHom.id R A) (ofSymmetricFunction R).toAlgHom
  constructor
  · rintro ⟨w, rfl⟩ α β hperm
    suffices hmem : baseChangeBialgEquiv R A (ιA w) ∈ Set.range (ofSymmetricFunction A) from
      (mem_range_ofSymmetricFunction_iff_perm (baseChangeBialgEquiv R A (ιA w))).mp hmem α β hperm
    induction w using _root_.TensorProduct.inductionOn with
    | add u v hu hv =>
      rcases hu with ⟨x₁, hx₁⟩
      rcases hv with ⟨x₂, hx₂⟩
      exact ⟨x₁ + x₂, by simp only [map_add, hx₁, hx₂]⟩
    | tmul a s =>
      induction s using DirectSum.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add s₁ s₂ hs₁ hs₂ =>
        rcases hs₁ with ⟨x₁, hx₁⟩
        rcases hs₂ with ⟨x₂, hx₂⟩
        refine ⟨x₁ + x₂, ?_⟩
        rw [_root_.TensorProduct.tmul_add, map_add, map_add, hx₁, hx₂, map_add]
      | of n f =>
        rw [← (TauCeti.stableMsymmBasis R n).linearCombination_repr f,
          Finsupp.linearCombination_apply, Finsupp.sum, map_sum, _root_.TensorProduct.tmul_sum,
          map_sum, map_sum]
        refine Submodule.sum_mem
          (LinearMap.range (ofSymmetricFunction A).toAlgHom.toLinearMap) fun ν _ ↦ ?_
        rw [TauCeti.stableMsymmBasis_apply, DirectSum.of_smul, ← _root_.TensorProduct.smul_tmul]
        change baseChangeBialgEquiv R A
            (ιA ((((TauCeti.stableMsymmBasis R n).repr f ν) • a) ⊗ₜ[R]
              DirectSum.of _ n (TauCeti.stableMsymm R ν))) ∈
          LinearMap.range (ofSymmetricFunction A).toAlgHom.toLinearMap
        rw [baseChangeBialgEquiv_map_ofSymmetricFunction_tmul]
        exact ⟨(((TauCeti.stableMsymmBasis R n).repr f ν) • a) •
          DirectSum.of _ n (TauCeti.stableMsymm A ν), by
            rw [AlgHom.toLinearMap_apply, BialgHom.coe_toAlgHom, map_smul,
              ofSymmetricFunction_of_stableMsymm]⟩
  · intro hperm
    let g := baseChangeBialgEquiv R A z
    let S : Finset ℕ := (((basisM A).repr g).support).image NSym.compWeight
    let w : A ⊗[R] TauCeti.SymmetricFunction R :=
      ∑ n ∈ S, ∑ ν : n.Partition,
        coeffM (partitionToComp ν) g ⊗ₜ[R] DirectSum.of _ n (TauCeti.stableMsymm R ν)
    refine ⟨w, EquivLike.injective (baseChangeBialgEquiv R A) ?_⟩
    change baseChangeBialgEquiv R A (ιA w) = g
    rw [map_sum, map_sum]
    have hsum_w :
        (∑ n ∈ S, ∑ ν : n.Partition,
            baseChangeBialgEquiv R A (ιA (coeffM (partitionToComp ν) g ⊗ₜ[R]
              DirectSum.of _ n (TauCeti.stableMsymm R ν)))) =
          ∑ n ∈ S, ∑ α ∈ NSym.compsOfWeight n,
            coeffM α g • (monomial α : QuasisymmetricFunction A) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← biUnion_compsOfPartition n, Finset.sum_biUnion
        (fun μ _ ν _ hne ↦ compsOfPartition_disjoint hne)]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [baseChangeBialgEquiv_map_ofSymmetricFunction_tmul, ofSymmetricFunction_of_stableMsymm,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [hperm (partitionToComp ν) α (mem_compsOfPartition_iff_perm.mp hα).symm]
    have hrhs_g :
        (∑ n ∈ S, ∑ α ∈ NSym.compsOfWeight n,
            coeffM α g • (monomial α : QuasisymmetricFunction A)) = g := by
      rw [← Finset.sum_biUnion (fun n₁ _ n₂ _ hne ↦ by
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro α h1 h2
        exact hne ((NSym.mem_compsOfWeight_iff.mp h1).symm.trans
          (NSym.mem_compsOfWeight_iff.mp h2)))]
      conv_rhs => rw [eq_sum_coeffM_smul_monomial g]
      symm
      refine Finset.sum_subset ?_ ?_
      · intro α hα
        exact Finset.mem_biUnion.mpr ⟨NSym.compWeight α,
          Finset.mem_image_of_mem NSym.compWeight hα, NSym.mem_compsOfWeight_iff.mpr rfl⟩
      · intro α _ hnot
        rw [← basisM_repr_apply g α, Finsupp.notMem_support_iff.mp hnot, zero_smul]
    simpa only [map_sum] using hsum_w.trans hrhs_g

private lemma partitionToComp_eq_of_parts {m n : ℕ} (h : m = n) {μ : m.Partition}
    {ν : n.Partition} (hp : μ.parts = ν.parts) : partitionToComp μ = partitionToComp ν := by
  subst h; exact congrArg partitionToComp (Nat.Partition.ext hp)

private lemma directSum_of_stableMsymm_eq {m n : ℕ} (h : m = n) {μ : m.Partition}
    {ν : n.Partition} (hp : μ.parts = ν.parts) :
    DirectSum.of (fun i ↦ TauCeti.stableSymmetricSubmodule R i) m (TauCeti.stableMsymm R μ) =
      DirectSum.of _ n (TauCeti.stableMsymm R ν) := by
  subst h; congr 2; exact Nat.Partition.ext hp

/-- The extended embedding `id_A ⊗ ofSymmetricFunction R` is injective for every commutative
`R`-algebra `A`. -/
theorem baseChange_ofSymmetricFunction_injective {A : Type*} [CommRing A] [Algebra R A] :
    Function.Injective
      (Algebra.TensorProduct.map (AlgHom.id R A) (ofSymmetricFunction R).toAlgHom) := by
  let retractGrade (α : List ℕ+) : TauCeti.stableSymmetricSubmodule R (NSym.compWeight α) :=
    if α = partitionToComp (compToPartition α) then TauCeti.stableMsymm R (compToPartition α)
    else 0
  let retract : QuasisymmetricFunction R →ₗ[R] TauCeti.SymmetricFunction R :=
    (basisM R).constr R fun α ↦ DirectSum.of _ (NSym.compWeight α) (retractGrade α)
  have hretract_sym :
      retract.comp (ofSymmetricFunction R).toAlgHom.toLinearMap = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun n ↦ (TauCeti.stableMsymmBasis R n).ext fun ν ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of,
      TauCeti.stableMsymmBasis_apply, AlgHom.toLinearMap_apply]
    rw [BialgHom.coe_toAlgHom, ofSymmetricFunction_of_stableMsymm, map_sum]
    have hmem : partitionToComp ν ∈ compsOfPartition ν := partitionToComp_mem_compsOfPartition ν
    rw [Finset.sum_eq_single (partitionToComp ν)]
    · have hmon : retract (monomial (partitionToComp ν)) =
          DirectSum.of _ (NSym.compWeight (partitionToComp ν))
            (retractGrade (partitionToComp ν)) := by
        dsimp only [retract]
        rw [← basisM_apply (R := R) (partitionToComp ν), Module.Basis.constr_basis]
      rw [hmon]
      have hcond1 : partitionToComp ν =
          partitionToComp (compToPartition (partitionToComp ν)) :=
        (partitionToComp_eq_of_parts (compWeight_partitionToComp ν)
          (compToPartition_parts_partitionToComp ν)).symm
      dsimp only [retractGrade]
      rw [ite_eq_left hcond1]
      exact directSum_of_stableMsymm_eq (compWeight_partitionToComp ν)
        (compToPartition_parts_partitionToComp ν)
    · intro α hα hne
      have hmon : retract (monomial α) =
          DirectSum.of _ (NSym.compWeight α) (retractGrade α) := by
        dsimp only [retract]
        rw [← basisM_apply (R := R) α, Module.Basis.constr_basis]
      rw [hmon]
      have hw : NSym.compWeight α = n :=
        NSym.mem_compsOfWeight_iff.mp (Finset.mem_filter.mp hα).1
      have hnot : α ≠ partitionToComp (compToPartition α) := fun h1 ↦
        hne (h1.trans (partitionToComp_eq_of_parts hw (mem_compsOfPartition_iff.mp hα)))
      dsimp only [retractGrade]
      rw [ite_eq_right hnot, map_zero]
    · intro hnmem; exact absurd hmem hnmem
  have hret : ∀ w : A ⊗[R] TauCeti.SymmetricFunction R,
      (retract.lTensor A)
        ((Algebra.TensorProduct.map (AlgHom.id R A) (ofSymmetricFunction R).toAlgHom) w) = w := by
    intro w
    induction w using _root_.TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a s =>
      have hs : retract ((ofSymmetricFunction R) s) = s :=
        LinearMap.congr_fun hretract_sym s
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, BialgHom.coe_toAlgHom,
        LinearMap.lTensor_tmul, hs]
  exact Function.LeftInverse.injective hret

end BaseChange

end PaperLib.QuasisymmetricFunction
