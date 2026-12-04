module

public import PaperLib.GroupTheory.GroupAction.MonoidBurnsideRing
public import PaperLib.RepresentationTheory.BurnsideRing.Multiplication
public import Mathlib.LinearAlgebra.Basis.Basic

import Mathlib.RingTheory.Ideal.Maps

/-!
# Burnside's Ghost Injectivity Theorem, Orbit-Type Basis, and Dress–Burnside Cancellation

Building on `PaperLib.GroupTheory.GroupAction.MonoidBurnsideRing` and
`PaperLib.RepresentationTheory.BurnsideRing.Multiplication`, this module establishes conjugacy
invariance of subgroup marks, transitive orbit decomposition and coset spanning in
`PaperLib.MonoidBurnsideRing G`, subconjugacy triangularity and diagonal normalizer-index
positivity of the mark matrix, Burnside's ghost injectivity theorem, the $\mathbb{Z}$-basis indexed
by `OrbitType G`, Dress–Burnside equivariant cancellation for finite $G$-sets, and the explicit
ring isomorphism `PaperLib.MonoidBurnsideRing.equivBurnsideRing : MonoidBurnsideRing G ≃+*
BurnsideRing G`.

## Main definitions

- `PaperLib.MonoidBurnsideRing.quotientConjEquiv`: canonical $G$-equivariant bijection
  $G \mathbin{/} H \xrightarrow{\sim} G \mathbin{/} (g H g^{-1})$.
- `PaperLib.MonoidBurnsideRing.subgroupConjRep` and
  `PaperLib.MonoidBurnsideRing.subgroupConjBasis`: orbit-type coset representatives and the
  $\mathbb{Z}$-basis of `PaperLib.MonoidBurnsideRing G` indexed by `OrbitType G`.
- `PaperLib.MonoidBurnsideRing.toBurnsideRing` and
  `PaperLib.MonoidBurnsideRing.equivBurnsideRing`: explicit ring isomorphism
  `PaperLib.MonoidBurnsideRing G ≃+* BurnsideRing G` for `[Group G] [Finite G]`.

## Main results

- `PaperLib.MonoidBurnsideRing.markHom_map_conj`,
  `PaperLib.MonoidBurnsideRing.markHom_eq_of_isConjugate`,
  `PaperLib.MonoidBurnsideRing.of_quotient_map_conj`, and
  `PaperLib.MonoidBurnsideRing.of_quotient_eq_of_isConjugate`: conjugacy invariance of subgroup
  marks and homogeneous coset classes $[G \mathbin{/} H]$.
- `PaperLib.MonoidBurnsideRing.of_eq_sum_orbits`,
  `PaperLib.MonoidBurnsideRing.closure_range_of_quotient_eq_top`, and
  `PaperLib.MonoidBurnsideRing.closure_range_subgroupConjRep_eq_top`: transitive orbit
  decomposition in $B(G)$ and additive spanning by coset classes and `OrbitType G` representatives.
- `PaperLib.MonoidBurnsideRing.exists_le_conj_of_markHom_of_quotient_ne_zero`,
  `PaperLib.MonoidBurnsideRing.exists_eq_conj_of_markHom_of_quotient_ne_zero`,
  `PaperLib.MonoidBurnsideRing.markHom_of_quotient_self`, and
  `PaperLib.MonoidBurnsideRing.one_le_markHom_of_quotient_self`: subconjugacy triangularity and
  diagonal normalizer-index formula $\Phi_H([G \mathbin{/} H]) = [N_G(H) : H] \ge 1$.
- `PaperLib.MonoidBurnsideRing.linearIndependent_subgroupConjRep` and
  `PaperLib.MonoidBurnsideRing.ghostMap_injective`: Burnside's ghost injectivity theorem.
- `PaperLib.MonoidBurnsideRing.nonempty_mulActionEquiv_iff_of_eq`,
  `PaperLib.MonoidBurnsideRing.of_eq_iff_forall_natCard_fixedPoints_eq`, and
  `PaperLib.MonoidBurnsideRing.equiv_tfae`: Dress–Burnside equivariant cancellation for finite
  $G$-sets.

## References

- Andreas Dress, *A characterisation of solvable groups*, Mathematische Zeitschrift 110 (1969),
  213–217, DOI:10.1007/bf01110213.
- Tammo tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics 8, De Gruyter, 1987,
  DOI:10.1515/9783110858372.
- Jean-Pierre Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer, 1977, DOI:10.1007/978-1-4684-9458-7.
-/

public section

open scoped PaperLib.MulActionEquiv Pointwise

universe v w w'

namespace PaperLib

namespace MonoidBurnsideRing

section Group

variable {G : Type v} [Group G]

/-! ### Orbit Basis, Conjugacy Invariance, and Subconjugacy Triangularity -/

/-- Conjugating a subgroup $H \le G$ by $g \in G$ leaves its mark homomorphism invariant:
$\Phi_{g H g^{-1}} = \Phi_H$. -/
@[simp, grind =]
theorem markHom_map_conj (g : G) (H : Subgroup G) :
    markHom G (H.map (MulAut.conj g : G →* G)) = markHom G H := by
  refine ringHom_ext.{v, 0} fun X _ _ ↦ ?_
  rw [markHom_of, markHom_of]
  congr 1
  have hsmul : H.map (MulAut.conj g : G →* G) = MulAut.conj g • H :=
    (Subgroup.pointwise_smul_def (a := MulAut.conj g) H).symm
  rw [hsmul, ← MulAction.mark_def, ← MulAction.mark_def]
  exact MulAction.mark_conj H X g

/-- Conjugate subgroups define identical mark homomorphisms on `MonoidBurnsideRing G`. -/
theorem markHom_eq_of_isConjugate {H₁ H₂ : Subgroup G} (h : Subgroup.IsConjugate H₁ H₂) :
    markHom G H₁ = markHom G H₂ := by
  obtain ⟨g, rfl⟩ := Subgroup.isConjugate_iff.mp h
  have hmap : MulAut.conj g • H₁ = H₁.map (MulAut.conj g : G →* G) :=
    Subgroup.pointwise_smul_def (a := MulAut.conj g) H₁
  rw [hmap, markHom_map_conj]

/-- Right coset translation gives a canonical $G$-equivariant bijection
$G \mathbin{/} H \xrightarrow{\sim} G \mathbin{/} (g H g^{-1})$. -/
def quotientConjEquiv (g : G) (H : Subgroup G) :
    (G ⧸ H) ≃[G] (G ⧸ H.map (MulAut.conj g).toMonoidHom) where
  toFun := Quotient.map' (· * g⁻¹) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact Subgroup.mem_map.mpr ⟨a⁻¹ * b, hab, by simp [MulAut.conj_apply, mul_assoc]⟩
  invFun := Quotient.map' (· * g) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    obtain ⟨h, hh, heq⟩ := Subgroup.mem_map.mp hab
    have hab' : g * h * g⁻¹ = a⁻¹ * b := heq
    have hmem : (a * g)⁻¹ * (b * g) = h := by
      calc (a * g)⁻¹ * (b * g) = g⁻¹ * (a⁻¹ * b) * g := by group
        _ = g⁻¹ * (g * h * g⁻¹) * g := by rw [← hab']
        _ = h := by group
    exact hmem ▸ hh
  left_inv q := Quotient.inductionOn' q fun _ ↦ Quotient.sound' <| by
    rw [QuotientGroup.leftRel_apply]
    simp
  right_inv q := Quotient.inductionOn' q fun _ ↦ Quotient.sound' <| by
    rw [QuotientGroup.leftRel_apply]
    simp
  map_smul' k q := Quotient.inductionOn' q fun x ↦ by
    change QuotientGroup.mk ((k * x) * g⁻¹) = QuotientGroup.mk (k * (x * g⁻¹))
    rw [mul_assoc]

/-- Coset classes in $B(G)$ depend only on the conjugacy class of the subgroup:
$[G \mathbin{/} (g H g^{-1})] = [G \mathbin{/} H]$. -/
theorem of_quotient_map_conj [Finite G] (g : G) (H : Subgroup G) :
    of G (G ⧸ H.map (MulAut.conj g).toMonoidHom) = of G (G ⧸ H) :=
  (of_congr (quotientConjEquiv g H)).symm

/-- Conjugate subgroups of a finite group $G$ have equal coset classes in `MonoidBurnsideRing G`. -/
theorem of_quotient_eq_of_isConjugate [Finite G] {H₁ H₂ : Subgroup G}
    (h : Subgroup.IsConjugate H₁ H₂) :
    of G (G ⧸ H₁) = of G (G ⧸ H₂) := by
  obtain ⟨g, rfl⟩ := Subgroup.isConjugate_iff.mp h
  have hmap : MulAut.conj g • H₁ = H₁.map (MulAut.conj g).toMonoidHom :=
    Subgroup.pointwise_smul_def (a := MulAut.conj g) H₁
  rw [← of_congr ⟨Subgroup.quotientEquivOfEq hmap.symm,
    fun _ c ↦ Quotient.inductionOn' c fun _ ↦ rfl⟩, of_quotient_map_conj]

private noncomputable def sigmaOrbitsEquiv (X : Type w) [MulAction G X] :
    (Σ q : MulAction.orbitRel.Quotient G X, G ⧸ MulAction.stabilizer G q.out) ≃[G] X where
  toEquiv := (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X).symm
  map_smul' g := fun ⟨q, c⟩ ↦ QuotientGroup.induction_on c fun k ↦ by
    change ((MulAction.orbitEquivQuotientStabilizer G q.out).symm (g • (k : G ⧸ _)) : X) =
      g • ((MulAction.orbitEquivQuotientStabilizer G q.out).symm (k : G ⧸ _) : X)
    simp [MulAction.orbitEquivQuotientStabilizer_symm_apply, mul_smul]

/-- Transitive orbit decomposition in $B(G)$: for a finite group $G$ and any finite $G$-set $X$,
$[X] = \sum_{\mathcal{O} \in X \mathbin{/} G} [G \mathbin{/} \mathrm{Stab}_G(x_{\mathcal{O}})]$. -/
theorem of_eq_sum_orbits [Finite G] (X : Type w) [MulAction G X] [Finite X]
    [Fintype (MulAction.orbitRel.Quotient G X)] :
    of G X = ∑ q : MulAction.orbitRel.Quotient G X, of G (G ⧸ MulAction.stabilizer G q.out) := by
  rw [← of_congr (sigmaOrbitsEquiv X), of_sigma]

/-- The coset classes $\{[G \mathbin{/} H] \mid H \le G\}$ generate `MonoidBurnsideRing G` for a
finite group $G$ as an additive group. -/
theorem closure_range_of_quotient_eq_top [Finite G] :
    AddSubgroup.closure (Set.range fun H : Subgroup G ↦ of G (G ⧸ H)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨X, Y, _, _, _, _, rfl⟩ := exists_eq_of_sub_of.{v, 0} x
  have hMem : ∀ (Z : Type 0) [MulAction G Z] [Finite Z],
      of G Z ∈ AddSubgroup.closure (Set.range fun H : Subgroup G ↦ of G (G ⧸ H)) := fun Z _ _ ↦ by
    classical
    let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G Z)
    rw [of_eq_sum_orbits Z]
    exact AddSubgroup.sum_mem _ fun _ _ ↦ AddSubgroup.subset_closure ⟨_, rfl⟩
  exact sub_mem (hMem X) (hMem Y)

/-- Representative coset Burnside class $[G \mathbin{/} o.\mathrm{out}] \in B(G)$ attached to an
orbit type (conjugacy class of subgroups) $o \in \Phi(G)$. -/
noncomputable def subgroupConjRep [Finite G] (o : OrbitType G) : MonoidBurnsideRing G :=
  of G (G ⧸ o.out)

/-- Definitional formula `subgroupConjRep o = of G (G ⧸ o.out)`. -/
theorem subgroupConjRep_def [Finite G] (o : OrbitType G) :
    subgroupConjRep o = of G (G ⧸ o.out) := (rfl)

/-- On the orbit type of a subgroup `H`, `subgroupConjRep (OrbitType.mk H)` equals
`of G (G ⧸ H)`. -/
@[simp, grind =]
theorem subgroupConjRep_mk [Finite G] (H : Subgroup G) :
    subgroupConjRep (OrbitType.mk H) = of G (G ⧸ H) :=
  of_quotient_eq_of_isConjugate (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk H)))

/-- Representatives of the conjugacy classes of subgroups (`OrbitType G`) of a finite group $G$
already span `MonoidBurnsideRing G` additively. -/
theorem closure_range_subgroupConjRep_eq_top [Finite G] :
    AddSubgroup.closure (Set.range (subgroupConjRep (G := G))) = ⊤ := by
  rw [eq_top_iff, ← closure_range_of_quotient_eq_top, AddSubgroup.closure_le]
  rintro _ ⟨H, rfl⟩
  exact AddSubgroup.subset_closure ⟨OrbitType.mk H, subgroupConjRep_mk H⟩

/-- Subconjugacy triangularity of the mark matrix: if $\Phi_H([G \mathbin{/} K]) \neq 0$, then $H$
is subconjugate to $K$ ($H \le g K g^{-1}$ for some $g \in G$) and $|H| \le |K|$. -/
theorem exists_le_conj_of_markHom_of_quotient_ne_zero [Finite G] {H K : Subgroup G}
    (hne : markHom G H (of G (G ⧸ K)) ≠ 0) :
    (∃ g : G, H ≤ K.map (MulAut.conj g).toMonoidHom) ∧ Nat.card H ≤ Nat.card K := by
  rw [markHom_of, Int.natCast_ne_zero] at hne
  obtain ⟨⟨q, hq⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne)).1
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hSub : H ≤ K.map (MulAut.conj g).toMonoidHom := fun h hh ↦ by
    have hfix := hq ⟨h, hh⟩
    rw [Subgroup.smul_def, Subtype.coe_mk, MulAction.Quotient.smul_mk, smul_eq_mul,
      QuotientGroup.eq] at hfix
    have hk : g⁻¹ * h * g ∈ K := by
      simpa [mul_assoc] using K.inv_mem (by simpa [mul_assoc] using hfix : g⁻¹ * h⁻¹ * g ∈ K)
    exact Subgroup.mem_map.mpr ⟨g⁻¹ * h * g, hk, by simp [MulAut.conj_apply, mul_assoc]⟩
  exact ⟨⟨g, hSub⟩, (Subgroup.card_le_of_le hSub).trans_eq
    (Nat.card_congr ((MulAut.conj g).subgroupMap K).toEquiv.symm)⟩

/-- Equicardinal subconjugacy rigidity: if $\Phi_H([G \mathbin{/} K]) \neq 0$ and $|H| = |K|$, then
$H$ and $K$ are conjugate in $G$ and $[G \mathbin{/} K] = [G \mathbin{/} H]$ in $B(G)$. -/
theorem exists_eq_conj_of_markHom_of_quotient_ne_zero [Finite G] {H K : Subgroup G}
    (hne : markHom G H (of G (G ⧸ K)) ≠ 0) (hcard : Nat.card H = Nat.card K) :
    (∃ g : G, H = K.map (MulAut.conj g).toMonoidHom) ∧ of G (G ⧸ K) = of G (G ⧸ H) := by
  obtain ⟨⟨g, hle⟩, -⟩ := exists_le_conj_of_markHom_of_quotient_ne_zero hne
  have hCard := Nat.card_congr ((MulAut.conj g).subgroupMap K).toEquiv.symm
  have hEq : H = K.map (MulAut.conj g).toMonoidHom :=
    Subgroup.eq_of_le_of_card_ge hle (hcard.symm ▸ hCard.le)
  exact ⟨⟨g, hEq⟩, by rw [hEq, of_quotient_map_conj]⟩

/-- Diagonal mark formula: for a finite group $G$ and subgroup $H \le G$,
$\Phi_H([G \mathbin{/} H]) = [N_G(H) : H]$. -/
@[grind =]
theorem markHom_of_quotient_self [Finite G] (H : Subgroup G) :
    markHom G H (of G (G ⧸ H)) = (H.relIndex (Subgroup.normalizer (H : Set G)) : ℤ) := by
  rw [markHom_of, Subgroup.relIndex, Subgroup.index]
  congr 1
  rw [← MulAction.fixedPointsSet_eq_fixedPoints,
    MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard,
    OrbitType.subconjugateCount_self, one_mul, OrbitType.weylCard_mk]

/-- Strict diagonal positivity of the mark matrix: $\Phi_H([G \mathbin{/} H]) \ge 1$. -/
theorem one_le_markHom_of_quotient_self [Finite G] (H : Subgroup G) :
    1 ≤ markHom G H (of G (G ⧸ H)) := by
  rw [markHom_of_quotient_self, Subgroup.relIndex, Subgroup.index]
  exact Int.ofNat_le.mpr (Nat.succ_le_of_lt (Nat.card_pos (α := H.WeylGroup)))

/-! ### Burnside's Ghost Injectivity Theorem, Orbit-Type Basis, and Cancellation -/

private lemma coeffs_zero_of_sum_subgroupConjRep_in_ker [Finite G] {c : OrbitType G → ℤ}
    (hker : ∀ H : Subgroup G, markHom G H (∑ o, c o • subgroupConjRep o) = 0) :
    c = 0 := by
  classical
  by_contra hc
  have hSup : (Finset.univ.filter fun o : OrbitType G ↦ c o ≠ 0).Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun hEmp ↦ hc (funext fun o ↦ ?_)
    by_contra ho
    exact Finset.notMem_empty o (hEmp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ o, ho⟩)
  obtain ⟨o₀, ho₀Mem, hMax⟩ := Finset.exists_max_image _ (fun o ↦ Nat.card o.out) hSup
  have hco₀ : c o₀ ≠ 0 := (Finset.mem_filter.mp ho₀Mem).2
  let H := o₀.out
  have hEval := hker H
  rw [map_sum] at hEval
  have hZeroRest : ∀ o ∈ Finset.univ.erase o₀, markHom G H (c o • subgroupConjRep o) = 0 := by
    intro o hoErase
    have hne_o : o ≠ o₀ := Finset.ne_of_mem_erase hoErase
    by_cases hco : c o = 0
    · rw [hco, zero_smul, map_zero]
    · rw [map_zsmul, zsmul_eq_mul]
      suffices hMark : markHom G H (subgroupConjRep o) = 0 by rw [hMark, mul_zero]
      by_contra hMarkNe
      rw [subgroupConjRep_def] at hMarkNe
      have hLeMax := hMax o (Finset.mem_filter.mpr ⟨Finset.mem_univ o, hco⟩)
      obtain ⟨-, hGe⟩ := exists_le_conj_of_markHom_of_quotient_ne_zero hMarkNe
      obtain ⟨⟨g, hgEq⟩, -⟩ :=
        exists_eq_conj_of_markHom_of_quotient_ne_zero hMarkNe (le_antisymm hGe hLeMax)
      have hConj : Subgroup.IsConjugate o.out H :=
        Subgroup.isConjugate_iff.mpr ⟨g, (Subgroup.pointwise_smul_def (a := MulAut.conj g) _).trans
          hgEq.symm⟩
      exact hne_o ((OrbitType.mk_out o).symm.trans
        ((OrbitType.mk_eq_mk_iff.mpr hConj).trans (OrbitType.mk_out o₀)))
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ o₀),
    Finset.sum_eq_zero hZeroRest, add_zero, map_zsmul, zsmul_eq_mul, subgroupConjRep_def] at hEval
  have hDiagPos : 0 < markHom G H (of G (G ⧸ H)) :=
    lt_of_lt_of_le zero_lt_one (one_le_markHom_of_quotient_self H)
  exact hco₀ ((mul_eq_zero.mp hEval).resolve_right hDiagPos.ne')

/-- The representatives $\{[G \mathbin{/} o.\mathrm{out}]\}$ indexed by `OrbitType G` are
$\mathbb{Z}$-linearly independent in `MonoidBurnsideRing G`. -/
theorem linearIndependent_subgroupConjRep [Finite G] :
    LinearIndependent ℤ (subgroupConjRep (G := G)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact congrFun (coeffs_zero_of_sum_subgroupConjRep_in_ker fun H ↦ by rw [hc, map_zero])

/-- The $\mathbb{Z}$-basis of `MonoidBurnsideRing G` indexed by `OrbitType G` (the conjugacy
classes of subgroups of a finite group $G$). -/
noncomputable def subgroupConjBasis [Finite G] :
    Module.Basis (OrbitType G) ℤ (MonoidBurnsideRing G) :=
  Module.Basis.mk linearIndependent_subgroupConjRep <| by
    rw [← AddSubgroup.toIntSubmodule_closure, closure_range_subgroupConjRep_eq_top]
    exact le_rfl

/-- Evaluating the $\mathbb{Z}$-basis `subgroupConjBasis` at `o` yields `subgroupConjRep o`. -/
@[simp, grind =]
theorem subgroupConjBasis_apply [Finite G] (o : OrbitType G) :
    subgroupConjBasis o = subgroupConjRep o :=
  Module.Basis.mk_apply _ _ o

/-- **Burnside's Ghost Injectivity Theorem**: for any finite group $G$, the total ghost
homomorphism $\Phi_G : B(G) \to+* \prod_{H \le G} \mathbb{Z}$ is injective. -/
theorem ghostMap_injective [Finite G] : Function.Injective (ghostMap G) := by
  refine (RingHom.injective_iff_ker_eq_bot (ghostMap G)).mpr (eq_bot_iff.mpr fun x hx ↦ ?_)
  rw [RingHom.mem_ker] at hx
  have hrepr : ∑ o, subgroupConjBasis.repr x o • subgroupConjRep o = x := by
    simpa only [subgroupConjBasis_apply] using subgroupConjBasis.sum_repr x
  rw [← hrepr]
  have hc0 : ⇑(subgroupConjBasis.repr x) = 0 :=
    coeffs_zero_of_sum_subgroupConjRep_in_ker fun H ↦ by
      rw [hrepr, ← ghostMap_apply]
      exact congrFun hx H
  simp [hc0]

private lemma of_eq_sum_orbitType_multiplicity [Finite G] (X : Type w) [MulAction G X] [Finite X]
    [Fintype (MulAction.orbitRel.Quotient G X)] [DecidableEq (OrbitType G)] :
    of G X = ∑ o : OrbitType G,
      (((Finset.univ.filter fun q : MulAction.orbitRel.Quotient G X ↦
          OrbitType.mk (MulAction.stabilizer G q.out) = o).card : ℕ) : ℤ) • subgroupConjRep o := by
  rw [of_eq_sum_orbits X]
  simp_rw [fun q : MulAction.orbitRel.Quotient G X ↦
    (subgroupConjRep_mk (MulAction.stabilizer G q.out)).symm]
  rw [← Finset.sum_fiberwise Finset.univ
    (fun q : MulAction.orbitRel.Quotient G X ↦ OrbitType.mk (MulAction.stabilizer G q.out))]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ hq ↦ by rw [(Finset.mem_filter.mp hq).2],
    Finset.sum_const, natCast_zsmul]

/-- Two finite $G$-sets of a finite group $G$ are $G$-equivariantly isomorphic if and only if their
classes in `MonoidBurnsideRing G` are equal. -/
theorem nonempty_mulActionEquiv_iff_of_eq [Finite G] (X : Type w) (Y : Type w')
    [MulAction G X] [Finite X] [MulAction G Y] [Finite Y] :
    Nonempty (X ≃[G] Y) ↔ of G X = of G Y := by
  refine ⟨fun ⟨e⟩ ↦ of_congr e, fun hEq ↦ ?_⟩
  classical
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G Y)
  let cX (q : MulAction.orbitRel.Quotient G X) := OrbitType.mk (MulAction.stabilizer G q.out)
  let cY (q : MulAction.orbitRel.Quotient G Y) := OrbitType.mk (MulAction.stabilizer G q.out)
  let a (o : OrbitType G) : ℕ := (Finset.univ.filter fun q ↦ cX q = o).card
  let b (o : OrbitType G) : ℕ := (Finset.univ.filter fun q ↦ cY q = o).card
  have hSumX : of G X = ∑ o : OrbitType G, (a o : ℤ) • subgroupConjRep o :=
    of_eq_sum_orbitType_multiplicity X
  have hSumY : of G Y = ∑ o : OrbitType G, (b o : ℤ) • subgroupConjRep o :=
    of_eq_sum_orbitType_multiplicity Y
  have hLin := Fintype.linearIndependent_iff.mp linearIndependent_subgroupConjRep
    (fun o ↦ (a o : ℤ) - (b o : ℤ)) <| by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hSumX, ← hSumY, hEq, sub_self]
  have eFib (o : OrbitType G) : {q // cX q = o} ≃ {q // cY q = o} :=
    Fintype.equivOfCardEq <| by
      simpa [a, b, Fintype.card_subtype] using Int.ofNat.inj (sub_eq_zero.mp (hLin o))
  let eOrbits : MulAction.orbitRel.Quotient G X ≃ MulAction.orbitRel.Quotient G Y :=
    (Equiv.sigmaFiberEquiv cX).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv cY))
  have hConjIso : ∀ q : MulAction.orbitRel.Quotient G X,
      Nonempty ((G ⧸ MulAction.stabilizer G q.out) ≃[G]
        (G ⧸ MulAction.stabilizer G (eOrbits q).out)) := fun q ↦ by
    have hConj := Subgroup.isConjugate_symm
      (OrbitType.mk_eq_mk_iff.mp ((eFib (cX q) ⟨q, rfl⟩).2 : cY (eOrbits q) = cX q))
    obtain ⟨g, hg⟩ := Subgroup.isConjugate_iff.mp hConj
    have hMap := (Subgroup.pointwise_smul_def (a := MulAut.conj g) _).symm.trans hg
    exact ⟨MulActionEquiv.trans (quotientConjEquiv g (MulAction.stabilizer G q.out))
      ⟨Subgroup.quotientEquivOfEq hMap, fun _ c ↦ Quotient.inductionOn' c fun _ ↦ rfl⟩⟩
  let φOrbit (q : MulAction.orbitRel.Quotient G X) := (hConjIso q).some
  have eMid : (Σ q : MulAction.orbitRel.Quotient G X, G ⧸ MulAction.stabilizer G q.out) ≃[G]
      (Σ q : MulAction.orbitRel.Quotient G Y, G ⧸ MulAction.stabilizer G q.out) :=
    ⟨eOrbits.sigmaCongr fun q ↦ (φOrbit q).toEquiv,
      fun g ⟨q, c⟩ ↦ Sigma.ext rfl (heq_of_eq (map_smul (φOrbit q) g c))⟩
  exact ⟨MulActionEquiv.trans (MulActionEquiv.symm (sigmaOrbitsEquiv X))
    (MulActionEquiv.trans eMid (sigmaOrbitsEquiv Y))⟩

/-- Two finite $G$-sets of a finite group $G$ have equal Burnside classes if and only if they have
equal fixed-point counts for every subgroup $H \le G$. -/
theorem of_eq_iff_forall_natCard_fixedPoints_eq [Finite G] (X : Type w) (Y : Type w')
    [MulAction G X] [Finite X] [MulAction G Y] [Finite Y] :
    of G X = of G Y ↔
      ∀ H : Subgroup G,
        Nat.card (MulAction.fixedPoints H X) = Nat.card (MulAction.fixedPoints H Y) := by
  rw [← ghostMap_injective.eq_iff, funext_iff]
  simp

/-- **Dress–Burnside Cancellation**: for a finite group $G$ and two finite $G$-sets $X$ and $Y$,
the following three conditions are equivalent:
1. $X$ and $Y$ are $G$-equivariantly isomorphic (`Nonempty (X ≃[G] Y)`);
2. $[X] = [Y]$ in `MonoidBurnsideRing G`;
3. $|X^H| = |Y^H|$ for every subgroup $H \le G$. -/
theorem equiv_tfae [Finite G] (X : Type w) (Y : Type w')
    [MulAction G X] [Finite X] [MulAction G Y] [Finite Y] :
    List.TFAE
      [Nonempty (X ≃[G] Y),
       of G X = of G Y,
       ∀ H : Subgroup G,
         Nat.card (MulAction.fixedPoints H X) = Nat.card (MulAction.fixedPoints H Y)] := by
  tfae_have 1 ↔ 2 := nonempty_mulActionEquiv_iff_of_eq X Y
  tfae_have 2 ↔ 3 := of_eq_iff_forall_natCard_fixedPoints_eq X Y
  tfae_finish

/-! ### Explicit Ring Isomorphism with `BurnsideRing G` -/

private noncomputable def isoToBurnsideRingHom [Finite G] :
    FiniteGSetIso G →+* BurnsideRing G :=
  FiniteGSetIso.liftHom.{0}
    (fun X _ _ ↦ BurnsideRing.ofMulAction X)
    (fun _ _ _ _ _ _ e ↦ BurnsideRing.ofMulAction_congr e.toEquiv
      (MulAction.isEquivariant_iff.mpr (map_smul e)))
    (fun X _ _ ↦ BurnsideRing.ofMulAction_of_isEmpty X)
    (fun X _ _ ↦ BurnsideRing.ofMulAction_of_unique X)
    (fun X Y _ _ _ _ ↦ BurnsideRing.ofMulAction_sum X Y)
    (fun X Y _ _ _ _ ↦ BurnsideRing.ofMulAction_prod X Y)

private lemma isoToBurnsideRingHom_ofType [Finite G] (X : Type w) [MulAction G X] [Finite X] :
    isoToBurnsideRingHom (FiniteGSetIso.ofType G X) = BurnsideRing.ofMulAction X := by
  obtain ⟨Y, _, _, hY⟩ := FiniteGSetIso.exists_eq_ofType.{v, 0} (FiniteGSetIso.ofType G X)
  obtain ⟨e⟩ := FiniteGSetIso.ofType_eq_ofType_iff.mp hY
  rw [hY, isoToBurnsideRingHom, FiniteGSetIso.liftHom_ofType]
  refine BurnsideRing.totalMarkRingHom_injective (funext fun oL ↦ OrbitType.ind (fun L ↦ ?_) oL)
  change BurnsideRing.mark (OrbitType.mk L) (BurnsideRing.ofMulAction Y) =
    BurnsideRing.mark (OrbitType.mk L) (BurnsideRing.ofMulAction X)
  rw [BurnsideRing.mark_ofMulAction, BurnsideRing.mark_ofMulAction,
    MulAction.fixedPointsSet_eq_fixedPoints, MulAction.fixedPointsSet_eq_fixedPoints]
  exact congrArg Nat.cast (Nat.card_congr (MulActionEquiv.fixedPointsEquiv L.toSubmonoid e)).symm

/-- Canonical ring homomorphism `MonoidBurnsideRing G →+* BurnsideRing G` for a finite group $G$.
-/
noncomputable def toBurnsideRing [Finite G] : MonoidBurnsideRing G →+* BurnsideRing G :=
  liftRingHom isoToBurnsideRingHom

/-- `toBurnsideRing` sends `of G X` to `BurnsideRing.ofMulAction X`. -/
@[simp, grind =]
theorem toBurnsideRing_of [Finite G] (X : Type w) [MulAction G X] [Finite X] :
    toBurnsideRing (of G X) = BurnsideRing.ofMulAction X := by
  rw [toBurnsideRing, liftRingHom_of, isoToBurnsideRingHom_ofType]

/-- `toBurnsideRing` intertwines `MonoidBurnsideRing.markHom G H` with
`BurnsideRing.mark (OrbitType.mk H)`. -/
@[simp, grind =]
theorem mark_toBurnsideRing [Finite G] (H : Subgroup G) (x : MonoidBurnsideRing G) :
    BurnsideRing.mark (OrbitType.mk H) (toBurnsideRing x) = markHom G H x := by
  rw [← BurnsideRing.markRingHom_apply]
  have hExt :
      (BurnsideRing.markRingHom (OrbitType.mk H)).comp (toBurnsideRing (G := G)) =
        markHom G H := by
    refine ringHom_ext.{v, 0} fun X _ _ ↦ ?_
    rw [RingHom.comp_apply, toBurnsideRing_of, BurnsideRing.markRingHom_apply,
      BurnsideRing.mark_ofMulAction, MulAction.fixedPointsSet_eq_fixedPoints, markHom_of]
  exact DFunLike.congr_fun hExt x

private noncomputable def fromBurnsideRingFun [Finite G] (a : BurnsideRing G) :
    MonoidBurnsideRing G :=
  ∑ o : OrbitType G, a.coeff o • subgroupConjRep o

private lemma toBurnsideRing_fromBurnsideRingFun [Finite G] (a : BurnsideRing G) :
    toBurnsideRing (fromBurnsideRingFun a) = a := by
  change toBurnsideRing (∑ o : OrbitType G, a.coeff o • subgroupConjRep o) = a
  rw [map_sum]
  have hTerm : ∀ o : OrbitType G,
      toBurnsideRing (a.coeff o • subgroupConjRep o) = a.coeff o • BurnsideRing.basis o := fun o ↦
    by rw [map_zsmul, subgroupConjRep_def, toBurnsideRing_of, BurnsideRing.ofMulAction_quotient,
      OrbitType.mk_out]
  simp_rw [hTerm]
  exact BurnsideRing.sum_coeff_smul_basis a

variable (G) in
/-- Explicit ring isomorphism `MonoidBurnsideRing G ≃+* BurnsideRing G` for any finite group $G$,
sending `MonoidBurnsideRing.of G X` to `BurnsideRing.ofMulAction X` and intertwining subgroup mark
homomorphisms with `BurnsideRing.markRingHom`. -/
noncomputable def equivBurnsideRing [Finite G] :
    MonoidBurnsideRing G ≃+* BurnsideRing G :=
  RingEquiv.ofBijective (toBurnsideRing (G := G))
    ⟨fun x y hxy ↦ ghostMap_injective <| funext fun H ↦ by
        rw [ghostMap_apply, ghostMap_apply, ← mark_toBurnsideRing, ← mark_toBurnsideRing, hxy],
     fun a ↦ ⟨fromBurnsideRingFun a, toBurnsideRing_fromBurnsideRingFun a⟩⟩

variable (G) in
/-- The underlying ring homomorphism of `equivBurnsideRing G` is `toBurnsideRing`. -/
theorem equivBurnsideRing_def [Finite G] :
    (equivBurnsideRing G).toRingHom = toBurnsideRing (G := G) := (rfl)

/-- `equivBurnsideRing G` sends `of G X` to `BurnsideRing.ofMulAction X`. -/
@[simp, grind =]
theorem equivBurnsideRing_of [Finite G] (X : Type w) [MulAction G X] [Finite X] :
    equivBurnsideRing G (of G X) = BurnsideRing.ofMulAction X :=
  toBurnsideRing_of X

/-- `(equivBurnsideRing G).symm` sends `BurnsideRing.basis o` to `subgroupConjRep o`. -/
@[simp, grind =]
theorem equivBurnsideRing_symm_basis [Finite G] (o : OrbitType G) :
    (equivBurnsideRing G).symm (BurnsideRing.basis o) = subgroupConjRep o :=
  (equivBurnsideRing G).injective <| by
    rw [RingEquiv.apply_symm_apply, subgroupConjRep_def, equivBurnsideRing_of,
      BurnsideRing.ofMulAction_quotient, OrbitType.mk_out]

/-- `(equivBurnsideRing G).symm` sends `BurnsideRing.ofMulAction X` to `of G X`. -/
@[simp, grind =]
theorem equivBurnsideRing_symm_ofMulAction [Finite G] (X : Type w) [MulAction G X] [Finite X] :
    (equivBurnsideRing G).symm (BurnsideRing.ofMulAction X) = of G X :=
  (equivBurnsideRing G).injective <| by rw [RingEquiv.apply_symm_apply, equivBurnsideRing_of]

/-- `equivBurnsideRing G` intertwines `markHom G H` with `BurnsideRing.mark (OrbitType.mk H)`. -/
@[simp, grind =]
theorem mark_equivBurnsideRing [Finite G] (H : Subgroup G) (x : MonoidBurnsideRing G) :
    BurnsideRing.mark (OrbitType.mk H) (equivBurnsideRing G x) = markHom G H x :=
  mark_toBurnsideRing H x

/-- Intertwining of `MonoidBurnsideRing.markHom` with `BurnsideRing.markRingHom` across
`MonoidBurnsideRing.equivBurnsideRing`. -/
@[grind =]
theorem markRingHom_equivBurnsideRing [Finite G] (H : Subgroup G) (x : MonoidBurnsideRing G) :
    BurnsideRing.markRingHom (OrbitType.mk H) (equivBurnsideRing G x) = markHom G H x :=
  mark_toBurnsideRing H x

/-- `(equivBurnsideRing G).symm` intertwines `BurnsideRing.markRingHom (OrbitType.mk H)` with
`markHom G H`. -/
@[simp, grind =]
theorem markHom_equivBurnsideRing_symm [Finite G] (H : Subgroup G) (a : BurnsideRing G) :
    markHom G H ((equivBurnsideRing G).symm a) = BurnsideRing.markRingHom (OrbitType.mk H) a := by
  rw [← markRingHom_equivBurnsideRing, RingEquiv.apply_symm_apply]

end Group

end MonoidBurnsideRing

end PaperLib
