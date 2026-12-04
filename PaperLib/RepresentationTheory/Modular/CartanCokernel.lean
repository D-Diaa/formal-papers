/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RepresentationTheory.GrothendieckGroup.CartanMatrix
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Finrank

import PaperLib.RepresentationTheory.GrothendieckGroup.ProjectiveIdeal.Artin
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.PGroup
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Projective Module Dimension Divisibility and the Cartan Homomorphism Cokernel

For a finite group $G$, a prime $p$, and a field $k$ of characteristic $p$, this module develops
Serre's structural theory of finitely generated projective $k[G]$-modules and the cokernel of the
Cartan homomorphism $c : K_0(\mathrm{proj}\,k[G]) \to G_0(k[G])$, proved unconditionally under
standard Lean axioms:

1. **Noncommutative $p$-group algebra locality**: for every (possibly non-abelian) finite $p$-group
   $P$, the Jacobson radical of $k[P]$ coincides with the augmentation ideal, the augmentation
   $\varepsilon : k[P] \to k$ is a local ring homomorphism, and $k[P]$ is a local ring.
2. **Freeness of projective $k[P]$-modules**: every finitely generated projective $k[P]$-module $E$
   is free over $k[P]$ of rank $\dim_k(E / J(k[P]) E)$, so $|P| \mid \dim_k E$.
3. **Subgroup restriction and Sylow $p$-power divisibility**: restricting any projective
   $R[G]$-module along $R[H] \hookrightarrow R[G]$ preserves projectivity via the coset basis; in
   characteristic $p$, restricting a finitely generated projective $k[G]$-module $E$ to a Sylow
   $p$-subgroup $H \le G$ yields a free $k[H]$-module, whence $|G|_p = |H| \mid \dim_k E$.
4. **The Cartan cokernel homomorphism, determinant divisibility, and $p$-group isomorphism**:
   virtual $k$-dimension modulo $|G|_p$ vanishes on $\mathrm{im}(c)$ and induces a surjective
   additive homomorphism
   $\delta : G_0(k[G]) / \mathrm{im}(c) \twoheadrightarrow \mathbb{Z}/|G|_p\mathbb{Z}$
   sending $\overline{[M]} \mapsto (\dim_k M \bmod |G|_p)$ and $\overline{1} \mapsto 1$.
   Consequently, $p^{v_p(|G|)-1} \cdot 1 \notin \mathrm{im}(c)$ whenever $p \mid |G|$, $c$ is
   surjective (equivalently bijective) iff $p \nmid |G|$,
   $|G|_p \mid \mathrm{exp}(\mathrm{coker}(c))$ and $|G|_p \mid \det(C)$ for every Cartan matrix $C$
   of $k[G]$, and for every finite $p$-group $P$, $k[P]$ is the unique indecomposable projective,
   $\mathrm{im}(c_{k[P]}) = \mathbb{Z} \cdot |P|$, and
   $\mathrm{coker}(c_{k[P]}) \simeq_+ \mathbb{Z}/|P|\mathbb{Z}$.
5. **Concrete nontrivial witnesses**: explicit verification on $C_2$ over $\mathbb{F}_2$, on the
   non-abelian group $S_3$ over $\mathbb{F}_2$, and the coprime contrast $C_2$ over $\mathbb{F}_3$.

## Main definitions

* `TauCeti.cartanCokerDimHom`: virtual $k$-dimension modulo $|G|_p$ descended to an additive
  homomorphism `coker(cartanMap k[G]) →+ ZMod (ordProj[p] (Nat.card G))`.
* `TauCeti.pGroupCartanCokerEquiv`: canonical additive group isomorphism
  `coker(cartanMap k[P]) ≃+ ZMod (Nat.card P)` for any finite $p$-group $P$ in characteristic $p$.

## Main results

* `MonoidAlgebra.jacobson_eq_ker_augmentation_of_isPGroup`,
  `MonoidAlgebra.isLocalHom_augmentation_of_isPGroup`,
  `MonoidAlgebra.isLocalRing_of_isPGroup_field`: Jacobson radical, local augmentation, and
  locality of $k[P]$ for any (possibly non-abelian) finite $p$-group $P$ in characteristic $p$.
* `Module.nonempty_linearEquiv_pi_finrank_quotient_of_projective_of_isPGroup`,
  `Module.exists_linearEquiv_pi_of_projective_of_isPGroup`, `Module.free_of_projective_of_isPGroup`,
  `Module.finrank_eq_finrank_quotient_jacobson_mul_natCard_of_projective_of_isPGroup`,
  `Module.natCard_dvd_finrank_of_projective_of_isPGroup`: freeness and $|P|$-divisibility of
  finitely generated projective $k[P]$-modules.
* `Module.projective_compHom_mapDomain_subtype`, `Module.free_sylow_of_projective`,
  `Module.natCard_sylow_dvd_finrank_of_projective`, `Module.ordProj_dvd_finrank_of_projective`,
  `Module.pow_dvd_finrank_of_projective`: subgroup restriction of projectives and Serre's Sylow
  $p$-power dimension divisibility $|G|_p \mid \dim_k E$.
* `TauCeti.ordProj_dvd_finrankK0_cartanMap`, `TauCeti.ordProj_dvd_finrankK0_of_mem_range_cartanMap`,
  `TauCeti.cartanCokerDimHom_surjective`, `TauCeti.ordProj_dvd_of_zsmul_one_mem_range_cartanMap`,
  `TauCeti.ordProj_dvd_of_nsmul_one_mem_range_cartanMap`,
  `TauCeti.pow_sub_one_nsmul_one_notMem_range_cartanMap`,
  `TauCeti.one_notMem_range_cartanMap_of_dvd_natCard`,
  `TauCeti.cartanMap_groupAlgebra_surjective_iff_not_dvd_natCard`,
  `TauCeti.cartanMap_groupAlgebra_bijective_iff_not_dvd_natCard`: Cartan cokernel homomorphism,
  sharp non-membership, and exact surjectivity/bijectivity criterion.
* `TauCeti.ordProj_dvd_of_forall_zsmul_cartanCoker_eq_zero`,
  `TauCeti.exponent_cartanCoker_dvd_natCard`, `TauCeti.exponent_cartanCoker_ne_zero`,
  `TauCeti.ordProj_dvd_exponent_cartanCoker`, `TauCeti.ordProj_dvd_det_cartanMatrix`: cokernel
  exponent bounds and $|G|_p \mid \det(C)$ for every Cartan matrix $C$.
* `TauCeti.isExhaustiveIndecomposableProjectiveFamily_regular_of_isPGroup`,
  `TauCeti.range_cartanMap_eq_zmultiples_natCard_of_isPGroup`,
  `TauCeti.exponent_cartanCoker_eq_natCard_of_isPGroup`: unique indecomposable projective, Cartan
  image, and exact cokernel exponent $|P|$ for finite $p$-groups.
* `TauCeti.two_dvd_finrank_of_projective_cyclicTwo`,
  `TauCeti.cartanCokerDimHom_cyclicTwo_surjective`, `TauCeti.one_notMem_range_cartanMap_cyclicTwo`,
  `TauCeti.two_dvd_finrank_of_projective_permFinThree`,
  `TauCeti.cartanCokerDimHom_permFinThree_surjective`,
  `TauCeti.not_surjective_cartanMap_permFinThree`,
  `TauCeti.bijective_cartanMap_cyclicTwo_zmodThree`: concrete modular and coprime witnesses on
  $C_2$ and $S_3$.

## References

* J.-P. Serre, *Linear Representations of Finite Groups* (1977), Graduate Texts in Mathematics 42,
  Springer-Verlag, New York, Chapters 14--16, doi:10.1007/978-1-4684-9458-7.
* C. W. Curtis and I. Reiner, *Methods of Representation Theory* (1981), John Wiley & Sons.
* D. J. Benson, *Representations and Cohomology* (1991), Cambridge University Press,
  doi:10.1017/cbo9780511623615.
* T. Y. Lam, *Lectures on Modules and Rings* (1999), Graduate Texts in Mathematics 189,
  Springer-Verlag, New York, Chapters 2 and 7, doi:10.1007/978-1-4612-0525-8.
* S. Lang, *Algebra* (2002), 3rd ed., Graduate Texts in Mathematics 211, Springer-Verlag,
  New York, Chapters I, XVII, and XVIII, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* C. A. Weibel, *The K-book: an introduction to algebraic K-theory* (2013), Graduate Studies in
  Mathematics 145, American Mathematical Society, Chapter II, Sections 2 and 6,
  ISBN 978-0-8218-9132-2.

## Tags

modular representation theory, projective module, Sylow subgroup, p-group algebra,
Jacobson radical, Cartan homomorphism, Cartan matrix, Grothendieck group
-/

public section

open scoped MonoidAlgebra

/-! ### 1. Jacobson radical and locality of finite $p$-group algebras in characteristic $p$ -/

namespace MonoidAlgebra

private lemma smul_asModule_trivial {k P : Type*} [Field k] [Group P]
    (x : k[P]) (v : (Representation.trivial k P k).asModule) :
    x • v = (MonoidAlgebra.augmentation k P x) • v := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_smul, map_add, add_smul, hx, hy]
  | single g c =>
    rw [MonoidAlgebra.augmentation_single]
    apply (Representation.trivial k P k).asModuleEquiv.injective
    rw [Representation.asModuleEquiv_map_smul, map_smul, Representation.asAlgebraHom_single,
      LinearMap.smul_apply, Representation.trivial_apply]

section PGroupLocal

variable {k P : Type*} [Field k] [Group P] [Finite P]

/-- For any (possibly non-abelian) finite $p$-group $P$ and field $k$ of characteristic $p$, the
Jacobson radical of $k[P]$ equals the kernel of the augmentation homomorphism $k[P] \to k$. -/
theorem jacobson_eq_ker_augmentation_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p]
    (hP : IsPGroup p P) :
    Ring.jacobson k[P] = RingHom.ker (MonoidAlgebra.augmentation k P) := by
  refine le_antisymm ?_ ?_
  · -- Step 1: `ker(augmentation)` is maximal since `augmentation` surjects onto `k`.
    have hsurj : Function.Surjective (MonoidAlgebra.augmentation k P) :=
      fun c ↦ ⟨MonoidAlgebra.single 1 c, MonoidAlgebra.augmentation_single k 1 c⟩
    have hmax : (RingHom.ker (MonoidAlgebra.augmentation k P)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ hsurj
    rw [← Ideal.jacobson_bot]
    exact sInf_le ⟨bot_le, hmax⟩
  · -- Step 2: Every maximal ideal `M` gives a simple module isomorphic to the trivial module.
    intro x hx
    rw [← Ideal.jacobson_bot]
    refine Ideal.mem_sInf.mpr ?_
    rintro M ⟨-, hM⟩
    have : IsSimpleModule k[P] (k[P] ⧸ M) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM)
    obtain ⟨e⟩ := TauCeti.nonempty_linearEquiv_trivial_of_isPGroup (k := k) p hP (k[P] ⧸ M)
    have h0 : e (x • (Submodule.Quotient.mk (1 : k[P]) : k[P] ⧸ M)) = 0 := by
      rw [map_smul, smul_asModule_trivial, RingHom.mem_ker.mp hx, zero_smul]
    have h1 : x • (Submodule.Quotient.mk (1 : k[P]) : k[P] ⧸ M) = 0 :=
      e.injective (by rw [h0, map_zero])
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at h1
    exact (Submodule.Quotient.mk_eq_zero M).mp h1

/-- For any (possibly non-abelian) finite $p$-group $P$ and field $k$ of characteristic $p$, the
augmentation $k[P] \to k$ is a local ring homomorphism. -/
theorem isLocalHom_augmentation_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p]
    (hP : IsPGroup p P) :
    IsLocalHom (MonoidAlgebra.augmentation k P) := by
  refine ⟨fun x hx ↦ ?_⟩
  set c : k := (MonoidAlgebra.augmentation k P x)⁻¹
  have hc_mul : c * MonoidAlgebra.augmentation k P x = 1 := inv_mul_cancel₀ hx.ne_zero
  have hy_mem : MonoidAlgebra.single (1 : P) c * x - 1 ∈ Ring.jacobson k[P] := by
    rw [jacobson_eq_ker_augmentation_of_isPGroup p hP, RingHom.mem_ker, map_sub, map_mul,
      MonoidAlgebra.augmentation_single, map_one, hc_mul, sub_self]
  have hunit_cx : IsUnit (MonoidAlgebra.single (1 : P) c * x) := by
    have h := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hy_mem) 1
    simpa only [one_mul, add_sub_cancel] using h
  have hunit_a : IsUnit (MonoidAlgebra.single (1 : P) (MonoidAlgebra.augmentation k P x)) :=
    ⟨⟨MonoidAlgebra.single 1 (MonoidAlgebra.augmentation k P x),
      MonoidAlgebra.single 1 c,
      by rw [MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel₀ hx.ne_zero, one_def],
      by rw [MonoidAlgebra.single_mul_single, one_mul, hc_mul, one_def]⟩, rfl⟩
  have hmul : MonoidAlgebra.single (1 : P) (MonoidAlgebra.augmentation k P x) *
      (MonoidAlgebra.single (1 : P) c * x) = x := by
    rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel₀ hx.ne_zero,
      ← one_def, one_mul]
  exact hmul ▸ hunit_a.mul hunit_cx

/-- **Noncommutative $p$-group algebra locality**: for any (possibly non-abelian) finite $p$-group
$P$ and field $k$ of characteristic $p$, the group algebra $k[P]$ is a local ring. -/
theorem isLocalRing_of_isPGroup_field (p : ℕ) [Fact p.Prime] [CharP k p] (hP : IsPGroup p P) :
    IsLocalRing k[P] :=
  have := isLocalHom_augmentation_of_isPGroup (k := k) p hP
  (MonoidAlgebra.augmentation k P).domain_isLocalRing

end PGroupLocal

end MonoidAlgebra

/-! ### 2. Freeness of finitely generated projective $k[P]$-modules and Sylow divisibility -/

namespace Module

private lemma isScalarTower_compHom_algebraMap {k G E : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid E] [Module k[G] E] :
    let _ := Module.compHom E (algebraMap k k[G])
    IsScalarTower k k[G] E :=
  let _ : Module k E := Module.compHom E (algebraMap k k[G])
  ⟨fun c a e ↦ by
    change (c • a) • e = algebraMap k k[G] c • (a • e)
    rw [Algebra.smul_def, mul_smul]⟩

section PGroupProjectiveFree

variable {k P E : Type*} [Field k] [Group P] [Finite P] [AddCommGroup E] [Module k[P] E]

private lemma smul_quotient_jacobson_eq_augmentation_smul (p : ℕ) [Fact p.Prime] [CharP k p]
    (hP : IsPGroup p P) [Module k E] [IsScalarTower k k[P] E]
    (a : k[P]) (q : E ⧸ Ring.jacobson k[P] • (⊤ : Submodule k[P] E)) :
    a • q = MonoidAlgebra.augmentation k P a • q := by
  induction q using Submodule.Quotient.induction_on with
  | H e =>
    have hdiff : a - algebraMap k k[P] (MonoidAlgebra.augmentation k P a) ∈
        Ring.jacobson k[P] := by
      rw [MonoidAlgebra.jacobson_eq_ker_augmentation_of_isPGroup p hP, RingHom.mem_ker, map_sub,
        Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
        smul_eq_mul, mul_one, MonoidAlgebra.augmentation_single, sub_self]
    have hmem : a • e - MonoidAlgebra.augmentation k P a • e ∈
        Ring.jacobson k[P] • (⊤ : Submodule k[P] E) := by
      rw [← algebraMap_smul k[P], ← sub_smul]
      exact Submodule.smul_mem_smul hdiff Submodule.mem_top
    rw [← sub_eq_zero]
    change Submodule.Quotient.mk (a • e - MonoidAlgebra.augmentation k P a • e) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr hmem

/-- **Explicit-rank freeness of projective $k[P]$-modules**: for any (possibly non-abelian) finite
$p$-group $P$ and field $k$ of characteristic $p$, every finitely generated projective
$k[P]$-module $E$ is isomorphic over $k[P]$ to `Fin r → k[P]` where
`r = Module.finrank k (E ⧸ Ring.jacobson k[P] • (⊤ : Submodule k[P] E))`. -/
theorem nonempty_linearEquiv_pi_finrank_quotient_of_projective_of_isPGroup
    (p : ℕ) [Fact p.Prime] [CharP k p] (hP : IsPGroup p P)
    [Module k E] [IsScalarTower k k[P] E] [Module.Finite k[P] E] [Module.Projective k[P] E] :
    Nonempty (E ≃ₗ[k[P]]
      (Fin (Module.finrank k (E ⧸ Ring.jacobson k[P] • (⊤ : Submodule k[P] E))) → k[P])) := by
  -- Step 1: Since `k[P]` is Artinian, `J := Ring.jacobson k[P]` is nilpotent, so `E ⧸ J•⊤` gives
  -- a projective cover of `Q := E ⧸ J•⊤`.
  let J : Ideal k[P] := Ring.jacobson k[P]
  let Q := E ⧸ J • (⊤ : Submodule k[P] E)
  let : IsArtinianRing k[P] := IsArtinianRing.of_finite k k[P]
  have hJnilp : IsNilpotent J := IsSemiprimaryRing.isNilpotent
  have hcovE : TauCeti.IsProjectiveCover (J • (⊤ : Submodule k[P] E)).mkQ :=
    TauCeti.isProjectiveCover_mkQ_smul_top_of_isNilpotent hJnilp
  -- Step 2: Lift a `k`-basis of `Q` to a surjective `k[P]`-linear map `g : (Fin r → k[P]) → Q`
  -- with superfluous kernel contained in `J • ⊤`.
  have : Module.Finite k E := Module.Finite.trans k[P] E
  have : Module.Finite k Q := Module.Finite.of_surjective
    ((J • (⊤ : Submodule k[P] E)).mkQ.restrictScalars k) (Submodule.mkQ_surjective _)
  let b := Module.finBasis k Q
  let r : ℕ := Module.finrank k Q
  let g : (Fin r → k[P]) →ₗ[k[P]] Q := Fintype.linearCombination k[P] b
  have hg_surj : Function.Surjective g := by
    intro q
    refine ⟨fun i ↦ algebraMap k k[P] (b.repr q i), ?_⟩
    simp only [g, Fintype.linearCombination_apply, algebraMap_smul]
    exact b.sum_repr q
  have hg_ker : LinearMap.ker g ≤ J • (⊤ : Submodule k[P] (Fin r → k[P])) := by
    intro x hx
    have hsum : ∑ i : Fin r, MonoidAlgebra.augmentation k P (x i) • b i = 0 := by
      have hx0 : ∑ i : Fin r, x i • b i = 0 := by
        simpa only [g, Fintype.linearCombination_apply] using LinearMap.mem_ker.mp hx
      simpa only [smul_quotient_jacobson_eq_augmentation_smul p hP] using hx0
    have hcoeff := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hxi : x i ∈ J := by
      dsimp only [J]
      rw [MonoidAlgebra.jacobson_eq_ker_augmentation_of_isPGroup p hP, RingHom.mem_ker]
      exact hcoeff i
    exact Submodule.smul_mem_smul hxi Submodule.mem_top
  -- Step 3: Uniqueness of projective covers yields `E ≃ₗ[k[P]] (Fin r → k[P])`.
  have hcovFree : TauCeti.IsProjectiveCover g :=
    ⟨inferInstance, hg_surj, (TauCeti.isSuperfluous_smul_top_of_isNilpotent hJnilp).mono hg_ker⟩
  obtain ⟨e, -⟩ := hcovE.exists_linearEquiv hcovFree
  exact ⟨e⟩

/-- **Finitely generated projective $k[P]$-modules are free of finite rank**: for any (possibly
non-abelian) finite $p$-group $P$ and field $k$ of characteristic $p$, every finitely generated
projective $k[P]$-module $E$ is isomorphic to `Fin r → k[P]` for some `r : ℕ`. -/
theorem exists_linearEquiv_pi_of_projective_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p]
    (hP : IsPGroup p P) [Module.Finite k[P] E] [Module.Projective k[P] E] :
    ∃ r : ℕ, Nonempty (E ≃ₗ[k[P]] (Fin r → k[P])) := by
  let : Module k E := Module.compHom E (algebraMap k k[P])
  have : IsScalarTower k k[P] E := isScalarTower_compHom_algebraMap
  exact ⟨_, nonempty_linearEquiv_pi_finrank_quotient_of_projective_of_isPGroup p hP⟩

/-- Every finitely generated projective module over the group algebra $k[P]$ of a (possibly
non-abelian) finite $p$-group $P$ in characteristic $p$ is free over $k[P]$. -/
theorem free_of_projective_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p] (hP : IsPGroup p P)
    [Module.Finite k[P] E] [Module.Projective k[P] E] :
    Module.Free k[P] E := by
  obtain ⟨_, ⟨e⟩⟩ := exists_linearEquiv_pi_of_projective_of_isPGroup (k := k) (E := E) p hP
  exact Module.Free.of_equiv e.symm

/-- For a finitely generated projective $k[P]$-module $E$ over a finite $p$-group $P$ in
characteristic $p$, $\dim_k E = \dim_k(E / J(k[P]) E) \cdot |P|$. -/
theorem finrank_eq_finrank_quotient_jacobson_mul_natCard_of_projective_of_isPGroup
    (p : ℕ) [Fact p.Prime] [CharP k p] (hP : IsPGroup p P) [Module k E] [IsScalarTower k k[P] E]
    [Module.Finite k[P] E] [Module.Projective k[P] E] :
    Module.finrank k E =
      Module.finrank k (E ⧸ Ring.jacobson k[P] • (⊤ : Submodule k[P] E)) * Nat.card P := by
  obtain ⟨e⟩ :=
    nonempty_linearEquiv_pi_finrank_quotient_of_projective_of_isPGroup (k := k) (E := E) p hP
  rw [(e.restrictScalars k).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis P k)]

/-- For a finitely generated projective $k[P]$-module $E$ over a finite $p$-group $P$ in
characteristic $p$, $|P| \mid \dim_k E$. -/
theorem natCard_dvd_finrank_of_projective_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p]
    (hP : IsPGroup p P) [Module k E] [IsScalarTower k k[P] E]
    [Module.Finite k[P] E] [Module.Projective k[P] E] :
    Nat.card P ∣ Module.finrank k E :=
  ⟨_, (finrank_eq_finrank_quotient_jacobson_mul_natCard_of_projective_of_isPGroup p hP).trans
    (mul_comm _ _)⟩

end PGroupProjectiveFree

section SubgroupAndSylow

/-- **Restriction of a projective module to a subgroup**: for any semiring $R$, group $G$, and
subgroup $H \le G$, restricting a projective $R[G]$-module along $R[H] \hookrightarrow R[G]$
produces a projective $R[H]$-module. -/
theorem projective_compHom_mapDomain_subtype {R G E : Type*} [Semiring R] [Group G]
    (H : Subgroup G) [AddCommMonoid E] [Module R[G] E] [Module.Projective R[G] E] :
    let _ := Module.compHom E (MonoidAlgebra.mapDomainRingHom R H.subtype)
    Module.Projective R[H] E := by
  let _ : Module R[H] E := Module.compHom E (MonoidAlgebra.mapDomainRingHom R H.subtype)
  let _ : Module R[H] R[G] := (MonoidAlgebra.mapDomainRingHom R H.subtype).toModule
  have : IsScalarTower R[H] R[G] R[G] := ⟨fun a x y ↦ mul_assoc _ x y⟩
  have : IsScalarTower R[H] R[G] E := ⟨fun a x e ↦
    mul_smul (MonoidAlgebra.mapDomainRingHom R H.subtype a) x e⟩
  have : Module.Free R[H] R[G] :=
    Module.Free.of_basis (TauCeti.MonoidAlgebra.basisCosets R H.subtype H.subtype_injective)
  exact Module.Projective.trans R[H] R[G] E

private lemma isScalarTower_compHom_mapDomain {k G E : Type*} [Field k] [Group G]
    (H : Subgroup G) [AddCommGroup E] [Module k[G] E] [Module k E] [IsScalarTower k k[G] E] :
    let _ := Module.compHom E (MonoidAlgebra.mapDomainRingHom k H.subtype)
    IsScalarTower k k[H] E := by
  let _ : Module k[H] E := Module.compHom E (MonoidAlgebra.mapDomainRingHom k H.subtype)
  refine ⟨fun c a e ↦ ?_⟩
  change MonoidAlgebra.mapDomainRingHom k H.subtype (c • a) • e =
    c • (MonoidAlgebra.mapDomainRingHom k H.subtype a • e)
  rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_smul,
    ← MonoidAlgebra.mapDomainRingHom_apply, smul_assoc]

variable {k G E : Type*} [Field k] [Group G] [Finite G] [AddCommGroup E] [Module k[G] E]

/-- **Sylow $p$-subgroup freeness of projective $k[G]$-modules**: in characteristic $p$, every
finitely generated projective $k[G]$-module is free upon restriction to any Sylow $p$-subgroup
$H \le G$. -/
theorem free_sylow_of_projective {p : ℕ} [Fact p.Prime] [CharP k p] (H : Sylow p G)
    [Module.Finite k[G] E] [Module.Projective k[G] E] :
    let _ := Module.compHom E (MonoidAlgebra.mapDomainRingHom k H.toSubgroup.subtype)
    Module.Free k[H] E := by
  let _ : Module k[H] E := Module.compHom E (MonoidAlgebra.mapDomainRingHom k H.toSubgroup.subtype)
  have : Module.Projective k[H] E := projective_compHom_mapDomain_subtype H.toSubgroup
  let _ : Module k E := Module.compHom E (algebraMap k k[G])
  have : IsScalarTower k k[G] E := isScalarTower_compHom_algebraMap
  have : IsScalarTower k k[H] E := isScalarTower_compHom_mapDomain H.toSubgroup
  have : Module.Finite k E := Module.Finite.trans k[G] E
  have : Module.Finite k[H] E := Module.Finite.of_restrictScalars_finite k k[H] E
  exact free_of_projective_of_isPGroup (k := k) p H.isPGroup

/-- **Sylow order divisibility of projective dimensions**: for a Sylow $p$-subgroup $H \le G$ and
any finitely generated projective $k[G]$-module $E$ in characteristic $p$, $|H| \mid \dim_k E$. -/
theorem natCard_sylow_dvd_finrank_of_projective {p : ℕ} [Fact p.Prime] [CharP k p] (H : Sylow p G)
    [Module k E] [IsScalarTower k k[G] E] [Module.Finite k[G] E] [Module.Projective k[G] E] :
    Nat.card H ∣ Module.finrank k E := by
  let _ : Module k[H] E := Module.compHom E (MonoidAlgebra.mapDomainRingHom k H.toSubgroup.subtype)
  have : Module.Projective k[H] E := projective_compHom_mapDomain_subtype H.toSubgroup
  have : IsScalarTower k k[H] E := isScalarTower_compHom_mapDomain H.toSubgroup
  have : Module.Finite k E := Module.Finite.trans k[G] E
  have : Module.Finite k[H] E := Module.Finite.of_restrictScalars_finite k k[H] E
  exact natCard_dvd_finrank_of_projective_of_isPGroup p H.isPGroup

/-- **Serre's projective dimension divisibility theorem**: over a field $k$ of characteristic $p$,
the $p$-part $|G|_p = \mathrm{ordProj}[p]\,|G|$ divides $\dim_k E$ for every finitely generated
projective $k[G]$-module $E$. -/
theorem ordProj_dvd_finrank_of_projective (p : ℕ) [Fact p.Prime] [CharP k p]
    [Module k E] [IsScalarTower k k[G] E] [Module.Finite k[G] E] [Module.Projective k[G] E] :
    ordProj[p] (Nat.card G) ∣ Module.finrank k E := by
  obtain ⟨H⟩ := Sylow.nonempty (p := p) (G := G)
  have hcard : Nat.card H = ordProj[p] (Nat.card G) := H.card_eq_multiplicity
  rw [← hcard]
  exact natCard_sylow_dvd_finrank_of_projective H

/-- Every prime power $p^n$ dividing $|G|$ divides $\dim_k E$ for every finitely generated
projective $k[G]$-module $E$ in characteristic $p$. -/
theorem pow_dvd_finrank_of_projective {p n : ℕ} [Fact p.Prime] [CharP k p]
    (hdvd : p ^ n ∣ Nat.card G) [Module k E] [IsScalarTower k k[G] E]
    [Module.Finite k[G] E] [Module.Projective k[G] E] :
    p ^ n ∣ Module.finrank k E := by
  have hle : n ≤ (Nat.card G).factorization p :=
    ((Fact.out : p.Prime).pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
  exact (Nat.pow_dvd_pow p hle).trans (ordProj_dvd_finrank_of_projective p)

end SubgroupAndSylow

end Module

/-! ### 3. The Cartan homomorphism cokernel, determinant divisibility, and $p$-groups -/

namespace TauCeti

open CategoryTheory
open scoped _root_.MonoidAlgebra ModuleCat

universe u v

section CartanCokernel

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- Every virtual projective class in the image of `cartanMap k[G]` has virtual $k$-dimension
divisible by the $p$-part $|G|_p$ in characteristic $p$. -/
theorem ordProj_dvd_finrankK0_cartanMap (p : ℕ) [Fact p.Prime] [CharP k p]
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    (ordProj[p] (Nat.card G) : ℤ) ∣ finrankK0 k k[G] (cartanMap k[G] u) := by
  induction u using ExactK0.induction_on with
  | zero => simp
  | of X =>
    rw [cartanMap_of, finrankK0_of]
    obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp X.property
    exact Int.natCast_dvd_natCast.mpr (Module.ordProj_dvd_finrank_of_projective p)
  | add x y hx hy => rw [map_add, map_add]; exact dvd_add hx hy
  | neg x hx => rw [map_neg, map_neg]; exact dvd_neg.mpr hx

/-- Every class in `(cartanMap k[G]).range` has virtual $k$-dimension divisible by $|G|_p$. -/
theorem ordProj_dvd_finrankK0_of_mem_range_cartanMap (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : ExactK0.{u} (finiteModulesExactStructure k[G])} (hx : x ∈ (cartanMap k[G]).range) :
    (ordProj[p] (Nat.card G) : ℤ) ∣ finrankK0 k k[G] x := by
  obtain ⟨u, rfl⟩ := hx
  exact ordProj_dvd_finrankK0_cartanMap p u

variable (k G) in
/-- **The Cartan cokernel dimension homomorphism**: over a field $k$ of characteristic $p$, virtual
$k$-dimension modulo $|G|_p = \mathrm{ordProj}[p]\,|G|$ descends to an additive group homomorphism
`G₀(k[G]) ⧸ (cartanMap k[G]).range →+ ZMod (ordProj[p] (Nat.card G))`. -/
noncomputable def cartanCokerDimHom (p : ℕ) [Fact p.Prime] [CharP k p] :
    (ExactK0.{u} (finiteModulesExactStructure k[G]) ⧸ (cartanMap k[G]).range) →+
      ZMod (ordProj[p] (Nat.card G)) :=
  QuotientAddGroup.lift (cartanMap k[G]).range
    ((Int.castAddHom (ZMod (ordProj[p] (Nat.card G)))).comp (finrankK0 k k[G]))
    (fun _ hx ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (ordProj_dvd_finrankK0_of_mem_range_cartanMap (k := k) (G := G) p hx))

/-- Definitional characterization of `TauCeti.cartanCokerDimHom` via `QuotientAddGroup.lift`. -/
theorem cartanCokerDimHom_def (p : ℕ) [Fact p.Prime] [CharP k p] :
    cartanCokerDimHom k G p =
      QuotientAddGroup.lift (cartanMap k[G]).range
        ((Int.castAddHom (ZMod (ordProj[p] (Nat.card G)))).comp (finrankK0 k k[G]))
        (fun _ hx ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
          (ordProj_dvd_finrankK0_of_mem_range_cartanMap (k := k) (G := G) p hx)) := by
  unfold cartanCokerDimHom
  rfl

/-- `TauCeti.cartanCokerDimHom` sends the cokernel class of `x` to `(finrankK0 k k[G] x : ZMod _)`.
-/
@[simp, grind =]
theorem cartanCokerDimHom_mk (p : ℕ) [Fact p.Prime] [CharP k p]
    (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    cartanCokerDimHom k G p (QuotientAddGroup.mk x) =
      (finrankK0 k k[G] x : ZMod (ordProj[p] (Nat.card G))) := by
  rw [cartanCokerDimHom_def]
  rfl

/-- `TauCeti.cartanCokerDimHom` sends the cokernel class of a module `M` to its $k$-dimension modulo
$|G|_p$. -/
@[grind =]
theorem cartanCokerDimHom_mk_of (p : ℕ) [Fact p.Prime] [CharP k p] (M : FGModuleCat.{u} k[G]) :
    cartanCokerDimHom k G p (QuotientAddGroup.mk (ExactK0.of M)) =
      (Module.finrank k M.obj : ZMod (ordProj[p] (Nat.card G))) := by
  rw [cartanCokerDimHom_mk, finrankK0_of, Int.cast_natCast]

/-- `TauCeti.cartanCokerDimHom` sends the cokernel class of the trivial line `1` to `1`. -/
@[grind =]
theorem cartanCokerDimHom_mk_one (p : ℕ) [Fact p.Prime] [CharP k p] :
    cartanCokerDimHom k G p (QuotientAddGroup.mk 1) = 1 := by
  rw [cartanCokerDimHom_mk, finrankK0_one, Int.cast_one]

/-- **Surjectivity of the Cartan cokernel dimension homomorphism**: `cartanCokerDimHom k G p` maps
`coker(cartanMap k[G])` surjectively onto `ZMod (ordProj[p] (Nat.card G))`. -/
theorem cartanCokerDimHom_surjective (p : ℕ) [Fact p.Prime] [CharP k p] :
    Function.Surjective (cartanCokerDimHom k G p) := by
  intro z
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
  refine ⟨m • QuotientAddGroup.mk 1, ?_⟩
  rw [map_zsmul, cartanCokerDimHom_mk_one, zsmul_one]

/-- If an integer multiple `m • 1` lies in `(cartanMap k[G]).range`, then $|G|_p \mid m$. -/
theorem ordProj_dvd_of_zsmul_one_mem_range_cartanMap (p : ℕ) [Fact p.Prime] [CharP k p] {m : ℤ}
    (hm : m • (1 : ExactK0.{u} (finiteModulesExactStructure k[G])) ∈ (cartanMap k[G]).range) :
    (ordProj[p] (Nat.card G) : ℤ) ∣ m := by
  have h := ordProj_dvd_finrankK0_of_mem_range_cartanMap p hm
  rw [map_zsmul, finrankK0_one, zsmul_one] at h
  exact h

/-- If a natural-number multiple `m • 1` lies in `(cartanMap k[G]).range`, then $|G|_p \mid m$. -/
theorem ordProj_dvd_of_nsmul_one_mem_range_cartanMap (p : ℕ) [Fact p.Prime] [CharP k p] {m : ℕ}
    (hm : m • (1 : ExactK0.{u} (finiteModulesExactStructure k[G])) ∈ (cartanMap k[G]).range) :
    ordProj[p] (Nat.card G) ∣ m :=
  Int.natCast_dvd_natCast.mp <|
    ordProj_dvd_of_zsmul_one_mem_range_cartanMap p (m := (m : ℤ))
      (by simpa only [natCast_zsmul] using hm)

/-- **Sharp non-membership in `im(cartanMap k[G])`**: whenever `p ∣ Nat.card G`, the strictly
smaller $p$-power multiple `p ^ ((Nat.card G).factorization p - 1) • 1` does not lie in
`(cartanMap k[G]).range`. -/
theorem pow_sub_one_nsmul_one_notMem_range_cartanMap (p : ℕ) [Fact p.Prime] [CharP k p]
    (hG : p ∣ Nat.card G) :
    p ^ ((Nat.card G).factorization p - 1) •
      (1 : ExactK0.{u} (finiteModulesExactStructure k[G])) ∉ (cartanMap k[G]).range := by
  intro hmem
  have hdvd : p ^ (Nat.card G).factorization p ∣ p ^ ((Nat.card G).factorization p - 1) :=
    ordProj_dvd_of_nsmul_one_mem_range_cartanMap p hmem
  have hp : p.Prime := Fact.out
  have hpos : 0 < (Nat.card G).factorization p :=
    (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hG
  have hle : (Nat.card G).factorization p ≤ (Nat.card G).factorization p - 1 :=
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  omega

/-- Whenever `p ∣ Nat.card G`, the trivial class `1` does not lie in `(cartanMap k[G]).range`. -/
theorem one_notMem_range_cartanMap_of_dvd_natCard (p : ℕ) [Fact p.Prime] [CharP k p]
    (hG : p ∣ Nat.card G) :
    (1 : ExactK0.{u} (finiteModulesExactStructure k[G])) ∉ (cartanMap k[G]).range := by
  intro hmem
  have hdvd : ordProj[p] (Nat.card G) ∣ 1 :=
    ordProj_dvd_of_nsmul_one_mem_range_cartanMap p (m := 1) (by simpa using hmem)
  have hp : p.Prime := Fact.out
  exact hp.not_dvd_one ((Nat.dvd_ordProj_of_dvd Nat.card_pos.ne' hp hG).trans hdvd)

/-- **Exact surjectivity criterion for `cartanMap k[G]` in characteristic $p$**: the Cartan map is
surjective if and only if $p \nmid |G|$. -/
theorem cartanMap_groupAlgebra_surjective_iff_not_dvd_natCard (p : ℕ) [Fact p.Prime] [CharP k p] :
    Function.Surjective (cartanMap k[G]) ↔ ¬ p ∣ Nat.card G := by
  refine ⟨fun hsurj hdvd ↦ one_notMem_range_cartanMap_of_dvd_natCard p hdvd (hsurj 1),
    fun hndvd ↦ ?_⟩
  have : NeZero (Nat.card G : k) := ⟨(CharP.cast_eq_zero_iff k p (Nat.card G)).not.mpr hndvd⟩
  exact (cartanMap_bijective_of_isSemisimpleRing k[G]).surjective

/-- **Exact bijectivity criterion for `cartanMap k[G]` in characteristic $p$**: the Cartan map is
bijective if and only if $p \nmid |G|$. -/
theorem cartanMap_groupAlgebra_bijective_iff_not_dvd_natCard (p : ℕ) [Fact p.Prime] [CharP k p] :
    Function.Bijective (cartanMap k[G]) ↔ ¬ p ∣ Nat.card G := by
  refine ⟨fun hbij ↦ (cartanMap_groupAlgebra_surjective_iff_not_dvd_natCard p).mp hbij.surjective,
    fun hndvd ↦ ?_⟩
  have : NeZero (Nat.card G : k) := ⟨(CharP.cast_eq_zero_iff k p (Nat.card G)).not.mpr hndvd⟩
  exact cartanMap_bijective_of_isSemisimpleRing k[G]

/-- If an integer `m : ℤ` annihilates every element of `coker(cartanMap k[G])`, then
$|G|_p \mid m$ in `ℤ`. -/
theorem ordProj_dvd_of_forall_zsmul_cartanCoker_eq_zero (p : ℕ) [Fact p.Prime] [CharP k p] {m : ℤ}
    (hm : ∀ q : ExactK0.{u} (finiteModulesExactStructure k[G]) ⧸ (cartanMap k[G]).range,
      m • q = 0) :
    (ordProj[p] (Nat.card G) : ℤ) ∣ m := by
  have h0 : cartanCokerDimHom k G p (m • QuotientAddGroup.mk 1) = 0 := by
    rw [hm, map_zero]
  rw [map_zsmul, cartanCokerDimHom_mk_one, zsmul_one] at h0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0

/-- Over any field $k$ and finite group $G$, the exponent of `coker(cartanMap k[G])` divides
`Nat.card G`. -/
theorem exponent_cartanCoker_dvd_natCard :
    AddMonoid.exponent
        (ExactK0.{u} (finiteModulesExactStructure k[G]) ⧸ (cartanMap k[G]).range) ∣
      Nat.card G := by
  refine AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr fun q ↦ ?_
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    have hmk : Nat.card G • QuotientAddGroup.mk' (cartanMap k[G]).range x =
        QuotientAddGroup.mk' (cartanMap k[G]).range (Nat.card G • x) :=
      (map_nsmul (QuotientAddGroup.mk' (cartanMap k[G]).range) (Nat.card G) x).symm
    change Nat.card G • QuotientAddGroup.mk' (cartanMap k[G]).range x = 0
    rw [hmk]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (natCard_nsmul_mem_range_cartanMap x)

/-- Over any field $k$ and finite group $G$, `coker(cartanMap k[G])` has nonzero exponent (so
`TauCeti.ordProj_dvd_exponent_cartanCoker` is non-vacuous and never hits Mathlib's default `0`). -/
theorem exponent_cartanCoker_ne_zero :
    AddMonoid.exponent
        (ExactK0.{u} (finiteModulesExactStructure k[G]) ⧸ (cartanMap k[G]).range) ≠ 0 := by
  intro h0
  have hdvd := exponent_cartanCoker_dvd_natCard (k := k) (G := G)
  rw [h0, zero_dvd_iff] at hdvd
  exact Nat.card_pos.ne' hdvd

/-- In characteristic $p$, the $p$-part $|G|_p$ divides the exponent of `coker(cartanMap k[G])`. -/
theorem ordProj_dvd_exponent_cartanCoker (p : ℕ) [Fact p.Prime] [CharP k p] :
    ordProj[p] (Nat.card G) ∣
      AddMonoid.exponent
        (ExactK0.{u} (finiteModulesExactStructure k[G]) ⧸ (cartanMap k[G]).range) :=
  Int.natCast_dvd_natCast.mp <|
    ordProj_dvd_of_forall_zsmul_cartanCoker_eq_zero p fun q ↦ by
      rw [natCast_zsmul]
      exact AddMonoid.exponent_nsmul_eq_zero q

/-- **Cartan determinant divisibility by $|G|_p$**: for every finite group $G$ over a field $k$ of
characteristic $p$ and any exhaustive pairwise-nonisomorphic families of indecomposable projectives
$P$ and simples $S$ of $k[G]$, the $p$-part $|G|_p$ divides $\det(C)$ in $\mathbb{Z}$. -/
theorem ordProj_dvd_det_cartanMatrix [IsArtinianRing k[G]] (p : ℕ) [Fact p.Prime] [CharP k p]
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[G]) [∀ i, IsSimpleModule k[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) :
    (ordProj[p] (Nat.card G) : ℤ) ∣
      (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det := by
  let bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  let bS := simpleClassBasis S hSnoniso hSexhaustive
  let C := cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  let L : ExactK0.{u} (finiteModulesExactStructure k[G]) →ₗ[ℤ]
      ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) :=
    (LinearMap.toMatrix bS bP).symm C.adjugate
  have hcomp : (cartanMap k[G]).toIntLinearMap.comp L = C.det • LinearMap.id :=
    (LinearMap.toMatrix bS bS).injective (by
      rw [LinearMap.toMatrix_comp bS bP bS, ← cartanMatrix_eq_toMatrix,
        LinearEquiv.apply_symm_apply, Matrix.mul_adjugate, map_smul, LinearMap.toMatrix_id])
  have hmem : C.det • (1 : ExactK0.{u} (finiteModulesExactStructure k[G])) ∈
      (cartanMap k[G]).range :=
    ⟨L 1, by simpa using LinearMap.congr_fun hcomp 1⟩
  exact ordProj_dvd_of_zsmul_one_mem_range_cartanMap p hmem

end CartanCokernel

/-! ### 4. Exhaustive projective family, Cartan image, and cokernel isomorphism for $p$-groups -/

section NonAbelianPGroupCartan

variable {k P : Type u} [Field k] [Group P] [Finite P]

/-- For any (possibly non-abelian) finite $p$-group $P$ over a field $k$ of characteristic $p$, the
regular module `k[P]` is up to isomorphism the unique indecomposable finitely generated projective
`k[P]`-module. -/
theorem isExhaustiveIndecomposableProjectiveFamily_regular_of_isPGroup
    (p : ℕ) [Fact p.Prime] [CharP k p] (hP : IsPGroup p P)
    (X : (finiteProjectiveModules k[P]).FullSubcategory) (eX : X.obj ≃ₗ[k[P]] k[P]) :
    IsExhaustiveIndecomposableProjectiveFamily (fun _ : Unit ↦ X) := by
  refine (isExhaustiveIndecomposableProjectiveFamily_iff _).mpr fun Y hY ↦ ⟨(), ?_⟩
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp Y.property
  have : Module.Free k[P] Y.obj := Module.free_of_projective_of_isPGroup (k := k) p hP
  obtain ⟨e⟩ := hY.nonempty_linearEquiv_of_free
  exact ⟨e.trans eX.symm⟩

/-- For any (possibly non-abelian) finite $p$-group $P$ over a field $k$ of characteristic $p$, the
image of `cartanMap k[P]` is the subgroup generated by `(Nat.card P : G₀(k[P]))`. -/
theorem range_cartanMap_eq_zmultiples_natCard_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p]
    (hP : IsPGroup p P) :
    (cartanMap k[P]).range =
      AddSubgroup.zmultiples (Nat.card P : ExactK0.{u} (finiteModulesExactStructure k[P])) := by
  -- Step 1: `groupAlgebraRegularProjObj k P` spans `K₀(proj k[P])` and maps to `|P| • 1`.
  let : IsArtinianRing k[P] := IsArtinianRing.of_finite k k[P]
  let eReg : (groupAlgebraRegularProjObj k P).obj ≃ₗ[k[P]] k[P] :=
    (eqToIso (groupAlgebraRegularProjObj_obj (k := k) (G := P))).toLinearEquiv
  have hspan := span_range_exactK0_of_eq_top (fun _ : Unit ↦ groupAlgebraRegularProjObj k P)
    (isExhaustiveIndecomposableProjectiveFamily_regular_of_isPGroup p hP
      (groupAlgebraRegularProjObj k P) eReg)
  have hreg : cartanMap k[P] (ExactK0.of.{u} (groupAlgebraRegularProjObj k P)) =
      (Nat.card P : ExactK0.{u} (finiteModulesExactStructure k[P])) := by
    have htriv := eq_finrankK0_smul_trivial_of_isPGroup (k := k) (G := P) p hP
      (cartanMap k[P] (ExactK0.of.{u} (groupAlgebraRegularProjObj k P)))
    rw [← exactK0_one_eq_of_trivial] at htriv
    have hfk : finrankK0 k k[P]
        (cartanMap k[P] (ExactK0.of.{u} (groupAlgebraRegularProjObj k P))) = Nat.card P := by
      rw [cartanMap_of, finrankK0_of]
      exact congrArg Nat.cast ((eReg.restrictScalars k).finrank_eq.trans
        (Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis P k)))
    rw [htriv, hfk, natCast_zsmul, nsmul_one]
  -- Step 2: Mutual inclusion between `(cartanMap k[P]).range` and `zmultiples (Nat.card P)`.
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    have hu : u ∈ Submodule.span ℤ
        (Set.range fun _ : Unit ↦ ExactK0.of.{u} (groupAlgebraRegularProjObj k P)) := by
      rw [hspan]; exact Submodule.mem_top
    rw [Set.range_const, Submodule.mem_span_singleton] at hu
    obtain ⟨m, rfl⟩ := hu
    exact ⟨m, by rw [map_zsmul, hreg]⟩
  · rw [AddSubgroup.zmultiples_le]
    exact ⟨ExactK0.of.{u} (groupAlgebraRegularProjObj k P), hreg⟩

private lemma ordProj_natCard_eq_of_isPGroup (p : ℕ) [Fact p.Prime] (hP : IsPGroup p P) :
    ordProj[p] (Nat.card P) = Nat.card P := by
  obtain ⟨m, hm⟩ := hP.exists_card_eq
  rw [hm, Nat.ordProj_self_pow Fact.out]

variable (k P) in
/-- **Cartan cokernel isomorphism for any finite $p$-group**: for any (possibly non-abelian) finite
$p$-group $P$ over a field $k$ of characteristic $p$, virtual $k$-dimension modulo $|P|$ and the
explicit inverse `z ↦ z.val • QuotientAddGroup.mk 1` define an additive group isomorphism
`coker(cartanMap k[P]) ≃+ ZMod (Nat.card P)`. -/
noncomputable def pGroupCartanCokerEquiv (p : ℕ) [Fact p.Prime] [CharP k p] (hP : IsPGroup p P) :
    (ExactK0.{u} (finiteModulesExactStructure k[P]) ⧸ (cartanMap k[P]).range) ≃+
      ZMod (Nat.card P) :=
  let toHom :
      (ExactK0.{u} (finiteModulesExactStructure k[P]) ⧸ (cartanMap k[P]).range) →+
        ZMod (Nat.card P) :=
    QuotientAddGroup.lift (cartanMap k[P]).range
      ((Int.castAddHom (ZMod (Nat.card P))).comp (finrankK0 k k[P]))
      (fun _ hx ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by
        rw [← ordProj_natCard_eq_of_isPGroup p hP]
        exact ordProj_dvd_finrankK0_of_mem_range_cartanMap (k := k) (G := P) p hx))
  { toFun := toHom
    invFun := fun z ↦
      z.val • QuotientAddGroup.mk (1 : ExactK0.{u} (finiteModulesExactStructure k[P]))
    left_inv := fun q ↦ by
      have : NeZero (Nat.card P) := ⟨Nat.card_pos.ne'⟩
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        set z : ZMod (Nat.card P) := (finrankK0 k k[P] x : ZMod (Nat.card P))
        have hsub0 : (((z.val : ℤ) - finrankK0 k k[P] x : ℤ) : ZMod (Nat.card P)) = 0 := by
          rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
        obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
        have hx : x = finrankK0 k k[P] x •
            (1 : ExactK0.{u} (finiteModulesExactStructure k[P])) := by
          simpa only [exactK0_one_eq_of_trivial] using
            eq_finrankK0_smul_trivial_of_isPGroup (k := k) (G := P) p hP x
        have hdiff : ((z.val : ℕ) •
            (1 : ExactK0.{u} (finiteModulesExactStructure k[P])) - x) ∈ (cartanMap k[P]).range := by
          rw [range_cartanMap_eq_zmultiples_natCard_of_isPGroup p hP]
          refine ⟨m, ?_⟩
          calc
            m • (Nat.card P : ExactK0.{u} (finiteModulesExactStructure k[P]))
                = (z.val - finrankK0 k k[P] x) •
                    (1 : ExactK0.{u} (finiteModulesExactStructure k[P])) := by
                  rw [← nsmul_one (Nat.card P), ← natCast_zsmul, ← mul_zsmul, mul_comm, ← hm]
            _ = (z.val : ℕ) • (1 : ExactK0.{u} (finiteModulesExactStructure k[P])) - x := by
                  rw [sub_smul, natCast_zsmul, ← hx]
        change z.val • QuotientAddGroup.mk' (cartanMap k[P]).range
            (1 : ExactK0.{u} (finiteModulesExactStructure k[P])) =
          QuotientAddGroup.mk' (cartanMap k[P]).range x
        rw [← sub_eq_zero, ← map_nsmul, ← map_sub]
        exact (QuotientAddGroup.eq_zero_iff _).mpr hdiff
    right_inv := fun z ↦ by
      have : NeZero (Nat.card P) := ⟨Nat.card_pos.ne'⟩
      have h1 : toHom (QuotientAddGroup.mk 1) = (1 : ZMod (Nat.card P)) := by
        change (finrankK0 k k[P] 1 : ZMod (Nat.card P)) = 1
        rw [finrankK0_one, Int.cast_one]
      rw [map_nsmul, h1, nsmul_one, ZMod.natCast_zmod_val]
    map_add' := map_add toHom }

/-- Forward evaluation of `TauCeti.pGroupCartanCokerEquiv` on quotient classes. -/
@[simp, grind =]
theorem pGroupCartanCokerEquiv_apply (p : ℕ) [Fact p.Prime] [CharP k p] (hP : IsPGroup p P)
    (x : ExactK0.{u} (finiteModulesExactStructure k[P])) :
    pGroupCartanCokerEquiv k P p hP (QuotientAddGroup.mk x) =
      (finrankK0 k k[P] x : ZMod (Nat.card P)) := by
  unfold pGroupCartanCokerEquiv
  rfl

/-- Explicit inverse evaluation of `TauCeti.pGroupCartanCokerEquiv` on `z : ZMod (Nat.card P)`. -/
@[simp, grind =]
theorem pGroupCartanCokerEquiv_symm_apply (p : ℕ) [Fact p.Prime] [CharP k p] (hP : IsPGroup p P)
    (z : ZMod (Nat.card P)) :
    (pGroupCartanCokerEquiv k P p hP).symm z =
      z.val • QuotientAddGroup.mk (1 : ExactK0.{u} (finiteModulesExactStructure k[P])) := by
  unfold pGroupCartanCokerEquiv
  rfl

/-- The inverse of `TauCeti.pGroupCartanCokerEquiv` sends `(m : ZMod (Nat.card P))` to
`m • QuotientAddGroup.mk 1`. -/
@[grind =]
theorem pGroupCartanCokerEquiv_symm_intCast (p : ℕ) [Fact p.Prime] [CharP k p] (hP : IsPGroup p P)
    (m : ℤ) :
    (pGroupCartanCokerEquiv k P p hP).symm (m : ZMod (Nat.card P)) =
      m • QuotientAddGroup.mk (1 : ExactK0.{u} (finiteModulesExactStructure k[P])) := by
  apply (pGroupCartanCokerEquiv k P p hP).injective
  rw [AddEquiv.apply_symm_apply, map_zsmul, pGroupCartanCokerEquiv_apply, finrankK0_one,
    Int.cast_one, zsmul_one]

/-- For any (possibly non-abelian) finite $p$-group $P$ over a field $k$ of characteristic $p$, the
exponent of `coker(cartanMap k[P])` equals `Nat.card P` (and in particular is nonzero). -/
theorem exponent_cartanCoker_eq_natCard_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p]
    (hP : IsPGroup p P) :
    AddMonoid.exponent
        (ExactK0.{u} (finiteModulesExactStructure k[P]) ⧸ (cartanMap k[P]).range) =
      Nat.card P := by
  have h1 : Nat.card P ∣ AddMonoid.exponent
      (ExactK0.{u} (finiteModulesExactStructure k[P]) ⧸ (cartanMap k[P]).range) := by
    rw [← ordProj_natCard_eq_of_isPGroup p hP]
    exact ordProj_dvd_exponent_cartanCoker p
  have h2 : AddMonoid.exponent
      (ExactK0.{u} (finiteModulesExactStructure k[P]) ⧸ (cartanMap k[P]).range) ∣ Nat.card P := by
    rw [AddMonoid.exponent_eq_of_addEquiv (pGroupCartanCokerEquiv k P p hP)]
    have : NeZero (Nat.card P) := ⟨Nat.card_pos.ne'⟩
    have hdvd := AddGroup.exponent_dvd_nat_card (G := ZMod (Nat.card P))
    rwa [Nat.card_zmod] at hdvd
  exact Nat.dvd_antisymm h2 h1

end NonAbelianPGroupCartan

/-! ### 5. Concrete modular and coprime witnesses ($C_2$ over $\mathbb{F}_2$, $S_3$ over
$\mathbb{F}_2$, and coprime contrast $C_2$ over $\mathbb{F}_3$) -/

section ConcreteWitnesses

private lemma natCard_multiplicative_zmod_two :
    Nat.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma natCard_perm_fin_three :
    Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

/-- Concrete abelian $p$-group witness ($C_2$ over $\mathbb{F}_2$): every finitely generated
projective `(ZMod 2)[Multiplicative (ZMod 2)]`-module has even $\mathbb{F}_2$-dimension. -/
theorem two_dvd_finrank_of_projective_cyclicTwo
    (E : Type*) [AddCommGroup E] [Module (ZMod 2) E]
    [Module (ZMod 2)[Multiplicative (ZMod 2)] E]
    [IsScalarTower (ZMod 2) (ZMod 2)[Multiplicative (ZMod 2)] E]
    [Module.Finite (ZMod 2)[Multiplicative (ZMod 2)] E]
    [Module.Projective (ZMod 2)[Multiplicative (ZMod 2)] E] :
    2 ∣ Module.finrank (ZMod 2) E :=
  Module.pow_dvd_finrank_of_projective (p := 2) (n := 1)
    (by rw [natCard_multiplicative_zmod_two, pow_one])

/-- Concrete abelian $p$-group witness ($C_2$ over $\mathbb{F}_2$): `cartanCokerDimHom` surjects
onto `ZMod 2` (identified with `ZMod (ordProj[2] 2)`). -/
theorem cartanCokerDimHom_cyclicTwo_surjective :
    Function.Surjective (cartanCokerDimHom (ZMod 2) (Multiplicative (ZMod 2)) 2) :=
  cartanCokerDimHom_surjective 2

/-- Concrete abelian $p$-group witness ($C_2$ over $\mathbb{F}_2$): the trivial class does not lie
in the image of the Cartan map. -/
theorem one_notMem_range_cartanMap_cyclicTwo :
    (1 : ExactK0.{0} (finiteModulesExactStructure (ZMod 2)[Multiplicative (ZMod 2)])) ∉
      (cartanMap (ZMod 2)[Multiplicative (ZMod 2)]).range :=
  one_notMem_range_cartanMap_of_dvd_natCard 2 (by rw [natCard_multiplicative_zmod_two])

/-- Concrete non-abelian non-$p$-group witness ($S_3$ over $\mathbb{F}_2$): every finitely generated
projective `(ZMod 2)[Equiv.Perm (Fin 3)]`-module has even $\mathbb{F}_2$-dimension. -/
theorem two_dvd_finrank_of_projective_permFinThree
    (E : Type*) [AddCommGroup E] [Module (ZMod 2) E]
    [Module (ZMod 2)[Equiv.Perm (Fin 3)] E]
    [IsScalarTower (ZMod 2) (ZMod 2)[Equiv.Perm (Fin 3)] E]
    [Module.Finite (ZMod 2)[Equiv.Perm (Fin 3)] E]
    [Module.Projective (ZMod 2)[Equiv.Perm (Fin 3)] E] :
    2 ∣ Module.finrank (ZMod 2) E :=
  Module.pow_dvd_finrank_of_projective (p := 2) (n := 1)
    (by rw [natCard_perm_fin_three]; decide)

/-- Concrete non-abelian witness ($S_3$ over $\mathbb{F}_2$): the Cartan cokernel dimension
homomorphism surjects onto `ZMod (ordProj[2] 6)`. -/
theorem cartanCokerDimHom_permFinThree_surjective :
    Function.Surjective (cartanCokerDimHom (ZMod 2) (Equiv.Perm (Fin 3)) 2) :=
  cartanCokerDimHom_surjective 2

/-- Concrete non-abelian witness ($S_3$ over $\mathbb{F}_2$): the Cartan map of
`(ZMod 2)[Equiv.Perm (Fin 3)]` is not surjective. -/
theorem not_surjective_cartanMap_permFinThree :
    ¬ Function.Surjective (cartanMap (ZMod 2)[Equiv.Perm (Fin 3)]) := by
  rw [cartanMap_groupAlgebra_surjective_iff_not_dvd_natCard 2, not_not, natCard_perm_fin_three]
  decide

/-- Contrast coprime-characteristic witness ($C_2$ over $\mathbb{F}_3$): when $p \nmid |G|$, the
Cartan map is bijective. -/
theorem bijective_cartanMap_cyclicTwo_zmodThree :
    Function.Bijective (cartanMap (ZMod 3)[Multiplicative (ZMod 2)]) := by
  rw [cartanMap_groupAlgebra_bijective_iff_not_dvd_natCard 3, natCard_multiplicative_zmod_two]
  decide

end ConcreteWitnesses

end TauCeti
