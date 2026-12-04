module

public import PaperLib.RepresentationTheory.Modular.UniserialJordan
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Frobenius

/-!
# Continuous Modular $p$-adic Jordan Classification and Frobenius Twists

This module classifies finite-dimensional continuous discrete representations of $\mathbb{Z}_p$ in
prime characteristic $p$ and introduces prime-to-$p$ open-quotient conditions, external character
twists, and Frobenius twists on representations and matrix conjugacy classes:

1. **Continuous modular $p$-adic Jordan classification over $\mathbb{Z}_p$**:
   continuous surjective reduction
   $\pi_n : \mathbb{Z}_p \twoheadrightarrow \mathbb{Z}/p^n\mathbb{Z}$,
   finite-level open-kernel factorization and evaluation-at-$1$ extensionality into discrete groups,
   the continuous $p$-adic Jordan representation $\rho_m : \mathbb{Z}_p \to \mathrm{GL}_m(k)$ and
   $J_m \in \mathrm{Rep}_k(\mathbb{Z}_p)$, indecomposability for $m \ge 1$, direct-sum
   decomposition, permutation uniqueness, and dimension bijection onto $\{m \in \mathbb{N} \mid
   m \ge 1\}$.
2. **Prime-to-$p$ open quotients, external character twists, and Frobenius twists**:
   the group-theoretic conditions `TopologicalGroup.HasPrimeToPOpenQuotients` and
   `TopologicalGroup.HasFiniteBoundedExpContChars` (with binary product closure and negative
   witnesses), external character twists $\chi \boxtimes N$ and coprime-by-$p$-adic blocks
   $B(\chi, m) = \chi \boxtimes J_m$, entrywise $p^e$-Frobenius twists on $\mathrm{GL}_r(k)$ and
   continuous matrix representations, and scalar $p^e$-Frobenius twists on $\mathrm{Rep}_k(G)$ and
   isomorphism classes.

## Main declarations

- `PadicInt.toZModPowContinuousMonoidHom`, `PadicInt.toZModPowContinuousMonoidHom_surjective`,
  `PadicInt.exists_factor_toZModPow_of_continuous`, `PadicInt.continuousMonoidHom_padic_ext_iff`,
  `PadicInt.padicJordanMatrixRep`.
- `Rep.padicJordan`, `Rep.IsFinDimContDiscrete`, `Rep.IsFinDimContIndecomposable`,
  `Rep.isFinDimContIndecomposable_padicJordan`, `Rep.exists_directSum_padicJordan`,
  `Rep.exists_perm_of_directSum_padicJordan`, `Rep.padicContIndecomposableEquiv`.
- `TopologicalGroup.HasPrimeToPOpenQuotients`, `TopologicalGroup.HasFiniteBoundedExpContChars`,
  `TopologicalGroup.not_hasPrimeToPOpenQuotients_zmod_prime`,
  `TopologicalGroup.not_hasFiniteBoundedExpContChars_pi_nat_zmodTwo`.
- `Matrix.GeneralLinearGroup.frobTwistHom`, `Matrix.GeneralLinearGroup.frobTwistMatrixRep`,
  `FrobTwistSpace`, `Rep.externalCharTwist`, `Rep.prodPadicBlock`, `Rep.frobTwist`,
  `Rep.FinDimContDiscreteIsoClass`, `Rep.frobTwistIsoClass`, `Rep.ContMatrixRepIsoClass`,
  `Rep.frobTwistMatrixIsoClass`.
-/

@[expose] public section

open CategoryTheory DirectSum Polynomial

/-! ### 3. Continuous Modular $p$-adic Jordan Classification over $\mathbb{Z}_p$ -/

namespace PadicInt

/-- Continuous surjective reduction $\pi_n : \mathbb{Z}_p \twoheadrightarrow
\mathbb{Z}/p^n\mathbb{Z}$
as a `ContinuousMonoidHom` on `Multiplicative`. -/
noncomputable def toZModPowContinuousMonoidHom (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Multiplicative ℤ_[p] →ₜ* Multiplicative (ZMod (p ^ n)) where
  toMonoidHom := (PadicInt.toZModPow (p := p) n).toAddMonoidHom.toMultiplicative
  continuous_toFun := TauCeti.continuous_toMultiplicative_toZModPow p n

@[simp, grind =]
theorem toZModPowContinuousMonoidHom_apply (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : Multiplicative ℤ_[p]) :
    toZModPowContinuousMonoidHom p n x =
      Multiplicative.ofAdd (PadicInt.toZModPow n (Multiplicative.toAdd x)) := rfl

/-- `toZModPowContinuousMonoidHom p n` is surjective for every $n \ge 0$. -/
theorem toZModPowContinuousMonoidHom_surjective (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Surjective (toZModPowContinuousMonoidHom p n) :=
  TauCeti.surjective_toMultiplicative_toZModPow p n

/-- Every open subgroup of `Multiplicative ℤ_[p]` contains the kernel of
`toZModPowContinuousMonoidHom p n` for some $n \ge 0$. -/
lemma exists_ker_toZModPow_le_of_isOpen {p : ℕ} [Fact p.Prime]
    {U : Subgroup (Multiplicative ℤ_[p])} (hU : IsOpen (U : Set (Multiplicative ℤ_[p]))) :
    ∃ n : ℕ, (toZModPowContinuousMonoidHom p n).toMonoidHom.ker ≤ U := by
  obtain ⟨n, hn⟩ := TauCeti.exists_padicIntLevel_le p ⟨U, hU⟩
  refine ⟨n, ?_⟩
  have hker : (toZModPowContinuousMonoidHom p n).toMonoidHom.ker =
      (TauCeti.padicIntLevel p n).toSubgroup :=
    (TauCeti.padicIntLevel_toSubgroup p n).symm
  exact hker ▸ hn

/-- Every open subgroup of `Multiplicative ℤ_[p]` contains the kernel of
`toZModPowContinuousMonoidHom p N` for some positive level $N \ge 1$. -/
lemma exists_pos_ker_toZModPow_le_of_isOpen {p : ℕ} [Fact p.Prime]
    {U : Subgroup (Multiplicative ℤ_[p])} (hU : IsOpen (U : Set (Multiplicative ℤ_[p]))) :
    ∃ N : ℕ, 1 ≤ N ∧ (toZModPowContinuousMonoidHom p N).toMonoidHom.ker ≤ U := by
  obtain ⟨n0, hn0⟩ := exists_ker_toZModPow_le_of_isOpen hU
  refine ⟨max n0 1, le_max_right n0 1, fun x hx ↦ hn0 ?_⟩
  have h1 : (toZModPowContinuousMonoidHom p (max n0 1)).toMonoidHom.ker =
      (TauCeti.padicIntLevel p (max n0 1)).toSubgroup := (TauCeti.padicIntLevel_toSubgroup p _).symm
  have h2 : (toZModPowContinuousMonoidHom p n0).toMonoidHom.ker =
      (TauCeti.padicIntLevel p n0).toSubgroup := (TauCeti.padicIntLevel_toSubgroup p n0).symm
  rw [h1] at hx; rw [h2]
  exact (TauCeti.mem_padicIntLevel_iff p n0).mpr
    ((pow_dvd_pow (p : ℤ_[p]) (le_max_left n0 1)).trans
      ((TauCeti.mem_padicIntLevel_iff p (max n0 1)).mp hx))

/-- Every continuous group homomorphism from `Multiplicative ℤ_[p]` into a discrete group $H$
factors through `toZModPowContinuousMonoidHom p n` for some $n \ge 0$. -/
theorem exists_factor_toZModPow_of_continuous (p : ℕ) [Fact p.Prime] {H : Type*} [Group H]
    [TopologicalSpace H] [DiscreteTopology H] (φ : Multiplicative ℤ_[p] →ₜ* H) :
    ∃ (n : ℕ) (φb : Multiplicative (ZMod (p ^ n)) →* H),
      ∀ x : Multiplicative ℤ_[p], φ x = φb (toZModPowContinuousMonoidHom p n x) := by
  have hopen : IsOpen (φ.toMonoidHom.ker : Set (Multiplicative ℤ_[p])) :=
    (isOpen_discrete ({1} : Set H)).preimage φ.continuous
  obtain ⟨n, hn⟩ := exists_ker_toZModPow_le_of_isOpen hopen
  let π := (toZModPowContinuousMonoidHom p n).toMonoidHom
  let eQ := QuotientGroup.quotientKerEquivOfSurjective π
    (toZModPowContinuousMonoidHom_surjective p n)
  refine ⟨n, (QuotientGroup.lift π.ker φ.toMonoidHom hn).comp eQ.symm.toMonoidHom, fun x ↦ ?_⟩
  have hsymm : eQ.symm (π x) = (x : Multiplicative ℤ_[p] ⧸ π.ker) :=
    eQ.injective (eQ.apply_symm_apply (π x))
  exact (congrArg (QuotientGroup.lift π.ker φ.toMonoidHom hn) hsymm).symm

/-- Two continuous homomorphisms `Multiplicative ℤ_[p] →ₜ* H` into a discrete group $H$ coincide
if and only if they agree at the topological generator `Multiplicative.ofAdd 1`. -/
theorem continuousMonoidHom_padic_ext_iff (p : ℕ) [Fact p.Prime] {H : Type*} [Group H]
    [TopologicalSpace H] [DiscreteTopology H] (φ₁ φ₂ : Multiplicative ℤ_[p] →ₜ* H) :
    φ₁ = φ₂ ↔ φ₁ (Multiplicative.ofAdd 1) = φ₂ (Multiplicative.ofAdd 1) :=
  ⟨fun h ↦ h ▸ rfl, TauCeti.continuousMonoidHom_ext_multiplicative_padicInt⟩

/-- Cyclic level-$N$ unipotent Jordan matrix homomorphism ($m \le p^N$). -/
def zmodJordanMatrixRep (k : Type*) (p N m : ℕ) [CommRing k] [CharP k p] [Fact p.Prime]
    (hm : m ≤ p ^ N) :
    Multiplicative (ZMod (p ^ N)) →* Matrix.GeneralLinearGroup (Fin m) k where
  toFun z := Matrix.GeneralLinearGroup.unipotentJordanBlock k m ^ (Multiplicative.toAdd z).val
  map_one' := by simp
  map_mul' x y := by
    have : NeZero (p ^ N) := ⟨pow_ne_zero N (Fact.out : p.Prime).ne_zero⟩
    have hpow := Matrix.GeneralLinearGroup.unipotentJordanBlock_pow_prime_pow_eq_one k p hm
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hpow, pow_add]

/-- Canonical $m$-dimensional continuous $p$-adic Jordan matrix representation
$\rho_m : \mathbb{Z}_p \to_{\mathrm{t}\ast} \mathrm{GL}_m(k)$ sending $1 \mapsto J_m(1)$. -/
noncomputable def padicJordanMatrixRep (k : Type*) (p : ℕ) [CommRing k] [CharP k p] [Fact p.Prime]
    [TopologicalSpace k] [DiscreteTopology k] (m : ℕ) :
    Multiplicative ℤ_[p] →ₜ* Matrix.GeneralLinearGroup (Fin m) k where
  toFun x := zmodJordanMatrixRep k p m m
    (le_of_lt (m.lt_pow_self (Fact.out : p.Prime).one_lt)) (toZModPowContinuousMonoidHom p m x)
  map_one' := by simp
  map_mul' _ _ := by simp
  continuous_toFun := (continuous_discrete_rng.mpr fun _ ↦ isOpen_discrete _).comp
    (toZModPowContinuousMonoidHom p m).continuous

/-- `padicJordanMatrixRep k p m` maps the topological generator `Multiplicative.ofAdd 1` to
$J_m(1)$. -/
@[simp, grind =]
theorem padicJordanMatrixRep_ofAdd_one (k : Type*) (p : ℕ) [CommRing k] [CharP k p] [Fact p.Prime]
    [TopologicalSpace k] [DiscreteTopology k] (m : ℕ) :
    padicJordanMatrixRep k p m (Multiplicative.ofAdd 1) =
      Matrix.GeneralLinearGroup.unipotentJordanBlock k m := by
  change Matrix.GeneralLinearGroup.unipotentJordanBlock k m ^ (PadicInt.toZModPow m 1).val = _
  rw [map_one]
  rcases eq_or_ne m 0 with rfl | hm0
  · ext i; exact Fin.elim0 i
  · rw [ZMod.val_one'' (ne_of_gt (one_lt_pow₀ (Fact.out : p.Prime).one_lt hm0)), pow_one]

/-- `padicJordanMatrixRep k p m` maps `Multiplicative.ofAdd (a : ℤ_[p])` to $J_m(1)^a$. -/
theorem padicJordanMatrixRep_ofAdd_intCast (k : Type*) (p : ℕ) [CommRing k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k] (m : ℕ) (a : ℤ) :
    padicJordanMatrixRep k p m (Multiplicative.ofAdd (a : ℤ_[p])) =
      Matrix.GeneralLinearGroup.unipotentJordanBlock k m ^ a := by
  have hz : Multiplicative.ofAdd (a : ℤ_[p]) = Multiplicative.ofAdd (1 : ℤ_[p]) ^ a := by
    rw [← ofAdd_zsmul, zsmul_one]
  rw [hz, map_zpow, padicJordanMatrixRep_ofAdd_one]

/-- At any level $N \ge 1$ with $m \le p^N$, `padicJordanMatrixRep k p m` factors through
`zmodJordanMatrixRep k p N m hm` along `toZModPowContinuousMonoidHom p N`. -/
theorem padicJordanMatrixRep_eq_zmod_comp (k : Type*) (p N m : ℕ) [CommRing k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k] (hN : 1 ≤ N) (hm : m ≤ p ^ N)
    (x : Multiplicative ℤ_[p]) :
    padicJordanMatrixRep k p m x =
      zmodJordanMatrixRep k p N m hm (toZModPowContinuousMonoidHom p N x) := by
  let rhs : Multiplicative ℤ_[p] →ₜ* Matrix.GeneralLinearGroup (Fin m) k :=
    { toFun := fun y ↦ zmodJordanMatrixRep k p N m hm (toZModPowContinuousMonoidHom p N y)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp
      continuous_toFun := (continuous_discrete_rng.mpr fun _ ↦ isOpen_discrete _).comp
        (toZModPowContinuousMonoidHom p N).continuous }
  have heq : padicJordanMatrixRep k p m = rhs := by
    rw [continuousMonoidHom_padic_ext_iff p, padicJordanMatrixRep_ofAdd_one]
    change _ = Matrix.GeneralLinearGroup.unipotentJordanBlock k m ^ (PadicInt.toZModPow N 1).val
    rw [map_one, ZMod.val_one'' (ne_of_gt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))),
      pow_one]
  exact congrFun (congrArg DFunLike.coe heq) x

end PadicInt

namespace Rep

section PadicClassification

universe u v

/-- Bundled representation on `Fin r → k` attached to a matrix group homomorphism
`G →* Matrix.GeneralLinearGroup (Fin r) k`. -/
noncomputable def ofMatrixHom {k : Type v} [CommRing k] {G : Type u} [Group G] {r : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin r) k) : Rep.{v} k G :=
  Rep.of (X := Fin r → k)
    ((Units.coeHom (Module.End k (Fin r → k))).comp
      ((Matrix.GeneralLinearGroup.toLin (n := Fin r) (R := k)).toMonoidHom.comp ρ))

@[simp, grind =]
theorem ofMatrixHom_ρ_apply {k : Type v} [CommRing k] {G : Type u} [Group G] {r : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin r) k) (g : G) (v : Fin r → k) :
    (ofMatrixHom ρ).ρ g v = (ρ g : Matrix (Fin r) (Fin r) k).mulVec v := rfl

/-- Bundled $m$-dimensional continuous $p$-adic Jordan representation
$J_m \in \mathrm{Rep}_k(\mathbb{Z}_p)$. -/
noncomputable def padicJordan (k : Type v) (p : ℕ) [CommRing k] [CharP k p] [Fact p.Prime]
    [TopologicalSpace k] [DiscreteTopology k] (m : ℕ) : Rep.{v} k (Multiplicative ℤ_[p]) :=
  ofMatrixHom (PadicInt.padicJordanMatrixRep k p m).toMonoidHom

/-- Predicate that `M : Rep.{v} k G` is finite-dimensional over $k$ and has open group kernel
in $G$ (defining a continuous representation over discrete $k$). -/
def IsFinDimContDiscrete {k : Type v} [Field k] {G : Type u} [Group G] [TopologicalSpace G]
    (M : Rep.{v} k G) : Prop :=
  Module.Finite k M ∧ IsOpen (M.ρ.ker : Set G)

@[simp, grind =]
theorem isFinDimContDiscrete_iff {k : Type v} [Field k] {G : Type u} [Group G]
    [TopologicalSpace G] (M : Rep.{v} k G) :
    M.IsFinDimContDiscrete ↔ Module.Finite k M ∧ IsOpen (M.ρ.ker : Set G) := Iff.rfl

/-- Positive witness: the $1$-dimensional trivial representation is finite-dimensional continuous
discrete. -/
theorem isFinDimContDiscrete_trivial (k : Type v) [Field k] (G : Type u) [Group G]
    [TopologicalSpace G] : (Rep.trivial k G k).IsFinDimContDiscrete := by
  refine ⟨inferInstanceAs (Module.Finite k k), ?_⟩
  have htop : (Rep.trivial k G k).ρ.ker = ⊤ := eq_top_iff.mpr fun _ _ ↦ rfl
  rw [htop]; exact isOpen_univ

/-- Negative witness: `ℕ →₀ k` with trivial $G$-action is not `IsFinDimContDiscrete`. -/
theorem not_isFinDimContDiscrete_finsupp (k : Type v) [Field k] (G : Type u) [Group G]
    [TopologicalSpace G] : ¬ (Rep.trivial k G (ℕ →₀ k)).IsFinDimContDiscrete := fun ⟨hfin, _⟩ ↦ by
  have : Module.Finite k (ℕ →₀ k) := hfin
  exact Infinite.not_finite
    (Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ k _))

/-- Predicate that `M : Rep.{v} k G` is finite-dimensional, continuous discrete, and
indecomposable. -/
def IsFinDimContIndecomposable {k : Type v} [Field k] {G : Type u} [Group G] [TopologicalSpace G]
    (M : Rep.{v} k G) : Prop :=
  M.IsFinDimContDiscrete ∧ CategoryTheory.Indecomposable M

@[simp, grind =]
theorem isFinDimContIndecomposable_iff {k : Type v} [Field k] {G : Type u} [Group G]
    [TopologicalSpace G] (M : Rep.{v} k G) :
    M.IsFinDimContIndecomposable ↔ M.IsFinDimContDiscrete ∧ CategoryTheory.Indecomposable M :=
  Iff.rfl

/-- Positive witness: the $1$-dimensional trivial representation is `IsFinDimContIndecomposable`. -/
theorem isFinDimContIndecomposable_trivial (k : Type v) [Field k] (G : Type u) [Group G]
    [TopologicalSpace G] : (Rep.trivial k G k).IsFinDimContIndecomposable := by
  refine ⟨isFinDimContDiscrete_trivial k G,
    TauCeti.indecomposable_of_injective_of_isLocalRing (fun f ↦ f.hom (1 : k))
      (fun f₁ f₂ h ↦ Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
        have hx : x • f₁.hom.toLinearMap 1 = x • f₂.hom.toLinearMap 1 := congrArg (x • ·) h
        rw [← f₁.hom.toLinearMap.map_smul, ← f₂.hom.toLinearMap.map_smul] at hx
        simpa only [smul_eq_mul, mul_one] using hx)
      rfl rfl fun e ↦ ?_⟩
  simpa using e.hom.toLinearMap.map_smul (e.hom (1 : k)) (1 : k)

/-- Negative witness: the $2$-dimensional trivial representation `k × k` is not
`IsFinDimContIndecomposable`. -/
theorem not_isFinDimContIndecomposable_trivial_prod (k : Type v) [Field k] (G : Type u) [Group G]
    [TopologicalSpace G] : ¬ (Rep.trivial k G (k × k)).IsFinDimContIndecomposable := by
  rintro ⟨-, hind⟩
  have ⟨_, hidem⟩ := TauCeti.indecomposable_iff_idempotent_eq_zero_or_id.mp hind
  let p₁ : Rep.trivial k G (k × k) ⟶ Rep.trivial k G (k × k) :=
    Rep.ofHom ⟨LinearMap.inl k k k ∘ₗ LinearMap.fst k k k, fun _ ↦ rfl⟩
  have hp₁ : p₁ ≫ p₁ = p₁ :=
    Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun ⟨x, y⟩ ↦ rfl))
  rcases hidem p₁ hp₁ with h0 | h1
  · exact one_ne_zero (congrArg Prod.fst (congrFun (congrArg (fun f ↦ (f.hom : (k × k) → _)) h0)
      (1, 0)))
  · exact one_ne_zero (congrArg Prod.snd (congrFun (congrArg (fun f ↦ (f.hom : (k × k) → _)) h1)
      (0, 1))).symm

/-- Isomorphism setoid on finite-dimensional continuous indecomposable representations. -/
def finDimContIndecomposableSetoid (k : Type v) [Field k] (G : Type u) [Group G]
    [TopologicalSpace G] : Setoid {M : Rep.{v} k G // M.IsFinDimContIndecomposable} where
  r M₁ M₂ := Nonempty (M₁.1 ≅ M₂.1)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩⟩

/-- Isomorphism classes of finite-dimensional continuous indecomposable $k$-representations. -/
abbrev FinDimContIndecomposableIsoClass (k : Type v) [Field k] (G : Type u) [Group G]
    [TopologicalSpace G] : Type (max u (v + 1)) :=
  Quotient (finDimContIndecomposableSetoid k G)

/-- Every continuous matrix representation into `Matrix.GeneralLinearGroup (Fin r) k` defines a
finite-dimensional continuous discrete representation. -/
lemma isFinDimContDiscrete_ofMatrixRep {k : Type v} [Field k] [TopologicalSpace k]
    [DiscreteTopology k] {G : Type u} [Group G] [TopologicalSpace G] {r : ℕ}
    (ρ : G →ₜ* Matrix.GeneralLinearGroup (Fin r) k) :
    (ofMatrixHom ρ.toMonoidHom).IsFinDimContDiscrete := by
  refine ⟨inferInstanceAs (Module.Finite k (Fin r → k)), ?_⟩
  have hker : (ofMatrixHom ρ.toMonoidHom).ρ.ker = ρ.toMonoidHom.ker := by
    ext g; simp only [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom]
    refine ⟨fun hg ↦ (Matrix.GeneralLinearGroup.toLin (n := Fin r) (R := k)).injective
        (Units.ext (hg.trans (congrArg Units.val (map_one _).symm))),
      fun hg ↦ (congrArg (fun u ↦ (Matrix.GeneralLinearGroup.toLin (n := Fin r) (R := k) u).val)
        hg).trans (congrArg Units.val (map_one _))⟩
  rw [hker]
  exact (isOpen_discrete ({1} : Set (Matrix.GeneralLinearGroup (Fin r) k))).preimage ρ.continuous

/-- Restriction along a surjective group homomorphism preserves and reflects indecomposability. -/
lemma indecomposable_res_iff {k : Type v} [Field k] {G Q : Type*} [Group G] [Group Q]
    {π : G →* Q} (hsurj : Function.Surjective π) (W : Rep.{v} k Q) :
    CategoryTheory.Indecomposable (Rep.res π W) ↔ CategoryTheory.Indecomposable W := by
  let F : Rep.{v} k Q ⥤ Rep.{v} k G := Rep.resFunctor π
  have : F.Full := Rep.full_res π hsurj
  refine ⟨fun hFW ↦ ?_, fun hW ↦
    F.indecomposable_obj_of_map_bijective hW ⟨F.map_injective, F.map_surjective⟩⟩
  rw [TauCeti.indecomposable_iff_idempotent_eq_zero_or_id] at hFW ⊢
  refine ⟨(Rep.isZero_res_iff π W).not.mp hFW.1, fun e he ↦ ?_⟩
  rcases hFW.2 (F.map e) (by rw [← F.map_comp, he]) with h0 | h1
  · exact Or.inl (F.map_injective (h0.trans (F.map_zero W W).symm))
  · exact Or.inr (F.map_injective (h1.trans (F.map_id W).symm))

/-- Descent of `M : Rep.{v} k G` along a surjective `π : G →* Q` with `π.ker ≤ M.ρ.ker`. -/
noncomputable def descendOfKerLe {k : Type v} [CommRing k] {G Q : Type*} [Group G] [Group Q]
    {π : G →* Q} (hsurj : Function.Surjective π) (M : Rep.{v} k G) (hker : π.ker ≤ M.ρ.ker) :
    Rep.{v} k Q :=
  let eQ : G ⧸ π.ker ≃* Q := QuotientGroup.quotientKerEquivOfSurjective π hsurj
  have : Representation.IsTrivial (M.ρ.comp π.ker.subtype) := ⟨fun g ↦ hker g.2⟩
  Rep.of ((M.ρ.ofQuotient π.ker).comp eQ.symm.toMonoidHom)

/-- Canonical isomorphism `Rep.res π (descendOfKerLe hsurj M hker) ≅ M`. -/
noncomputable def resDescendIso {k : Type v} [CommRing k] {G Q : Type*} [Group G] [Group Q]
    {π : G →* Q} (hsurj : Function.Surjective π) (M : Rep.{v} k G) (hker : π.ker ≤ M.ρ.ker) :
    Rep.res π (descendOfKerLe hsurj M hker) ≅ M :=
  Rep.mkIso <| .mk (LinearEquiv.refl k M.V) fun g ↦ LinearMap.ext fun (v : M.V) ↦ by
    let eQ : G ⧸ π.ker ≃* Q := QuotientGroup.quotientKerEquivOfSurjective π hsurj
    have hsymm : eQ.symm (π g) = (g : G ⧸ π.ker) := eQ.injective (eQ.apply_symm_apply (π g))
    have : Representation.IsTrivial (M.ρ.comp π.ker.subtype) := ⟨fun h ↦ hker h.2⟩
    exact (congrArg (fun q ↦ M.ρ.ofQuotient π.ker q v) hsymm).trans
      (Representation.ofQuotient_coe_apply M.ρ π.ker g v)

/-- Canonical isomorphism identifying `padicJordan k p m` with the pullback of
`zmodJordanMatrixRep k p N m hm` ($1 \le N$, $m \le p^N$). -/
noncomputable def padicJordanIsoResZMod (k : Type v) (p N m : ℕ) [CommRing k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k] (hN : 1 ≤ N) (hm : m ≤ p ^ N) :
    padicJordan k p m ≅
      Rep.res (PadicInt.toZModPowContinuousMonoidHom p N).toMonoidHom
        (ofMatrixHom (PadicInt.zmodJordanMatrixRep k p N m hm)) :=
  Rep.mkIso <| .mk (LinearEquiv.refl k (Fin m → k)) fun x ↦ LinearMap.ext fun v ↦
    congrArg (fun A : Matrix.GeneralLinearGroup (Fin m) k ↦
      (A : Matrix (Fin m) (Fin m) k).mulVec v)
      (PadicInt.padicJordanMatrixRep_eq_zmod_comp k p N m hN hm x)

/-- For $1 \le N$ and $1 \le m \le p^N$, the cyclic Jordan representation at level $N$
corresponds to the single uniserial module `UniserialTruncatedModule k (p ^ N) m`. -/
lemma nonempty_zmodJordan_linearEquiv_uniserial (k : Type v) (p N m : ℕ) [Field k] [CharP k p]
    [Fact p.Prime] (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hm : m ≤ p ^ N) :
    Nonempty (TruncatedCarrier (MonoidAlgebra.zmodPowAlgEquivTruncatedPoly k p N)
        (ofMatrixHom (PadicInt.zmodJordanMatrixRep k p N m hm)) ≃ₗ[TruncatedPolyAlg k (p ^ N)]
      UniserialTruncatedModule k (p ^ N) m) := by
  let φ := MonoidAlgebra.zmodPowAlgEquivTruncatedPoly k p N
  let Mz := ofMatrixHom (PadicInt.zmodJordanMatrixRep k p N m hm)
  have : Module.Finite k Mz := inferInstanceAs (Module.Finite k (Fin m → k))
  obtain ⟨s, d, hd, ⟨eSum⟩⟩ :=
    Polynomial.exists_directSum_uniserialTruncatedModule k (p ^ N) (TruncatedCarrier φ Mz)
  let toV : TruncatedCarrier φ Mz → Fin m → k := id
  have hXpow : ∀ (j : ℕ) (v : TruncatedCarrier φ Mz),
      toV ((truncatedPolyX k (p ^ N) ^ j : TruncatedPolyAlg k (p ^ N)) • v) =
        (Matrix.superdiagShift k m ^ j).mulVec (toV v) := by
    intro j
    induction j with
    | zero => intro v; rw [pow_zero, pow_zero, one_smul, Matrix.one_mulVec]
    | succ j ih =>
      intro v; rw [pow_succ', mul_smul]
      let u : TruncatedCarrier φ Mz :=
        (truncatedPolyX k (p ^ N) ^ j : TruncatedPolyAlg k (p ^ N)) • v
      have hu_eq : toV u = (Matrix.superdiagShift k m ^ j).mulVec (toV v) := ih v
      have h1 : toV ((truncatedPolyX k (p ^ N) : TruncatedPolyAlg k (p ^ N)) • u) =
          (Matrix.superdiagShift k m).mulVec (toV u) := by
        let uM : Mz.V := toV u
        have step1 : toV ((truncatedPolyX k (p ^ N) : TruncatedPolyAlg k (p ^ N)) • u) =
            (Mz.ρ (Multiplicative.ofAdd (1 : ZMod (p ^ N))) uM - uM : Mz.V) := by
          have h := LinearMap.congr_fun (congrArg Mz.ρ.asAlgebraHom
            (MonoidAlgebra.zmodPowAlgEquivTruncatedPoly_symm_root k p N)) uM
          rw [map_sub, map_one (Mz.ρ.asAlgebraHom), Representation.asAlgebraHom_single_one,
            LinearMap.sub_apply, one_apply_eq_self] at h
          exact h
        rw [step1]
        change ((PadicInt.zmodJordanMatrixRep k p N m hm (Multiplicative.ofAdd 1) :
            Matrix (Fin m) (Fin m) k).mulVec (toV u)) - toV u = _
        dsimp only [PadicInt.zmodJordanMatrixRep, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
        rw [ZMod.val_one'' (ne_of_gt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))),
          pow_one, Matrix.GeneralLinearGroup.val_unipotentJordanBlock, Matrix.add_mulVec,
          Matrix.one_mulVec, add_sub_cancel_left]
      rw [h1, hu_eq, Matrix.mulVec_mulVec, pow_succ']
  have hex_v : ∃ u : TruncatedCarrier φ Mz, (truncatedPolyX k (p ^ N) ^ (m - 1)) • u ≠ 0 := by
    by_contra! hall
    exact Matrix.superdiagShift_pow_ne_zero (k := k) (r := m) (m := m - 1) (by omega)
      (Matrix.toLin'.injective (LinearMap.ext fun v ↦ by
        rw [map_zero, LinearMap.zero_apply, Matrix.toLin'_apply]
        exact (hXpow (m - 1) v).symm.trans (hall v)))
  obtain ⟨u, hu⟩ := hex_v
  have heu : (truncatedPolyX k (p ^ N) ^ (m - 1)) • eSum u ≠ 0 := by
    rw [← eSum.map_smul]; exact fun h ↦ hu (eSum.injective (h.trans eSum.map_zero.symm))
  have hex_i : ∃ i₀ : Fin s, m ≤ d i₀ := by
    by_contra! hlt
    apply heu; ext i; rw [DirectSum.smul_apply, DirectSum.zero_apply]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show d i ≤ m - 1 by have := hlt i; omega)
    change Ideal.Quotient.mk (Ideal.span {truncatedPolyX k (p ^ N) ^ d i})
      (truncatedPolyX k (p ^ N) ^ (m - 1)) * eSum u i = 0
    rw [ht, pow_add, map_mul, Ideal.Quotient.mk_singleton_self, zero_mul, zero_mul]
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hfin_eq : m = ∑ i : Fin s, d i := by
    let _ : ∀ i : Fin s, Module.Finite k (UniserialTruncatedModule k (p ^ N) (d i)) :=
      fun i ↦ Polynomial.finite_uniserialTruncatedModule k (p ^ N) (d i)
    have hMdim : Module.finrank k (TruncatedCarrier φ Mz) = m := Module.finrank_fin_fun k
    rw [← hMdim, (eSum.restrictScalars k).finrank_eq,
      (DirectSum.linearEquivFunOnFintype k (Fin s) _).finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ Polynomial.finrank_uniserialTruncatedModule k (hd i).2
  have hsplit := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i₀)
  rw [← hfin_eq] at hsplit
  have herase0 : ∑ i ∈ Finset.univ.erase i₀, d i = 0 := by omega
  have hdi0 : d i₀ = m := by omega
  have huniq : ∀ i : Fin s, i = i₀ := fun i ↦ by
    by_contra hne
    have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j))
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
    have := (hd i).1; omega
  let proj : (⨁ i : Fin s, UniserialTruncatedModule k (p ^ N) (d i)) ≃ₗ[TruncatedPolyAlg k (p ^ N)]
      UniserialTruncatedModule k (p ^ N) (d i₀) :=
    { toFun := fun f ↦ f i₀
      invFun := fun v ↦ DirectSum.lof (TruncatedPolyAlg k (p ^ N)) (Fin s)
        (fun i ↦ UniserialTruncatedModule k (p ^ N) (d i)) i₀ v
      left_inv := fun f ↦ by ext i; rw [huniq i]; simp
      right_inv := fun _ ↦ by simp
      map_add' := fun f g ↦ DirectSum.add_apply f g i₀
      map_smul' := fun a f ↦ DirectSum.smul_apply a f i₀ }
  exact ⟨eSum.trans (hdi0 ▸ proj)⟩

/-- For every $m \ge 1$, `Rep.padicJordan k p m` is finite-dimensional, continuous discrete, and
indecomposable. -/
theorem isFinDimContIndecomposable_padicJordan (k : Type v) (p : ℕ) [Field k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k] {m : ℕ} (hm1 : 1 ≤ m) :
    (padicJordan k p m).IsFinDimContIndecomposable := by
  refine ⟨isFinDimContDiscrete_ofMatrixRep (PadicInt.padicJordanMatrixRep k p m), ?_⟩
  have hmp : m ≤ p ^ m := le_of_lt (m.lt_pow_self (Fact.out : p.Prime).one_lt)
  obtain ⟨eU⟩ := nonempty_zmodJordan_linearEquiv_uniserial k p m m hm1 hm1 hmp
  let φ := MonoidAlgebra.zmodPowAlgEquivTruncatedPoly k p m
  let Mz := ofMatrixHom (PadicInt.zmodJordanMatrixRep k p m m hmp)
  have hindMz : CategoryTheory.Indecomposable Mz :=
    (TruncatedCarrier.indecomposable_iff φ Mz).mpr
      ((Polynomial.isIndecomposable_uniserialTruncatedModule k hm1 hmp).of_linearEquiv eU.symm)
  exact ((indecomposable_res_iff (PadicInt.toZModPowContinuousMonoidHom_surjective p m) Mz).mpr
    hindMz).of_iso (padicJordanIsoResZMod k p m m hm1 hmp).symm

private noncomputable def resDirectSumIso {k : Type v} [CommRing k] {G Q : Type*} [Group G]
    [Group Q] {ι : Type} (π : G →* Q) (P : ι → Rep.{v} k Q) :
    Rep.res π (directSum P) ≅ directSum (fun i ↦ Rep.res π (P i)) :=
  Rep.mkIso <| .mk (LinearEquiv.refl k _) fun _ ↦ LinearMap.ext fun _ ↦ DFinsupp.ext fun _ ↦ rfl

/-- Every finite-dimensional continuous discrete $k$-representation of `Multiplicative ℤ_[p]` in
characteristic $p$ decomposes as a finite direct sum $\bigoplus_{i=1}^s J_{m_i}$ ($m_i \ge 1$). -/
theorem exists_directSum_padicJordan (k : Type v) (p : ℕ) [Field k] [CharP k p] [Fact p.Prime]
    [TopologicalSpace k] [DiscreteTopology k] (M : Rep.{v} k (Multiplicative ℤ_[p]))
    (hM : M.IsFinDimContDiscrete) :
    ∃ (s : ℕ) (m : Fin s → ℕ), (∀ i, 1 ≤ m i) ∧
      Nonempty (M ≅ directSum fun i ↦ padicJordan k p (m i)) := by
  obtain ⟨N, hN1, hkerN⟩ := PadicInt.exists_pos_ker_toZModPow_le_of_isOpen hM.2
  have hsurj := PadicInt.toZModPowContinuousMonoidHom_surjective p N
  let π := (PadicInt.toZModPowContinuousMonoidHom p N).toMonoidHom
  let W := descendOfKerLe hsurj M hkerN
  have : Module.Finite k M := hM.1
  have : Module.Finite k W := Module.Finite.equiv
    (Representation.equivOfIso (resDescendIso hsurj M hkerN)).symm.toLinearEquiv
  let φ := MonoidAlgebra.zmodPowAlgEquivTruncatedPoly k p N
  obtain ⟨s, m, hm, ⟨eSum⟩⟩ :=
    Polynomial.exists_directSum_uniserialTruncatedModule k (p ^ N) (TruncatedCarrier φ W)
  have hpiece := fun i : Fin s ↦
    nonempty_zmodJordan_linearEquiv_uniserial k p N (m i) hN1 (hm i).1 (hm i).2
  let Mz := fun i : Fin s ↦ ofMatrixHom (PadicInt.zmodJordanMatrixRep k p N (m i) (hm i).2)
  let eW : W ≅ directSum Mz := TruncatedCarrier.isoOfLinearEquiv φ <|
    eSum.trans ((DFinsupp.mapRange.linearEquiv fun i ↦ (Classical.choice (hpiece i)).symm).trans
      (TruncatedCarrier.directSumEquiv φ Mz).symm)
  exact ⟨s, m, fun i ↦ (hm i).1,
    ⟨(resDescendIso hsurj M hkerN).symm ≪≫ (Rep.resFunctor π).mapIso eW ≪≫ resDirectSumIso π Mz ≪≫
      directSumIsoCongr fun i ↦ (padicJordanIsoResZMod k p N (m i) hN1 (hm i).2).symm⟩⟩

/-- Krull--Schmidt permutation uniqueness for finite direct sums of `Rep.padicJordan` over
`Multiplicative ℤ_[p]`. -/
theorem exists_perm_of_directSum_padicJordan (k : Type v) (p : ℕ) [Field k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k] {s₁ s₂ : ℕ}
    {m₁ : Fin s₁ → ℕ} {m₂ : Fin s₂ → ℕ} (hm₁ : ∀ i, 1 ≤ m₁ i) (hm₂ : ∀ j, 1 ≤ m₂ j)
    (he : Nonempty ((directSum fun i ↦ padicJordan k p (m₁ i)) ≅
      (directSum fun j ↦ padicJordan k p (m₂ j)))) :
    ∃ σ : Fin s₁ ≃ Fin s₂, ∀ i, m₂ (σ i) = m₁ i := by
  obtain ⟨e₀⟩ := he
  let N := ∑ i : Fin s₁, m₁ i + ∑ j : Fin s₂, m₂ j + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN_pow : N ≤ p ^ N := le_of_lt (N.lt_pow_self (Fact.out : p.Prime).one_lt)
  have hm₁N : ∀ i, m₁ i ≤ p ^ N := fun i ↦ le_trans (le_trans
    (Finset.single_le_sum (fun a _ ↦ Nat.zero_le (m₁ a)) (Finset.mem_univ i))
    (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1))) hN_pow
  have hm₂N : ∀ j, m₂ j ≤ p ^ N := fun j ↦ le_trans (le_trans
    (Finset.single_le_sum (fun b _ ↦ Nat.zero_le (m₂ b)) (Finset.mem_univ j))
    (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1))) hN_pow
  let π := (PadicInt.toZModPowContinuousMonoidHom p N).toMonoidHom
  have hsurj := PadicInt.toZModPowContinuousMonoidHom_surjective p N
  let Mz₁ := fun i : Fin s₁ ↦ ofMatrixHom (PadicInt.zmodJordanMatrixRep k p N (m₁ i) (hm₁N i))
  let Mz₂ := fun j : Fin s₂ ↦ ofMatrixHom (PadicInt.zmodJordanMatrixRep k p N (m₂ j) (hm₂N j))
  let eRes₁ : Rep.res π (directSum Mz₁) ≅ directSum (fun i ↦ padicJordan k p (m₁ i)) :=
    resDirectSumIso π Mz₁ ≪≫
      directSumIsoCongr fun i ↦ (padicJordanIsoResZMod k p N (m₁ i) hN1 (hm₁N i)).symm
  let eRes₂ : Rep.res π (directSum Mz₂) ≅ directSum (fun j ↦ padicJordan k p (m₂ j)) :=
    resDirectSumIso π Mz₂ ≪≫
      directSumIsoCongr fun j ↦ (padicJordanIsoResZMod k p N (m₂ j) hN1 (hm₂N j)).symm
  have : (Rep.resFunctor (k := k) π).Full := Rep.full_res π hsurj
  let eZ : directSum Mz₁ ≅ directSum Mz₂ :=
    (Rep.resFunctor π).preimageIso (eRes₁ ≪≫ e₀ ≪≫ eRes₂.symm)
  let φ := MonoidAlgebra.zmodPowAlgEquivTruncatedPoly k p N
  have hu₁ := fun i ↦ nonempty_zmodJordan_linearEquiv_uniserial k p N (m₁ i) hN1 (hm₁ i) (hm₁N i)
  have hu₂ := fun j ↦ nonempty_zmodJordan_linearEquiv_uniserial k p N (m₂ j) hN1 (hm₂ j) (hm₂N j)
  let eFull := (DFinsupp.mapRange.linearEquiv fun i ↦ (Classical.choice (hu₁ i)).symm).trans
    ((TruncatedCarrier.directSumEquiv φ Mz₁).symm.trans
      ((TruncatedCarrier.linearEquivOfIso φ eZ).trans
        ((TruncatedCarrier.directSumEquiv φ Mz₂).trans
          (DFinsupp.mapRange.linearEquiv fun j ↦ Classical.choice (hu₂ j)))))
  exact Polynomial.exists_perm_of_directSum_uniserialTruncatedModule k (p ^ N)
    (fun i ↦ ⟨hm₁ i, hm₁N i⟩) (fun j ↦ ⟨hm₂ j, hm₂N j⟩) eFull

/-- Every finite-dimensional continuous indecomposable representation $M$ of $\mathbb{Z}_p$ is
isomorphic to `padicJordan k p (Module.finrank k M)`. -/
lemma nonempty_iso_padicJordan_finrank (k : Type v) (p : ℕ) [Field k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    (M : {M : Rep.{v} k (Multiplicative ℤ_[p]) // M.IsFinDimContIndecomposable}) :
    Nonempty (padicJordan k p (Module.finrank k M.1) ≅ M.1) := by
  obtain ⟨N, hN1, hkerN⟩ := PadicInt.exists_pos_ker_toZModPow_le_of_isOpen M.2.1.2
  have hsurj := PadicInt.toZModPowContinuousMonoidHom_surjective p N
  let π := (PadicInt.toZModPowContinuousMonoidHom p N).toMonoidHom
  let W := descendOfKerLe hsurj M.1 hkerN
  let eMW : Rep.res π W ≅ M.1 := resDescendIso hsurj M.1 hkerN
  have hindW : CategoryTheory.Indecomposable W :=
    (indecomposable_res_iff hsurj W).mp (M.2.2.of_iso eMW.symm)
  have : Module.Finite k M.1 := M.2.1.1
  have : Module.Finite k W := Module.Finite.equiv (Representation.equivOfIso eMW).symm.toLinearEquiv
  let φ := MonoidAlgebra.zmodPowAlgEquivTruncatedPoly k p N
  obtain ⟨r, hr1, hrN, ⟨eWU⟩⟩ := Polynomial.exists_uniserial_of_isIndecomposable k
    ((TruncatedCarrier.indecomposable_iff φ W).mp hindW)
  have hdimM : Module.finrank k M.1 = r :=
    (Representation.equivOfIso eMW).symm.toLinearEquiv.finrank_eq.trans
      ((eWU.restrictScalars k).finrank_eq.trans (Polynomial.finrank_uniserialTruncatedModule k hrN))
  obtain ⟨eJU⟩ := nonempty_zmodJordan_linearEquiv_uniserial k p N r hN1 hr1 hrN
  let Mz := ofMatrixHom (PadicInt.zmodJordanMatrixRep k p N r hrN)
  let eJW : Mz ≅ W := TruncatedCarrier.isoOfLinearEquiv φ (eJU.trans eWU.symm)
  exact ⟨(eqToIso (congrArg (padicJordan k p) hdimM)) ≪≫
    padicJordanIsoResZMod k p N r hN1 hrN ≪≫ (Rep.resFunctor π).mapIso eJW ≪≫ eMW⟩

/-- Canonical bijection between isomorphism classes of finite-dimensional continuous discrete
indecomposable $k$-representations of `Multiplicative ℤ_[p]` and `{m : ℕ // 1 ≤ m}` via
$k$-dimension. -/
noncomputable def padicContIndecomposableEquiv (k : Type v) (p : ℕ) [Field k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k] :
    FinDimContIndecomposableIsoClass k (Multiplicative ℤ_[p]) ≃ {m : ℕ // 1 ≤ m} where
  toFun := Quotient.lift
    (fun M ↦ ⟨Module.finrank k M.1, by
      have : Module.Finite k M.1 := M.2.1.1
      have : Nontrivial M.1.V :=
        not_subsingleton_iff_nontrivial.mp ((Rep.isZero_iff M.1).not.mp M.2.2.1)
      exact Module.finrank_pos⟩)
    (fun _ _ ⟨e⟩ ↦ Subtype.ext (Representation.equivOfIso e).toLinearEquiv.finrank_eq)
  invFun m := ⟦⟨padicJordan k p m.1, isFinDimContIndecomposable_padicJordan k p m.2⟩⟧
  left_inv := Quotient.ind fun M ↦ Quotient.sound (nonempty_iso_padicJordan_finrank k p M)
  right_inv m := Subtype.ext <| by
    change Module.finrank k (Fin m.1 → k) = m.1
    exact Module.finrank_fin_fun k

@[simp, grind =]
theorem val_padicContIndecomposableEquiv_mk (k : Type v) (p : ℕ) [Field k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    (M : {M : Rep.{v} k (Multiplicative ℤ_[p]) // M.IsFinDimContIndecomposable}) :
    (padicContIndecomposableEquiv k p ⟦M⟧).1 = Module.finrank k M.1 := rfl

end PadicClassification

end Rep

/-! ### 4. Prime-to-$p$ Open Quotients, External Character Twists, and Frobenius Twists -/

namespace TopologicalGroup

section ProfiniteConditions

universe u v

/-- A topological group $K$ has prime-to-$p$ open quotients if every open subgroup $U \le K$ has
finite index $[K : U] \ne 0$ with $p \nmid [K : U]$. -/
def HasPrimeToPOpenQuotients (p : ℕ) (K : Type*) [Group K] [TopologicalSpace K] : Prop :=
  ∀ U : OpenSubgroup K, (U : Subgroup K).FiniteIndex ∧ ¬ p ∣ (U : Subgroup K).index

@[simp, grind =]
theorem hasPrimeToPOpenQuotients_iff (p : ℕ) (K : Type*) [Group K] [TopologicalSpace K] :
    HasPrimeToPOpenQuotients p K ↔
      ∀ U : OpenSubgroup K, (U : Subgroup K).FiniteIndex ∧ ¬ p ∣ (U : Subgroup K).index := Iff.rfl

/-- Under `HasPrimeToPOpenQuotients p K`, the quotient by any open subgroup is finite. -/
theorem HasPrimeToPOpenQuotients.finite_quotient {p : ℕ} {K : Type*} [Group K]
    [TopologicalSpace K] (hK : HasPrimeToPOpenQuotients p K) {U : Subgroup K}
    (hU : IsOpen (U : Set K)) : Finite (K ⧸ U) := by
  have : U.FiniteIndex := (hK ⟨U, hU⟩).1
  exact Subgroup.finite_quotient_of_finiteIndex

/-- Under `HasPrimeToPOpenQuotients p K`, $p$ does not divide the cardinality of any open
quotient $K / U$. -/
theorem HasPrimeToPOpenQuotients.not_dvd_card_quotient {p : ℕ} {K : Type*} [Group K]
    [TopologicalSpace K] (hK : HasPrimeToPOpenQuotients p K) {U : Subgroup K}
    (hU : IsOpen (U : Set K)) : ¬ p ∣ Nat.card (K ⧸ U) :=
  (hK ⟨U, hU⟩).2

/-- `HasPrimeToPOpenQuotients` is closed under binary products of topological groups. -/
theorem HasPrimeToPOpenQuotients.prod {p : ℕ} [Fact p.Prime] {K₁ K₂ : Type*}
    [Group K₁] [TopologicalSpace K₁] [Group K₂] [TopologicalSpace K₂]
    (h₁ : HasPrimeToPOpenQuotients p K₁) (h₂ : HasPrimeToPOpenQuotients p K₂) :
    HasPrimeToPOpenQuotients p (K₁ × K₂) := by
  intro U
  let U₁ : Subgroup K₁ := (U : Subgroup (K₁ × K₂)).comap (MonoidHom.inl K₁ K₂)
  let U₂ : Subgroup K₂ := (U : Subgroup (K₁ × K₂)).comap (MonoidHom.inr K₁ K₂)
  have hU₁ : IsOpen (U₁ : Set K₁) := U.isOpen.preimage (continuous_id.prodMk continuous_const)
  have hU₂ : IsOpen (U₂ : Set K₂) := U.isOpen.preimage (continuous_const.prodMk continuous_id)
  have : Finite (K₁ ⧸ U₁) := h₁.finite_quotient hU₁
  have : Finite (K₂ ⧸ U₂) := h₂.finite_quotient hU₂
  let W : Subgroup (K₁ × K₂) := U₁.prod U₂
  have hWU : W ≤ (U : Subgroup (K₁ × K₂)) := fun ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ↦ by
    simpa using U.mul_mem hx₁ hx₂
  have : Finite ((K₁ × K₂) ⧸ W) := Finite.of_equiv _ (QuotientGroup.prodEquiv U₁ U₂).symm
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hcardW : W.index = Nat.card (K₁ ⧸ U₁) * Nat.card (K₂ ⧸ U₂) := by
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.prodEquiv U₁ U₂), Nat.card_prod]
  refine ⟨Subgroup.finiteIndex_of_le hWU, fun hp ↦ ?_⟩
  exact ((Fact.out : p.Prime).dvd_mul.mp
    (hcardW ▸ dvd_trans hp (Subgroup.index_dvd_of_le hWU))).elim
    (h₁.not_dvd_card_quotient hU₁) (h₂.not_dvd_card_quotient hU₂)

/-- Negative witness: `Multiplicative (ZMod p)` does not have prime-to-$p$ open quotients. -/
theorem not_hasPrimeToPOpenQuotients_zmod_prime (p : ℕ) [Fact p.Prime] :
    ¬ HasPrimeToPOpenQuotients p (Multiplicative (ZMod p)) := fun h ↦ by
  have hndvd := h.not_dvd_card_quotient (U := ⊥) (isOpen_discrete _)
  rw [← Subgroup.index, Subgroup.index_bot, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card] at hndvd
  exact hndvd (dvd_refl p)

/-- Condition that a topological group $K$ admits only finitely many continuous characters
$K \to_{\mathrm{t}\ast} k^\times$ of any fixed positive exponent $n > 0$. -/
def HasFiniteBoundedExpContChars (k : Type v) [Monoid k] [TopologicalSpace k]
    (K : Type u) [Group K] [TopologicalSpace K] : Prop :=
  ∀ n : ℕ, 0 < n → {χ : K →ₜ* kˣ | ∀ x : K, χ x ^ n = 1}.Finite

@[simp, grind =]
theorem hasFiniteBoundedExpContChars_iff (k : Type v) [Monoid k] [TopologicalSpace k]
    (K : Type u) [Group K] [TopologicalSpace K] :
    HasFiniteBoundedExpContChars k K ↔
      ∀ n : ℕ, 0 < n → {χ : K →ₜ* kˣ | ∀ x : K, χ x ^ n = 1}.Finite := Iff.rfl

/-- `HasFiniteBoundedExpContChars` is closed under binary products of topological groups. -/
theorem HasFiniteBoundedExpContChars.prod {k : Type v} [Monoid k] [TopologicalSpace k]
    {K₁ K₂ : Type*} [Group K₁] [TopologicalSpace K₁] [Group K₂] [TopologicalSpace K₂]
    (h₁ : HasFiniteBoundedExpContChars k K₁) (h₂ : HasFiniteBoundedExpContChars k K₂) :
    HasFiniteBoundedExpContChars k (K₁ × K₂) := fun n hn ↦ by
  have : Finite {χ : K₁ →ₜ* kˣ | ∀ x, χ x ^ n = 1} := h₁ n hn
  have : Finite {χ : K₂ →ₜ* kˣ | ∀ y, χ y ^ n = 1} := h₂ n hn
  let inlC : K₁ →ₜ* K₁ × K₂ := ⟨MonoidHom.inl K₁ K₂, continuous_id.prodMk continuous_const⟩
  let inrC : K₂ →ₜ* K₁ × K₂ := ⟨MonoidHom.inr K₁ K₂, continuous_const.prodMk continuous_id⟩
  refine Finite.of_injective
    (fun (χ : {χ : K₁ × K₂ →ₜ* kˣ | ∀ z, χ z ^ n = 1}) ↦
      ((⟨χ.1.comp inlC, fun x ↦ χ.2 (x, 1)⟩ : {χ : K₁ →ₜ* kˣ | ∀ x, χ x ^ n = 1}),
       (⟨χ.1.comp inrC, fun y ↦ χ.2 (1, y)⟩ : {χ : K₂ →ₜ* kˣ | ∀ y, χ y ^ n = 1})))
    fun a b hab ↦ Subtype.ext <| ContinuousMonoidHom.ext fun ⟨x, y⟩ ↦ by
      have hx : a.1 (x, 1) = b.1 (x, 1) := congrArg (fun p ↦ p.1.1 x) hab
      have hy : a.1 (1, y) = b.1 (1, y) := congrArg (fun p ↦ p.2.1 y) hab
      have hxy : (x, y) = (x, (1 : K₂)) * ((1 : K₁), y) := by simp
      rw [hxy, map_mul, map_mul, hx, hy]

/-- Negative witness: $\prod_{m \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ into $\mathbb{Q}^\times$
has infinitely many continuous characters of exponent $2$. -/
theorem not_hasFiniteBoundedExpContChars_pi_nat_zmodTwo :
    ¬ HasFiniteBoundedExpContChars ℚ (∀ _ : ℕ, Multiplicative (ZMod 2)) := fun hfin ↦ by
  let sgn : Multiplicative (ZMod 2) →* ℚˣ :=
    { toFun := fun z ↦ if Multiplicative.toAdd z = 0 then 1 else -1
      map_one' := rfl
      map_mul' := fun a b ↦ by
        rw [toAdd_mul]
        have hiff : ∀ za zb : ZMod 2, za + zb = 0 ↔ (za = 0 ↔ zb = 0) := by decide
        generalize Multiplicative.toAdd a = za, Multiplicative.toAdd b = zb
        by_cases ha : za = 0 <;> by_cases hb : zb = 0
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
        · have hab : za + zb = 0 := (hiff za zb).mpr (by simp [ha, hb])
          simp only [ha, hb, hab, ↓reduceIte]; exact Units.ext (by norm_num) }
  let coord : ℕ → {χ : (∀ _ : ℕ, Multiplicative (ZMod 2)) →ₜ* ℚˣ | ∀ x, χ x ^ 2 = 1} := fun m ↦
    ⟨{ toFun := fun f ↦ sgn (f m), map_one' := sgn.map_one
       map_mul' := fun f g ↦ sgn.map_mul (f m) (g m)
       continuous_toFun := continuous_of_discreteTopology.comp (continuous_apply m) },
     fun x ↦ by
       change (if Multiplicative.toAdd (x m) = 0 then (1 : ℚˣ) else -1) ^ 2 = 1
       split_ifs
       · exact one_pow 2
       · exact Units.ext (by norm_num)⟩
  have : Finite {χ : (∀ _ : ℕ, Multiplicative (ZMod 2)) →ₜ* ℚˣ | ∀ x, χ x ^ 2 = 1} :=
    hfin 2 (by omega)
  refine Infinite.not_finite (α := ℕ) (Finite.of_injective coord fun m₁ m₂ heq ↦ ?_)
  by_contra hne
  let e₁ : ∀ _ : ℕ, Multiplicative (ZMod 2) :=
    fun n ↦ if n = m₁ then Multiplicative.ofAdd (1 : ZMod 2) else 1
  have hval := congrArg (fun u ↦ (u.1 e₁ : ℚ)) heq
  have h1 : (coord m₁).1 e₁ = -1 := by
    change sgn (if m₁ = m₁ then Multiplicative.ofAdd (1 : ZMod 2) else 1) = -1
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [sgn, h10]
  have h2 : (coord m₂).1 e₁ = 1 := by
    change sgn (if m₂ = m₁ then Multiplicative.ofAdd (1 : ZMod 2) else 1) = 1
    simp [Ne.symm hne]
  rw [h1, h2] at hval; norm_num at hval

end ProfiniteConditions

end TopologicalGroup

namespace Matrix.GeneralLinearGroup

/-- Entrywise $p^e$-Frobenius group endomorphism $(a_{ij}) \mapsto (a_{ij}^{p^e})$ on
`Matrix.GeneralLinearGroup (Fin r) k` in prime characteristic $p$. -/
def frobTwistHom (k : Type*) [CommRing k] (p e : ℕ) [CharP k p] [Fact p.Prime] (r : ℕ) :
    Matrix.GeneralLinearGroup (Fin r) k →* Matrix.GeneralLinearGroup (Fin r) k :=
  @Matrix.GeneralLinearGroup.map (Fin r) _ _ k _ k _
    (@iterateFrobenius k _ p e (ExpChar.prime Fact.out))

@[simp, grind =]
theorem val_frobTwistHom_apply (k : Type*) [CommRing k] (p e : ℕ) [CharP k p] [Fact p.Prime]
    (r : ℕ) (A : Matrix.GeneralLinearGroup (Fin r) k) (i j : Fin r) :
    (frobTwistHom k p e r A : Matrix (Fin r) (Fin r) k) i j = A i j ^ (p ^ e) := by
  have : ExpChar k p := ExpChar.prime Fact.out
  exact (Matrix.GeneralLinearGroup.map_apply (iterateFrobenius k p e) i j A).trans
    (iterateFrobenius_def p e _)

/-- Because `unipotentJordanBlock k r` has entries in $\{0, 1\}$, it is fixed by `frobTwistHom`. -/
theorem frobTwistHom_unipotentJordanBlock (k : Type*) [CommRing k] (p e : ℕ) [CharP k p]
    [Fact p.Prime] (r : ℕ) :
    frobTwistHom k p e r (unipotentJordanBlock k r) = unipotentJordanBlock k r := by
  have : ExpChar k p := ExpChar.prime Fact.out
  refine (Matrix.GeneralLinearGroup.map_iterateFrobenius_eq_self_iff p e _).mpr fun i j ↦ ?_
  rw [val_unipotentJordanBlock, Matrix.add_apply, Matrix.one_apply, Matrix.superdiagShift_apply]
  refine add_mem ?_ ?_ <;> (split_ifs <;> simp)

/-- Entrywise $p^e$-Frobenius twist $\rho^{(p^e)}$ of a continuous matrix representation
`G →ₜ* Matrix.GeneralLinearGroup (Fin r) k`. -/
def frobTwistMatrixRep {G : Type*} [Group G] [TopologicalSpace G]
    {k : Type*} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    (p e : ℕ) [CharP k p] [Fact p.Prime] {r : ℕ}
    (ρ : G →ₜ* Matrix.GeneralLinearGroup (Fin r) k) :
    G →ₜ* Matrix.GeneralLinearGroup (Fin r) k where
  toFun g := frobTwistHom k p e r (ρ g)
  map_one' := by simp
  map_mul' _ _ := by simp
  continuous_toFun := (continuous_discrete_rng.mpr fun _ ↦ isOpen_discrete _).comp ρ.continuous

@[simp, grind =]
theorem frobTwistMatrixRep_apply {G : Type*} [Group G] [TopologicalSpace G]
    {k : Type*} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    (p e : ℕ) [CharP k p] [Fact p.Prime] {r : ℕ}
    (ρ : G →ₜ* Matrix.GeneralLinearGroup (Fin r) k) (g : G) :
    frobTwistMatrixRep p e ρ g = frobTwistHom k p e r (ρ g) := rfl

/-- `PadicInt.padicJordanMatrixRep` is fixed by the entrywise $p^e$-Frobenius twist. -/
theorem frobTwistMatrixRep_padicJordanMatrixRep (k : Type*) (p e : ℕ) [CommRing k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k] (m : ℕ) :
    frobTwistMatrixRep p e (PadicInt.padicJordanMatrixRep k p m) =
      PadicInt.padicJordanMatrixRep k p m := by
  rw [PadicInt.continuousMonoidHom_padic_ext_iff p, frobTwistMatrixRep_apply,
    PadicInt.padicJordanMatrixRep_ofAdd_one, frobTwistHom_unipotentJordanBlock]

end Matrix.GeneralLinearGroup

/-- Underlying vector-space carrier for the scalar $p^e$-Frobenius twist $V^{(p^e)}$. -/
@[ext]
structure FrobTwistSpace (p e : ℕ) (V : Type*) : Type _ where
  /-- Construct a vector in `FrobTwistSpace` from its underlying element in $V$. -/
  ofVal ::
  /-- Underlying element of $V$. -/
  val : V

namespace FrobTwistSpace

/-- Canonical bijection between `FrobTwistSpace p e V` and $V$. -/
def equiv (p e : ℕ) (V : Type*) : FrobTwistSpace p e V ≃ V :=
  ⟨FrobTwistSpace.val, FrobTwistSpace.ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Underlying additive commutative group structure on `FrobTwistSpace p e V`. -/
instance {p e : ℕ} {V : Type*} [AddCommGroup V] : AddCommGroup (FrobTwistSpace p e V) :=
  (equiv p e V).addCommGroup

@[simp]
theorem val_zero {p e : ℕ} {V : Type*} [AddCommGroup V] : (0 : FrobTwistSpace p e V).val = 0 := rfl

@[simp]
theorem val_add {p e : ℕ} {V : Type*} [AddCommGroup V] (x y : FrobTwistSpace p e V) :
    (x + y).val = x.val + y.val := rfl

/-- Scalar multiplication $c \bullet x = \sigma_e^{-1}(c) x$ on `FrobTwistSpace p e V`. -/
noncomputable instance {k : Type*} (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p] [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module k V] : SMul k (FrobTwistSpace p e V) where
  smul c x := ⟨(iterateFrobeniusEquiv k p e).symm c • x.val⟩

@[simp]
theorem val_smul {k : Type*} (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p] [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module k V] (c : k) (x : FrobTwistSpace p e V) :
    (c • x).val = (iterateFrobeniusEquiv k p e).symm c • x.val := rfl

/-- Twisted $k$-vector space structure on `FrobTwistSpace p e V`. -/
noncomputable instance {k : Type*} (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p] [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module k V] : Module k (FrobTwistSpace p e V) where
  one_smul _ := FrobTwistSpace.ext (by simp)
  mul_smul _ _ _ := FrobTwistSpace.ext (by simp [mul_smul])
  smul_zero _ := FrobTwistSpace.ext (by simp)
  smul_add _ _ _ := FrobTwistSpace.ext (by simp)
  add_smul _ _ _ := FrobTwistSpace.ext (by simp [add_smul])
  zero_smul _ := FrobTwistSpace.ext (by simp)

/-- Coordinatewise $p^e$-th power $k$-linear isomorphism on `Fin r → k`. -/
noncomputable def piFinLinearEquiv {k : Type*} (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p]
    [Fact p.Prime] (r : ℕ) : FrobTwistSpace p e (Fin r → k) ≃ₗ[k] (Fin r → k) where
  toFun v i := iterateFrobeniusEquiv k p e (v.val i)
  invFun w := ⟨fun i ↦ (iterateFrobeniusEquiv k p e).symm (w i)⟩
  left_inv _ := FrobTwistSpace.ext (_root_.funext fun _ ↦
    (iterateFrobeniusEquiv k p e).symm_apply_apply _)
  right_inv w := _root_.funext fun i ↦ (iterateFrobeniusEquiv k p e).apply_symm_apply (w i)
  map_add' _ _ := _root_.funext fun _ ↦ map_add (iterateFrobeniusEquiv k p e) _ _
  map_smul' c v := _root_.funext fun i ↦ by
    change iterateFrobeniusEquiv k p e (((iterateFrobeniusEquiv k p e).symm c • v.val) i) =
      c * iterateFrobeniusEquiv k p e (v.val i)
    rw [Pi.smul_apply, smul_eq_mul, map_mul, (iterateFrobeniusEquiv k p e).apply_symm_apply]

/-- Functorial $k$-linear equivalence on `FrobTwistSpace` induced by a $k$-linear equivalence. -/
noncomputable def congr {k : Type*} (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p]
    [Fact p.Prime] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (eL : V ≃ₗ[k] W) : FrobTwistSpace p e V ≃ₗ[k] FrobTwistSpace p e W where
  toFun x := ⟨eL x.val⟩
  invFun y := ⟨eL.symm y.val⟩
  left_inv _ := FrobTwistSpace.ext (eL.symm_apply_apply _)
  right_inv _ := FrobTwistSpace.ext (eL.apply_symm_apply _)
  map_add' _ _ := FrobTwistSpace.ext (eL.map_add _ _)
  map_smul' c _ := FrobTwistSpace.ext (eL.map_smul ((iterateFrobeniusEquiv k p e).symm c) _)

@[simp, grind =]
theorem val_congr {k : Type*} (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p] [Fact p.Prime]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (eL : V ≃ₗ[k] W) (x : FrobTwistSpace p e V) :
    (congr p e eL x).val = eL x.val := rfl

@[simp, grind =]
theorem val_congr_symm {k : Type*} (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p] [Fact p.Prime]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (eL : V ≃ₗ[k] W) (y : FrobTwistSpace p e W) :
    ((congr p e eL).symm y).val = eL.symm y.val := rfl

@[simp]
theorem congr_refl {k : Type*} (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p] [Fact p.Prime]
    (V : Type*) [AddCommGroup V] [Module k V] :
    congr p e (LinearEquiv.refl k V) = LinearEquiv.refl k (FrobTwistSpace p e V) :=
  LinearEquiv.ext fun _ ↦ rfl

@[simp]
theorem congr_symm {k : Type*} (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p] [Fact p.Prime]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (eL : V ≃ₗ[k] W) :
    (congr p e eL).symm = congr p e eL.symm :=
  LinearEquiv.ext fun _ ↦ rfl

@[simp]
theorem congr_trans {k : Type*} (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p] [Fact p.Prime]
    {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (e₁ : U ≃ₗ[k] V) (e₂ : V ≃ₗ[k] W) :
    (congr p e e₁).trans (congr p e e₂) = congr p e (e₁.trans e₂) :=
  LinearEquiv.ext fun _ ↦ rfl

/-- `FrobTwistSpace p e V` preserves finite-dimensionality over an algebraically closed field. -/
instance {k : Type*} (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p] [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V] :
    Module.Finite k (FrobTwistSpace p e V) :=
  let eB : V ≃ₗ[k] (Fin (Module.finrank k V) → k) :=
    LinearEquiv.ofFinrankEq V _ (Module.finrank_fin_fun k).symm
  Module.Finite.equiv ((congr p e eB).trans (piFinLinearEquiv p e (Module.finrank k V))).symm

/-- Scalar $p^e$-Frobenius twisting preserves $k$-dimension over an algebraically closed field. -/
theorem finrank_eq {k : Type*} (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p] [Fact p.Prime]
    (V : Type*) [AddCommGroup V] [Module k V] [Module.Finite k V] :
    Module.finrank k (FrobTwistSpace p e V) = Module.finrank k V :=
  let eB : V ≃ₗ[k] (Fin (Module.finrank k V) → k) :=
    LinearEquiv.ofFinrankEq V _ (Module.finrank_fin_fun k).symm
  ((congr p e eB).trans (piFinLinearEquiv p e (Module.finrank k V))).finrank_eq.trans
    (Module.finrank_fin_fun k)

end FrobTwistSpace

namespace Rep

section TwistsAndMatrixClasses

universe u v w

/-- External character twist $\chi \boxtimes N \in \mathrm{Rep}_k(K \times H)$ on the underlying
vector space of $N$ with action $(x, h) \cdot w = \chi(x)\,(h \cdot w)$. -/
noncomputable def externalCharTwist {k : Type v} [CommRing k] [TopologicalSpace k]
    {K : Type u} [Group K] [TopologicalSpace K] {H : Type w} [Group H]
    (χ : K →ₜ* kˣ) (N : Rep.{v} k H) : Rep.{v} k (K × H) :=
  Rep.of (X := N.V)
    { toFun := fun xh ↦ (χ xh.1 : k) • N.ρ xh.2
      map_one' := LinearMap.ext fun w ↦ by
        change ((χ 1 : k) • N.ρ 1) w = w; simp
      map_mul' := fun a b ↦ LinearMap.ext fun w ↦ by
        change ((χ (a.1 * b.1) : k) • N.ρ (a.2 * b.2)) w =
          (χ a.1 : k) • N.ρ a.2 ((χ b.1 : k) • N.ρ b.2 w)
        rw [map_mul, Units.val_mul, map_mul, LinearMap.smul_apply, mul_apply_eq_comp,
          map_smul, smul_smul] }

@[simp, grind =]
theorem externalCharTwist_ρ_apply {k : Type v} [CommRing k] [TopologicalSpace k]
    {K : Type u} [Group K] [TopologicalSpace K] {H : Type w} [Group H]
    (χ : K →ₜ* kˣ) (N : Rep.{v} k H) (x : K) (h : H) (w : N.V) :
    (externalCharTwist χ N).ρ (x, h) w = (χ x : k) • N.ρ h w := rfl

/-- Standard building block $B(\chi, m) = \chi \boxtimes J_m$ on $K \times \mathbb{Z}_p$. -/
noncomputable abbrev prodPadicBlock (k : Type v) (p : ℕ) [CommRing k] [CharP k p] [Fact p.Prime]
    [TopologicalSpace k] [DiscreteTopology k] {K : Type u} [Group K] [TopologicalSpace K]
    (χ : K →ₜ* kˣ) (m : ℕ) : Rep.{v} k (K × Multiplicative ℤ_[p]) :=
  externalCharTwist χ (padicJordan k p m)

/-- External character twisting preserves `IsFinDimContDiscrete`. -/
theorem isFinDimContDiscrete_externalCharTwist {k : Type v} [Field k] [TopologicalSpace k]
    [DiscreteTopology k] {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (χ : K →ₜ* kˣ) {N : Rep.{v} k H} (hN : N.IsFinDimContDiscrete) :
    (externalCharTwist χ N).IsFinDimContDiscrete := by
  refine ⟨hN.1, ?_⟩
  have hUK : IsOpen (χ.toMonoidHom.ker : Set K) :=
    (isOpen_discrete ({1} : Set kˣ)).preimage χ.continuous
  have hle : χ.toMonoidHom.ker.prod N.ρ.ker ≤ (externalCharTwist χ N).ρ.ker :=
    fun ⟨x, h⟩ ⟨hx, hh⟩ ↦ LinearMap.ext fun (w : N.V) ↦ by
      have hx1 : (χ x : k) = 1 := congrArg Units.val hx
      have hh1 : N.ρ h w = w := LinearMap.congr_fun hh w
      change (χ x : k) • N.ρ h w = w; rw [hx1, hh1, one_smul]
  exact Subgroup.isOpen_mono hle (hUK.prod hN.2)

/-- For $m \ge 1$, `prodPadicBlock k p χ m` is finite-dimensional, continuous discrete, and
indecomposable. -/
theorem isFinDimContIndecomposable_prodPadicBlock (k : Type v) (p : ℕ) [Field k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (χ : K →ₜ* kˣ) {m : ℕ} (hm : 1 ≤ m) :
    (prodPadicBlock k p χ m).IsFinDimContIndecomposable := by
  have hJ := isFinDimContIndecomposable_padicJordan k p hm
  refine ⟨isFinDimContDiscrete_externalCharTwist χ hJ.1, ?_⟩
  have ⟨hz, hidem⟩ := TauCeti.indecomposable_iff_idempotent_eq_zero_or_id.mp hJ.2
  rw [TauCeti.indecomposable_iff_idempotent_eq_zero_or_id]
  refine ⟨fun h0 ↦ hz ((Rep.isZero_iff _).mpr ((Rep.isZero_iff (prodPadicBlock k p χ m)).mp h0)),
    fun e he ↦ ?_⟩
  let eJ : padicJordan k p m ⟶ padicJordan k p m :=
    Rep.ofHom ⟨e.hom.toLinearMap, fun z ↦ LinearMap.ext fun (v : Fin m → k) ↦ by
      have hc := Rep.hom_comm_apply e (1, z) v
      change e.hom.toLinearMap ((χ 1 : k) • (padicJordan k p m).ρ z v) =
        (χ 1 : k) • (padicJordan k p m).ρ z (e.hom.toLinearMap v) at hc
      rw [map_one, Units.val_one, one_smul, one_smul] at hc
      exact hc⟩
  rcases hidem eJ (Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun v ↦ congrArg (fun f ↦ f.hom v) he))) with h0 | h1
  · exact Or.inl (Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun v ↦ congrArg (fun f ↦ f.hom v) h0)))
  · exact Or.inr (Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun v ↦ congrArg (fun f ↦ f.hom v) h1)))

/-- Scalar $p^e$-Frobenius twist $M^{(p^e)} \in \mathrm{Rep}_k(G)$ over an algebraically closed
field $k$ of characteristic $p$. -/
noncomputable def frobTwist {k : Type v} (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p]
    [Fact p.Prime] {G : Type u} [Group G] (M : Rep.{v} k G) : Rep.{v} k G :=
  Rep.of (X := FrobTwistSpace p e M.V)
    { toFun := fun g ↦
        { toFun := fun v ↦ ⟨M.ρ g v.val⟩
          map_add' := fun x y ↦ FrobTwistSpace.ext (map_add (M.ρ g) x.val y.val)
          map_smul' := fun c x ↦ FrobTwistSpace.ext
            (map_smul (M.ρ g) ((iterateFrobeniusEquiv k p e).symm c) x.val) }
      map_one' := LinearMap.ext fun v ↦ FrobTwistSpace.ext <| by
        change M.ρ 1 v.val = v.val; rw [map_one, one_apply_eq_self]
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun v ↦ FrobTwistSpace.ext <| by
        change M.ρ (g₁ * g₂) v.val = M.ρ g₁ (M.ρ g₂ v.val); rw [map_mul]; rfl }

/-- Scalar $p^e$-Frobenius twisting preserves `IsFinDimContDiscrete`. -/
theorem isFinDimContDiscrete_frobTwist {k : Type v} (p e : ℕ) [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    {M : Rep.{v} k G} (hM : M.IsFinDimContDiscrete) :
    (M.frobTwist p e).IsFinDimContDiscrete := by
  have : Module.Finite k M.V := hM.1
  refine ⟨inferInstanceAs (Module.Finite k (FrobTwistSpace p e M.V)), ?_⟩
  have hker : (M.frobTwist p e).ρ.ker = M.ρ.ker := by
    ext g; simp only [MonoidHom.mem_ker]
    refine ⟨fun hg ↦ LinearMap.ext fun w ↦
      congrArg FrobTwistSpace.val (LinearMap.congr_fun hg ⟨w⟩),
      fun hg ↦ LinearMap.ext fun v ↦ FrobTwistSpace.ext (LinearMap.congr_fun hg v.val)⟩
  rw [hker]; exact hM.2

/-- Isomorphism setoid on finite-dimensional continuous discrete representations. -/
def finDimContDiscreteSetoid (k : Type v) [Field k] (G : Type u) [Group G] [TopologicalSpace G] :
    Setoid {M : Rep.{v} k G // M.IsFinDimContDiscrete} where
  r M₁ M₂ := Nonempty (M₁.1 ≅ M₂.1)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩⟩

/-- Isomorphism classes of finite-dimensional continuous discrete $k$-representations of $G$. -/
abbrev FinDimContDiscreteIsoClass (k : Type v) [Field k] (G : Type u) [Group G]
    [TopologicalSpace G] : Type (max u (v + 1)) :=
  Quotient (finDimContDiscreteSetoid k G)

/-- Underlying $k$-dimension of an isomorphism class in `FinDimContDiscreteIsoClass k G`. -/
noncomputable def finrankIsoClass {k : Type v} [Field k] {G : Type u} [Group G]
    [TopologicalSpace G] : FinDimContDiscreteIsoClass k G → ℕ :=
  Quotient.lift (fun M ↦ Module.finrank k M.1)
    fun _ _ ⟨e⟩ ↦ (Representation.equivOfIso e).toLinearEquiv.finrank_eq

@[simp, grind =]
theorem finrankIsoClass_mk {k : Type v} [Field k] {G : Type u} [Group G] [TopologicalSpace G]
    (M : {M : Rep.{v} k G // M.IsFinDimContDiscrete}) :
    finrankIsoClass ⟦M⟧ = Module.finrank k M.1 := rfl

/-- Induced $p^e$-Frobenius twist on `FinDimContDiscreteIsoClass k G`. -/
noncomputable def frobTwistIsoClass (k : Type v) (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p]
    [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G] :
    FinDimContDiscreteIsoClass k G → FinDimContDiscreteIsoClass k G :=
  Quotient.map' (fun M ↦ ⟨M.1.frobTwist p e, isFinDimContDiscrete_frobTwist p e M.2⟩)
    fun _ _ ⟨eIso⟩ ↦ ⟨Rep.mkIso <| .mk
      (FrobTwistSpace.congr p e (Representation.equivOfIso eIso).toLinearEquiv)
      fun g ↦ LinearMap.ext fun v ↦ FrobTwistSpace.ext (Rep.hom_comm_apply eIso.hom g v.val)⟩

@[simp, grind =]
theorem frobTwistIsoClass_mk (k : Type v) (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p]
    [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    (M : {M : Rep.{v} k G // M.IsFinDimContDiscrete}) :
    frobTwistIsoClass k p e ⟦M⟧ = ⟦⟨M.1.frobTwist p e, isFinDimContDiscrete_frobTwist p e M.2⟩⟧ :=
  rfl

/-- $\mathrm{GL}_r(k)$-conjugacy setoid on continuous matrix representations
`G →ₜ* Matrix.GeneralLinearGroup (Fin r) k`. -/
def contMatrixRepSetoid (k : Type v) [Field k] [TopologicalSpace k]
    (G : Type u) [Group G] [TopologicalSpace G] (r : ℕ) :
    Setoid (G →ₜ* Matrix.GeneralLinearGroup (Fin r) k) where
  r ρ₁ ρ₂ := ∃ P : Matrix.GeneralLinearGroup (Fin r) k, ∀ g : G, ρ₁ g = P⁻¹ * ρ₂ g * P
  iseqv := ⟨fun _ ↦ ⟨1, fun _ ↦ by simp⟩,
    fun ⟨P, hP⟩ ↦ ⟨P⁻¹, fun g ↦ by rw [hP g]; group⟩,
    fun ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ ↦ ⟨P₂ * P₁, fun g ↦ by rw [h₁ g, h₂ g]; group⟩⟩

/-- $\mathrm{GL}_r(k)$-conjugacy classes of continuous matrix representations. -/
abbrev ContMatrixRepIsoClass (k : Type v) [Field k] [TopologicalSpace k]
    (G : Type u) [Group G] [TopologicalSpace G] (r : ℕ) : Type (max u v) :=
  Quotient (contMatrixRepSetoid k G r)

/-- Induced entrywise $p^e$-Frobenius twist on `ContMatrixRepIsoClass k G r`. -/
noncomputable def frobTwistMatrixIsoClass (k : Type v) (p e : ℕ) [Field k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k] {G : Type u} [Group G]
    [TopologicalSpace G] (r : ℕ) : ContMatrixRepIsoClass k G r → ContMatrixRepIsoClass k G r :=
  Quotient.map' (Matrix.GeneralLinearGroup.frobTwistMatrixRep p e)
    fun _ _ ⟨P, hP⟩ ↦ ⟨Matrix.GeneralLinearGroup.frobTwistHom k p e r P, fun g ↦ by
      simp only [Matrix.GeneralLinearGroup.frobTwistMatrixRep_apply, hP g, map_mul, map_inv]⟩

@[simp, grind =]
theorem frobTwistMatrixIsoClass_mk (k : Type v) (p e : ℕ) [Field k] [CharP k p] [Fact p.Prime]
    [TopologicalSpace k] [DiscreteTopology k] {G : Type u} [Group G] [TopologicalSpace G] (r : ℕ)
    (ρ : G →ₜ* Matrix.GeneralLinearGroup (Fin r) k) :
    frobTwistMatrixIsoClass k p e r ⟦ρ⟧ = ⟦Matrix.GeneralLinearGroup.frobTwistMatrixRep p e ρ⟧ :=
  rfl

end TwistsAndMatrixClasses

end Rep
