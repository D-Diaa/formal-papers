module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Normalizer

/-!
# Parabolic Triangular Decompositions of Lie Algebras

This module develops semidirect sum Lie subalgebras (`PaperLib.LieSubalgebra.supOfLeNormalizer`),
internal direct-sum linear equivalences (`PaperLib.Submodule.directSumLinearEquiv`),
automorphism-image linear equivalences (`PaperLib.LieSubalgebra.mapLinearEquiv`), parabolic
triangular decompositions (`PaperLib.LieAlgebra.ParabolicDecomposition`) of a Lie algebra $L$ over
a commutative ring $R$, the root-symmetry mixin
(`PaperLib.LieAlgebra.ParabolicDecomposition.IsRootSymmetric`), transitive-support Lie subalgebras
and Weyl conjugation automorphisms on $\mathfrak{sl}_n(R)$
(`PaperLib.LieAlgebra.SpecialLinear.supportSubalgebra`,
`PaperLib.LieAlgebra.SpecialLinear.permConjLieEquiv`), and the root-symmetric $(2, 1)$-maximal
parabolic realization on $\mathfrak{sl}_3(R)$
(`PaperLib.LieAlgebra.SpecialLinear.sl3MaximalParabolicDecomposition`).

## Main definitions

* `PaperLib.Submodule.addMapOfLe`, `PaperLib.Submodule.directSumLinearEquiv`: $R$-linear addition
  map $(A \times B) \to_R C$ and isomorphism $(A \times B) \simeq_R C$ for disjoint spanning
  summands.
* `PaperLib.LieSubalgebra.supOfLeNormalizer`, `PaperLib.LieSubalgebra.mapLinearEquiv`: semidirect
  sum Lie subalgebra $N + Z \le L$ when $Z \le N_L(N)$ and $R$-linear isomorphism
  $S \simeq_R S.\mathrm{map}(e)$.
* `PaperLib.LieAlgebra.ParabolicDecomposition`,
  `PaperLib.LieAlgebra.ParabolicDecomposition.IsRootSymmetric`: parabolic triangular decompositions
  and root-symmetry rank conditions.
* `PaperLib.LieAlgebra.SpecialLinear.supportSubalgebra`,
  `PaperLib.LieAlgebra.SpecialLinear.permConjLieEquiv`,
  `PaperLib.LieAlgebra.SpecialLinear.sl3MaximalParabolicDecomposition`: support subalgebras, Weyl
  conjugation, and the $(2, 1)$-maximal parabolic decomposition of $\mathfrak{sl}_3(R)$.

## Main results

* `PaperLib.LieAlgebra.ParabolicDecomposition.borel_le_parabolic`,
  `PaperLib.LieAlgebra.ParabolicDecomposition.finrank_borel_add_nilradical`,
  `PaperLib.LieAlgebra.ParabolicDecomposition.finrank_parabolic_sub_borel`: canonical subalgebra
  inclusions, direct-sum linear equivalences, and `finrank` identities under root symmetry.
* `PaperLib.LieAlgebra.SpecialLinear.supportSubalgebra_le_normalizer`,
  `PaperLib.LieAlgebra.SpecialLinear.instIsRootSymmetricSl3MaximalParabolicDecomposition`,
  `PaperLib.LieAlgebra.SpecialLinear.map_sl3Borel_swap01_ne`,
  `PaperLib.LieAlgebra.SpecialLinear.exists_not_isRootSymmetric_sl3`,
  `PaperLib.LieAlgebra.SpecialLinear.exists_nontrivial_isRootSymmetric_sl3`: normalizer criteria,
  root symmetry, Weyl fiber separation, and sharpness witnesses on $\mathfrak{sl}_3$.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972.
  DOI: `10.1007/978-1-4612-6398-2`.
* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category $\mathcal{O}$*,
  American Mathematical Society, 2008. DOI: `10.1090/gsm/094`.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 1--3 and 4--6, Springer, 1998/2002.
-/

public section

namespace PaperLib.Submodule
section Semiring
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {A B C : Submodule R M}

/-- Canonical $R$-linear map $(A \times B) \to_R C$ sending $(a, b) \mapsto a + b$. -/
@[expose] def addMapOfLe (hAC : A ≤ C) (hBC : B ≤ C) : (A × B) →ₗ[R] C where
  toFun p := ⟨p.1.1 + p.2.1, C.add_mem (hAC p.1.2) (hBC p.2.2)⟩
  map_add' p q := Subtype.ext (add_add_add_comm p.1.1 p.2.1 q.1.1 q.2.1).symm
  map_smul' r p := Subtype.ext (smul_add r p.1.1 p.2.1).symm

/-- Definitional formula for `PaperLib.Submodule.addMapOfLe`. -/
lemma addMapOfLe_def (hAC : A ≤ C) (hBC : B ≤ C) (p : A × B) :
    addMapOfLe hAC hBC p = ⟨p.1.1 + p.2.1, C.add_mem (hAC p.1.2) (hBC p.2.2)⟩ := rfl

/-- Coercion of `PaperLib.Submodule.addMapOfLe hAC hBC p` to the ambient module $M$ is
$p_1 + p_2$. -/
@[simp, grind =] lemma coe_addMapOfLe_apply (hAC : A ≤ C) (hBC : B ≤ C) (p : A × B) :
    (addMapOfLe hAC hBC p : M) = (p.1 : M) + (p.2 : M) := rfl
end Semiring
section Ring
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {A B C : Submodule R M}

/-- Canonical $R$-linear isomorphism $(A \times B) \simeq_R C$ sending $(a, b) \mapsto a + b$
whenever $C = A \sqcup B$ and $A \cap B = 0$. -/
@[expose] noncomputable def directSumLinearEquiv (hC : C = A ⊔ B) (hAB : Disjoint A B) :
    (A × B) ≃ₗ[R] C :=
  LinearEquiv.ofBijective (addMapOfLe (hC ▸ le_sup_left) (hC ▸ le_sup_right))
    ⟨fun p q hpq ↦ by
      have hsub : (p.1 : M) - (q.1 : M) = (q.2 : M) - (p.2 : M) := by
        rw [sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq]
        simpa only [coe_addMapOfLe_apply, add_comm] using congrArg Subtype.val hpq
      have h0 : (p.1 : M) - (q.1 : M) = 0 :=
        _root_.Submodule.disjoint_def.mp hAB _ (A.sub_mem p.1.2 q.1.2)
          (hsub ▸ B.sub_mem q.2.2 p.2.2)
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0))
        (Subtype.ext (sub_eq_zero.mp (hsub.symm.trans h0)).symm), fun c ↦ by
      have hc : (c : M) ∈ A ⊔ B := hC ▸ c.2
      rcases _root_.Submodule.mem_sup.mp hc with ⟨a, ha, b, hb, hab⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩⟩

/-- Definitional equality relating `PaperLib.Submodule.directSumLinearEquiv` to
`PaperLib.Submodule.addMapOfLe`. -/
lemma directSumLinearEquiv_def (hC : C = A ⊔ B) (hAB : Disjoint A B) (p : A × B) :
    directSumLinearEquiv hC hAB p =
      addMapOfLe (hC ▸ le_sup_left) (hC ▸ le_sup_right) p := rfl

/-- Coercion of `PaperLib.Submodule.directSumLinearEquiv hC hAB p` to $M$ equals $p_1 + p_2$. -/
@[simp, grind =]
lemma coe_directSumLinearEquiv_apply (hC : C = A ⊔ B) (hAB : Disjoint A B) (p : A × B) :
    (directSumLinearEquiv hC hAB p : M) = (p.1 : M) + (p.2 : M) := rfl

/-- The components produced by `(PaperLib.Submodule.directSumLinearEquiv hC hAB).symm c` sum back
to $c$. -/
@[simp, grind =]
lemma coe_directSumLinearEquiv_symm (hC : C = A ⊔ B) (hAB : Disjoint A B) (c : C) :
    (((directSumLinearEquiv hC hAB).symm c).1 : M) +
      (((directSumLinearEquiv hC hAB).symm c).2 : M) = (c : M) := by
  simpa only [coe_directSumLinearEquiv_apply] using
    congrArg Subtype.val ((directSumLinearEquiv hC hAB).apply_symm_apply c)

/-- Applying `(PaperLib.Submodule.directSumLinearEquiv hC hAB).symm` to $a + b$ recovers
$(a, b)$. -/
@[simp, grind =]
lemma directSumLinearEquiv_symm_mk_add (hC : C = A ⊔ B) (hAB : Disjoint A B) (a : A)
    (b : B) : (directSumLinearEquiv hC hAB).symm
      ⟨(a : M) + (b : M), hC ▸ _root_.Submodule.add_mem_sup a.2 b.2⟩ = (a, b) :=
  (directSumLinearEquiv hC hAB).symm_apply_eq.mpr rfl
end Ring
end PaperLib.Submodule

namespace PaperLib.LieSubalgebra
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The semidirect sum Lie subalgebra $N + Z \le L$ when $Z$ normalizes $N$ ($Z \le N_L(N)$). -/
@[expose] def supOfLeNormalizer (N Z : LieSubalgebra R L) (hZN : Z ≤ N.normalizer) :
    LieSubalgebra R L where
  __ := N.toSubmodule ⊔ Z.toSubmodule
  lie_mem' {x y} hx hy := by
    simp only [Submodule.carrier_eq_coe, SetLike.mem_coe] at hx hy ⊢
    rcases Submodule.mem_sup.mp hx with ⟨n₁, hn₁, z₁, hz₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨n₂, hn₂, z₂, hz₂, rfl⟩
    have hnz : ⁅n₁, z₂⁆ ∈ N.toSubmodule := (N.mem_normalizer_iff' z₂).mp (hZN hz₂) n₁ hn₁
    have hzn : ⁅z₁, n₂⁆ ∈ N.toSubmodule := by
      rw [← lie_skew]; exact Submodule.neg_mem _ ((N.mem_normalizer_iff' z₁).mp (hZN hz₁) n₂ hn₂)
    have hsum : ⁅n₁ + z₁, n₂ + z₂⁆ = (⁅n₁, n₂⁆ + (⁅n₁, z₂⁆ + ⁅z₁, n₂⁆)) + ⁅z₁, z₂⁆ := by
      rw [add_lie, lie_add, lie_add]; abel
    rw [hsum]; exact Submodule.add_mem_sup
      (Submodule.add_mem _ (N.lie_mem hn₁ hn₂) (Submodule.add_mem _ hnz hzn)) (Z.lie_mem hz₁ hz₂)

/-- Definitional underlying submodule of `PaperLib.LieSubalgebra.supOfLeNormalizer`. -/
lemma supOfLeNormalizer_def (N Z : LieSubalgebra R L) (hZN : Z ≤ N.normalizer) :
    (supOfLeNormalizer N Z hZN : Submodule R L) = N.toSubmodule ⊔ Z.toSubmodule := rfl

/-- The underlying $R$-submodule of `supOfLeNormalizer N Z hZN` is $N + Z$. -/
@[simp, grind =]
lemma toSubmodule_supOfLeNormalizer (N Z : LieSubalgebra R L) (hZN : Z ≤ N.normalizer) :
    (supOfLeNormalizer N Z hZN).toSubmodule = N.toSubmodule ⊔ Z.toSubmodule := rfl

/-- Membership characterization for the semidirect sum Lie subalgebra `supOfLeNormalizer`. -/
@[simp, grind =]
lemma mem_supOfLeNormalizer_iff {N Z : LieSubalgebra R L} {hZN : Z ≤ N.normalizer} {x : L} :
    x ∈ supOfLeNormalizer N Z hZN ↔ x ∈ N.toSubmodule ⊔ Z.toSubmodule := Iff.rfl

/-- Canonical $R$-linear isomorphism $S \simeq_R S.\mathrm{map}(e)$ for a Lie automorphism $e$. -/
@[expose] def mapLinearEquiv (e : L ≃ₗ⁅R⁆ L) (S : LieSubalgebra R L) :
    S ≃ₗ[R] S.map (e : L →ₗ⁅R⁆ L) where
  toFun x := ⟨e x.1, (_root_.LieSubalgebra.mem_map (e : L →ₗ⁅R⁆ L) S (e x.1)).mpr ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    rcases (_root_.LieSubalgebra.mem_map (e : L →ₗ⁅R⁆ L) S y.1).mp y.2 with ⟨z, hz, hze⟩
    exact (hze ▸ e.symm_apply_apply z).symm ▸ hz⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (e.map_add x.1 y.1); map_smul' r x := Subtype.ext (e.map_smul r x.1)

/-- Definitional formula for `PaperLib.LieSubalgebra.mapLinearEquiv`. -/
lemma mapLinearEquiv_def (e : L ≃ₗ⁅R⁆ L) (S : LieSubalgebra R L) (x : S) : mapLinearEquiv e S x =
    ⟨e x.1, (_root_.LieSubalgebra.mem_map (e : L →ₗ⁅R⁆ L) S (e x.1)).mpr ⟨x.1, x.2, rfl⟩⟩ := rfl

/-- Coercion of `PaperLib.LieSubalgebra.mapLinearEquiv e S x` to $L$ equals $e(x)$. -/
@[simp, grind =] lemma coe_mapLinearEquiv_apply (e : L ≃ₗ⁅R⁆ L) (S : LieSubalgebra R L) (x : S) :
    (mapLinearEquiv e S x : L) = e x.1 := rfl

/-- Coercion of `(PaperLib.LieSubalgebra.mapLinearEquiv e S).symm y` to $L$ equals
$e^{-1}(y)$. -/
@[simp, grind =] lemma coe_mapLinearEquiv_symm_apply (e : L ≃ₗ⁅R⁆ L) (S : LieSubalgebra R L)
    (y : S.map (e : L →ₗ⁅R⁆ L)) : ((mapLinearEquiv e S).symm y : L) = e.symm y.1 := rfl

/-- `PaperLib.LieSubalgebra.mapLinearEquiv` for `LieEquiv.refl` agrees with
`LinearEquiv.refl`. -/
lemma mapLinearEquiv_refl (S : LieSubalgebra R L) :
    (mapLinearEquiv (LieEquiv.refl : L ≃ₗ⁅R⁆ L) S).trans
      (LinearEquiv.ofEq _ _ (by ext; simp)) = LinearEquiv.refl R S := by ext; rfl
end PaperLib.LieSubalgebra

namespace PaperLib.LieAlgebra

/-- A parabolic triangular decomposition of a Lie algebra $L$ over a commutative ring $R$ consists
of Lie subalgebras $\mathfrak{b}, \mathfrak{p}, \mathfrak{n}, \overline{\mathfrak{n}},
\mathfrak{n}_P, \mathfrak{n}_{L_P}, \overline{\mathfrak{n}}_{L_P}, \mathfrak{r}_P,
\mathfrak{z}_{L_P} \le L$ satisfying $L = \mathfrak{b} \oplus \overline{\mathfrak{n}}$,
$\mathfrak{p} = \mathfrak{b} \oplus \overline{\mathfrak{n}}_{L_P}$,
$\mathfrak{n} = \mathfrak{n}_P \oplus \mathfrak{n}_{L_P} \le \mathfrak{b}$,
$\mathfrak{r}_P = \mathfrak{n}_P \oplus \mathfrak{z}_{L_P} \le \mathfrak{p}$,
$\mathfrak{b} \le N_L(\mathfrak{n})$, $\mathfrak{p} \le N_L(\mathfrak{n}_P)$,
$\mathfrak{p} \le N_L(\mathfrak{r}_P)$, and Lie-abelianness of $\mathfrak{z}_{L_P}$. -/
@[ext]
structure ParabolicDecomposition (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] where
  /-- The Borel subalgebra $\mathfrak{b} \le L$. -/
  borel : LieSubalgebra R L
  /-- The standard parabolic subalgebra $\mathfrak{p} \le L$. -/
  parabolic : LieSubalgebra R L
  /-- The Borel nilradical $\mathfrak{n} \le \mathfrak{b}$. -/
  nilradical : LieSubalgebra R L
  /-- The opposite nilradical $\overline{\mathfrak{n}} \le L$ complementary to $\mathfrak{b}$. -/
  oppNilradical : LieSubalgebra R L
  /-- The parabolic nilradical $\mathfrak{n}_P \le \mathfrak{p}$. -/
  parabolicNilradical : LieSubalgebra R L
  /-- The Levi Borel nilradical $\mathfrak{n}_{L_P} \le \mathfrak{n}$. -/
  leviNilradical : LieSubalgebra R L
  /-- The opposite Levi nilradical $\overline{\mathfrak{n}}_{L_P} \le \mathfrak{p}$. -/
  oppLeviNilradical : LieSubalgebra R L
  /-- The parabolic solvable radical $\mathfrak{r}_P \le \mathfrak{p}$. -/
  solvableRadical : LieSubalgebra R L
  /-- The abelian Levi center $\mathfrak{z}_{L_P} \le \mathfrak{r}_P$. -/
  leviCenter : LieSubalgebra R L
  /-- Triangular complement decomposition $L = \mathfrak{b} \oplus \overline{\mathfrak{n}}$. -/
  isCompl_borel_oppNilradical : IsCompl borel.toSubmodule oppNilradical.toSubmodule
  /-- Parabolic spanning $\mathfrak{p} = \mathfrak{b} + \overline{\mathfrak{n}}_{L_P}$. -/
  parabolic_toSubmodule : parabolic.toSubmodule = borel.toSubmodule ⊔ oppLeviNilradical.toSubmodule
  /-- Disjointness $\mathfrak{b} \cap \overline{\mathfrak{n}}_{L_P} = 0$. -/
  disjoint_borel_oppLeviNilradical : Disjoint borel.toSubmodule oppLeviNilradical.toSubmodule
  /-- Inclusion $\mathfrak{n} \le \mathfrak{b}$. -/
  nilradical_le_borel : nilradical ≤ borel
  /-- Ideal condition $\mathfrak{b} \le N_L(\mathfrak{n})$. -/
  borel_le_normalizer_nilradical : borel ≤ nilradical.normalizer
  /-- Inclusion $\mathfrak{r}_P \le \mathfrak{p}$. -/
  solvableRadical_le_parabolic : solvableRadical ≤ parabolic
  /-- Ideal condition $\mathfrak{p} \le N_L(\mathfrak{n}_P)$. -/
  parabolic_le_normalizer_parabolicNilradical : parabolic ≤ parabolicNilradical.normalizer
  /-- Ideal condition $\mathfrak{p} \le N_L(\mathfrak{r}_P)$. -/
  parabolic_le_normalizer_solvableRadical : parabolic ≤ solvableRadical.normalizer
  /-- Abelianness $[\mathfrak{z}_{L_P}, \mathfrak{z}_{L_P}] = 0$ of the Levi center. -/
  isLieAbelian_leviCenter : IsLieAbelian leviCenter
  /-- Nilradical splitting $\mathfrak{n} = \mathfrak{n}_P + \mathfrak{n}_{L_P}$. -/
  nilradical_toSubmodule :
    nilradical.toSubmodule = parabolicNilradical.toSubmodule ⊔ leviNilradical.toSubmodule
  /-- Disjointness $\mathfrak{n}_P \cap \mathfrak{n}_{L_P} = 0$. -/
  disjoint_parabolicNilradical_leviNilradical :
    Disjoint parabolicNilradical.toSubmodule leviNilradical.toSubmodule
  /-- Solvable radical splitting $\mathfrak{r}_P = \mathfrak{n}_P + \mathfrak{z}_{L_P}$. -/
  solvableRadical_toSubmodule :
    solvableRadical.toSubmodule = parabolicNilradical.toSubmodule ⊔ leviCenter.toSubmodule
  /-- Disjointness $\mathfrak{n}_P \cap \mathfrak{z}_{L_P} = 0$. -/
  disjoint_parabolicNilradical_leviCenter :
    Disjoint parabolicNilradical.toSubmodule leviCenter.toSubmodule

namespace ParabolicDecomposition
section CommRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
attribute [instance] ParabolicDecomposition.isLieAbelian_leviCenter
private lemma top_le_normalizer_bot :
    (⊤ : LieSubalgebra R L) ≤ (⊥ : LieSubalgebra R L).normalizer := fun x _ ↦
  ((⊥ : LieSubalgebra R L).mem_normalizer_iff' x).mpr fun y hy ↦ by
    rw [(Submodule.mem_bot R).mp hy, zero_lie]; exact (⊥ : LieSubalgebra R L).zero_mem

/-- Trivial parabolic triangular decomposition with $\mathfrak{b} = \mathfrak{p} = \top$. -/
instance instInhabited : Inhabited (ParabolicDecomposition R L) where
  default :=
    { borel := ⊤, parabolic := ⊤, nilradical := ⊥, oppNilradical := ⊥, parabolicNilradical := ⊥
      leviNilradical := ⊥, oppLeviNilradical := ⊥, solvableRadical := ⊥, leviCenter := ⊥
      isCompl_borel_oppNilradical := isCompl_top_bot, parabolic_toSubmodule := (sup_bot_eq _).symm
      disjoint_borel_oppLeviNilradical := disjoint_bot_right, nilradical_le_borel := bot_le
      borel_le_normalizer_nilradical := by exact top_le_normalizer_bot
      solvableRadical_le_parabolic := bot_le
      parabolic_le_normalizer_parabolicNilradical := by exact top_le_normalizer_bot
      parabolic_le_normalizer_solvableRadical := by exact top_le_normalizer_bot
      isLieAbelian_leviCenter := ⟨fun a b ↦ Subtype.ext <| by
        change ⁅(a : L), (b : L)⁆ = 0; rw [(Submodule.mem_bot R).mp a.2, zero_lie]⟩
      nilradical_toSubmodule := (bot_sup_eq _).symm
      disjoint_parabolicNilradical_leviNilradical := disjoint_bot_left
      solvableRadical_toSubmodule := (bot_sup_eq _).symm
      disjoint_parabolicNilradical_leviCenter := disjoint_bot_left }

/-- Root-symmetry mixin requiring matching $R$-ranks between opposite nilpotent radicals. -/
class IsRootSymmetric (P : ParabolicDecomposition R L) : Prop where
  /-- Rank equality $\mathrm{rk}_R \overline{\mathfrak{n}} = \mathrm{rk}_R \mathfrak{n}$. -/
  finrank_oppNilradical_eq : Module.finrank R P.oppNilradical = Module.finrank R P.nilradical
  /-- Rank equality
  $\mathrm{rk}_R \overline{\mathfrak{n}}_{L_P} = \mathrm{rk}_R \mathfrak{n}_{L_P}$. -/
  finrank_oppLeviNilradical_eq :
    Module.finrank R P.oppLeviNilradical = Module.finrank R P.leviNilradical

/-- Characterization of `PaperLib.LieAlgebra.ParabolicDecomposition.IsRootSymmetric`. -/
@[grind =] lemma isRootSymmetric_iff (P : ParabolicDecomposition R L) : P.IsRootSymmetric ↔
    Module.finrank R P.oppNilradical = Module.finrank R P.nilradical ∧
      Module.finrank R P.oppLeviNilradical = Module.finrank R P.leviNilradical :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- In any parabolic triangular decomposition, $\mathfrak{b} \le \mathfrak{p}$. -/
theorem borel_le_parabolic (P : ParabolicDecomposition R L) : P.borel ≤ P.parabolic :=
  show P.borel.toSubmodule ≤ P.parabolic.toSubmodule from P.parabolic_toSubmodule ▸ le_sup_left

/-- In any parabolic triangular decomposition, $\mathfrak{n}_P \le \mathfrak{n}$. -/
theorem parabolicNilradical_le_nilradical (P : ParabolicDecomposition R L) :
    P.parabolicNilradical ≤ P.nilradical :=
  show P.parabolicNilradical.toSubmodule ≤ P.nilradical.toSubmodule from
    P.nilradical_toSubmodule ▸ le_sup_left

/-- In any parabolic triangular decomposition, $\mathfrak{n}_P \le \mathfrak{r}_P$. -/
theorem parabolicNilradical_le_solvableRadical (P : ParabolicDecomposition R L) :
    P.parabolicNilradical ≤ P.solvableRadical :=
  show P.parabolicNilradical.toSubmodule ≤ P.solvableRadical.toSubmodule from
    P.solvableRadical_toSubmodule ▸ le_sup_left

/-- In any parabolic triangular decomposition, $\mathfrak{z}_{L_P} \le \mathfrak{r}_P$. -/
theorem leviCenter_le_solvableRadical (P : ParabolicDecomposition R L) :
    P.leviCenter ≤ P.solvableRadical :=
  show P.leviCenter.toSubmodule ≤ P.solvableRadical.toSubmodule from
    P.solvableRadical_toSubmodule ▸ le_sup_right

/-- Canonical $R$-linear isomorphism $\mathfrak{b} \times \overline{\mathfrak{n}} \simeq_R L$. -/
@[expose] noncomputable def borelProdOppNilLinearEquiv (P : ParabolicDecomposition R L) :
    (P.borel × P.oppNilradical) ≃ₗ[R] L :=
  Submodule.prodEquivOfIsCompl P.borel.toSubmodule P.oppNilradical.toSubmodule
    P.isCompl_borel_oppNilradical

/-- Definitional formula for
`PaperLib.LieAlgebra.ParabolicDecomposition.borelProdOppNilLinearEquiv`. -/
lemma borelProdOppNilLinearEquiv_def (P : ParabolicDecomposition R L) :
    P.borelProdOppNilLinearEquiv = Submodule.prodEquivOfIsCompl P.borel.toSubmodule
      P.oppNilradical.toSubmodule P.isCompl_borel_oppNilradical := rfl

/-- Evaluation of `borelProdOppNilLinearEquiv` sends $(b, \bar n) \mapsto b + \bar n$. -/
@[simp, grind =] lemma borelProdOppNilLinearEquiv_apply (P : ParabolicDecomposition R L)
    (x : P.borel × P.oppNilradical) : P.borelProdOppNilLinearEquiv x = (x.1 : L) + (x.2 : L) := rfl

/-- The components of `P.borelProdOppNilLinearEquiv.symm x` sum back to $x$. -/
@[simp, grind =] lemma coe_borelProdOppNilLinearEquiv_symm (P : ParabolicDecomposition R L)
    (x : L) : ((P.borelProdOppNilLinearEquiv.symm x).1 : L) +
      ((P.borelProdOppNilLinearEquiv.symm x).2 : L) = x :=
  P.borelProdOppNilLinearEquiv.apply_symm_apply x

/-- Applying `P.borelProdOppNilLinearEquiv.symm` to $b + \bar n$ recovers $(b, \bar n)$. -/
@[simp, grind =] lemma borelProdOppNilLinearEquiv_symm_add (P : ParabolicDecomposition R L)
    (b : P.borel) (n : P.oppNilradical) :
    P.borelProdOppNilLinearEquiv.symm ((b : L) + (n : L)) = (b, n) :=
  P.borelProdOppNilLinearEquiv.symm_apply_eq.mpr rfl

/-- Canonical $R$-linear isomorphism
$\mathfrak{b} \times \overline{\mathfrak{n}}_{L_P} \simeq_R \mathfrak{p}$. -/
@[expose] noncomputable def borelProdOppLeviNilLinearEquiv (P : ParabolicDecomposition R L) :
    (P.borel × P.oppLeviNilradical) ≃ₗ[R] P.parabolic :=
  PaperLib.Submodule.directSumLinearEquiv P.parabolic_toSubmodule P.disjoint_borel_oppLeviNilradical

/-- Definitional formula for
`PaperLib.LieAlgebra.ParabolicDecomposition.borelProdOppLeviNilLinearEquiv`. -/
lemma borelProdOppLeviNilLinearEquiv_def (P : ParabolicDecomposition R L) :
    P.borelProdOppLeviNilLinearEquiv = PaperLib.Submodule.directSumLinearEquiv
      P.parabolic_toSubmodule P.disjoint_borel_oppLeviNilradical := rfl

/-- Coercion of `P.borelProdOppLeviNilLinearEquiv x` to $L$ equals $x_1 + x_2$. -/
@[simp, grind =] lemma coe_borelProdOppLeviNilLinearEquiv_apply (P : ParabolicDecomposition R L)
    (x : P.borel × P.oppLeviNilradical) :
    (P.borelProdOppLeviNilLinearEquiv x : L) = (x.1 : L) + (x.2 : L) := rfl

/-- The components of `P.borelProdOppLeviNilLinearEquiv.symm x` sum back to $x$. -/
@[simp, grind =] lemma coe_borelProdOppLeviNilLinearEquiv_symm (P : ParabolicDecomposition R L)
    (x : P.parabolic) : ((P.borelProdOppLeviNilLinearEquiv.symm x).1 : L) +
      ((P.borelProdOppLeviNilLinearEquiv.symm x).2 : L) = (x : L) :=
  PaperLib.Submodule.coe_directSumLinearEquiv_symm _ _ x

/-- Canonical $R$-linear isomorphism
$\mathfrak{n}_P \times \mathfrak{n}_{L_P} \simeq_R \mathfrak{n}$. -/
@[expose] noncomputable def nilradicalSplitLinearEquiv (P : ParabolicDecomposition R L) :
    (P.parabolicNilradical × P.leviNilradical) ≃ₗ[R] P.nilradical :=
  PaperLib.Submodule.directSumLinearEquiv P.nilradical_toSubmodule
    P.disjoint_parabolicNilradical_leviNilradical

/-- Definitional formula for
`PaperLib.LieAlgebra.ParabolicDecomposition.nilradicalSplitLinearEquiv`. -/
lemma nilradicalSplitLinearEquiv_def (P : ParabolicDecomposition R L) :
    P.nilradicalSplitLinearEquiv = PaperLib.Submodule.directSumLinearEquiv P.nilradical_toSubmodule
      P.disjoint_parabolicNilradical_leviNilradical := rfl

/-- Coercion of `P.nilradicalSplitLinearEquiv x` to $L$ equals $x_1 + x_2$. -/
@[simp, grind =] lemma coe_nilradicalSplitLinearEquiv_apply (P : ParabolicDecomposition R L)
    (x : P.parabolicNilradical × P.leviNilradical) :
    (P.nilradicalSplitLinearEquiv x : L) = (x.1 : L) + (x.2 : L) := rfl

/-- The components of `P.nilradicalSplitLinearEquiv.symm x` sum back to $x$. -/
@[simp, grind =] lemma coe_nilradicalSplitLinearEquiv_symm (P : ParabolicDecomposition R L)
    (x : P.nilradical) : ((P.nilradicalSplitLinearEquiv.symm x).1 : L) +
      ((P.nilradicalSplitLinearEquiv.symm x).2 : L) = (x : L) :=
  PaperLib.Submodule.coe_directSumLinearEquiv_symm _ _ x

/-- Canonical $R$-linear isomorphism
$\mathfrak{n}_P \times \mathfrak{z}_{L_P} \simeq_R \mathfrak{r}_P$. -/
@[expose] noncomputable def solvableRadicalSplitLinearEquiv (P : ParabolicDecomposition R L) :
    (P.parabolicNilradical × P.leviCenter) ≃ₗ[R] P.solvableRadical :=
  PaperLib.Submodule.directSumLinearEquiv P.solvableRadical_toSubmodule
    P.disjoint_parabolicNilradical_leviCenter

/-- Definitional formula for
`PaperLib.LieAlgebra.ParabolicDecomposition.solvableRadicalSplitLinearEquiv`. -/
lemma solvableRadicalSplitLinearEquiv_def (P : ParabolicDecomposition R L) :
    P.solvableRadicalSplitLinearEquiv = PaperLib.Submodule.directSumLinearEquiv
      P.solvableRadical_toSubmodule P.disjoint_parabolicNilradical_leviCenter := rfl

/-- Coercion of `P.solvableRadicalSplitLinearEquiv x` to $L$ equals $x_1 + x_2$. -/
@[simp, grind =] lemma coe_solvableRadicalSplitLinearEquiv_apply (P : ParabolicDecomposition R L)
    (x : P.parabolicNilradical × P.leviCenter) :
    (P.solvableRadicalSplitLinearEquiv x : L) = (x.1 : L) + (x.2 : L) := rfl

/-- The components of `P.solvableRadicalSplitLinearEquiv.symm x` sum back to $x$. -/
@[simp, grind =] lemma coe_solvableRadicalSplitLinearEquiv_symm (P : ParabolicDecomposition R L)
    (x : P.solvableRadical) : ((P.solvableRadicalSplitLinearEquiv.symm x).1 : L) +
      ((P.solvableRadicalSplitLinearEquiv.symm x).2 : L) = (x : L) :=
  PaperLib.Submodule.coe_directSumLinearEquiv_symm _ _ x
end CommRing
section Field
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Dimension of a disjoint sum of subspaces in a finite-dimensional Lie algebra over $K$. -/
lemma finrank_sup_of_disjoint {s t : Submodule K L} (hd : Disjoint s t) :
    Module.finrank K ↥(s ⊔ t) = Module.finrank K s + Module.finrank K t := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq s t
  rwa [hd.eq_bot, finrank_bot, add_zero] at h

/-- Dimensions of complementary subspaces in a finite-dimensional Lie algebra sum to $\dim_K L$. -/
lemma finrank_add_of_isCompl {s t : Submodule K L} (hc : IsCompl s t) :
    Module.finrank K s + Module.finrank K t = Module.finrank K L := by
  have h := finrank_sup_of_disjoint hc.disjoint
  rw [hc.codisjoint.eq_top, finrank_top] at h; exact h.symm

/-- Dimension splitting $\dim_K \mathfrak{b} + \dim_K \overline{\mathfrak{n}}_{L_P} =
\dim_K \mathfrak{p}$. -/
lemma finrank_borel_add_oppLeviNilradical (P : ParabolicDecomposition K L) :
    Module.finrank K P.borel + Module.finrank K P.oppLeviNilradical =
      Module.finrank K P.parabolic := by
  change Module.finrank K P.borel.toSubmodule + Module.finrank K P.oppLeviNilradical.toSubmodule =
    Module.finrank K P.parabolic.toSubmodule
  rw [P.parabolic_toSubmodule, finrank_sup_of_disjoint P.disjoint_borel_oppLeviNilradical]

/-- Under root symmetry, $\dim_K \mathfrak{b} + \dim_K \mathfrak{n}_{L_P} = \dim_K \mathfrak{p}$. -/
lemma finrank_borel_add_leviNilradical (P : ParabolicDecomposition K L) [P.IsRootSymmetric] :
    Module.finrank K P.borel + Module.finrank K P.leviNilradical =
      Module.finrank K P.parabolic := by
  rw [← IsRootSymmetric.finrank_oppLeviNilradical_eq (P := P),
    P.finrank_borel_add_oppLeviNilradical]

/-- Dimension monotonicity $\dim_K \mathfrak{b} \le \dim_K \mathfrak{p}$ over a field $K$. -/
lemma finrank_borel_le_parabolic (P : ParabolicDecomposition K L) :
    Module.finrank K P.borel ≤ Module.finrank K P.parabolic :=
  Submodule.finrank_mono P.borel_le_parabolic

/-- Under root symmetry, $\dim_K \mathfrak{b} + \dim_K \mathfrak{n} = \dim_K L$. -/
lemma finrank_borel_add_nilradical (P : ParabolicDecomposition K L) [P.IsRootSymmetric] :
    Module.finrank K P.borel + Module.finrank K P.nilradical = Module.finrank K L := by
  rw [← IsRootSymmetric.finrank_oppNilradical_eq (P := P)]
  exact finrank_add_of_isCompl P.isCompl_borel_oppNilradical

/-- Under root symmetry, $\dim_K L - \dim_K \mathfrak{b} = \dim_K \mathfrak{n}$. -/
lemma finrank_sub_borel (P : ParabolicDecomposition K L) [P.IsRootSymmetric] :
    Module.finrank K L - Module.finrank K P.borel = Module.finrank K P.nilradical := by
  have h := P.finrank_borel_add_nilradical; omega

/-- Under root symmetry,
$\dim_K \mathfrak{p} - \dim_K \mathfrak{b} = \dim_K \mathfrak{n}_{L_P}$. -/
lemma finrank_parabolic_sub_borel (P : ParabolicDecomposition K L) [P.IsRootSymmetric] :
    Module.finrank K P.parabolic - Module.finrank K P.borel =
      Module.finrank K P.leviNilradical := by
  have h := P.finrank_borel_add_leviNilradical; omega

/-- Dimension splitting
$\dim_K \mathfrak{n} = \dim_K \mathfrak{n}_P + \dim_K \mathfrak{n}_{L_P}$. -/
lemma finrank_nilradical_eq_add (P : ParabolicDecomposition K L) : Module.finrank K P.nilradical =
    Module.finrank K P.parabolicNilradical + Module.finrank K P.leviNilradical := by
  change Module.finrank K P.nilradical.toSubmodule = _
  rw [P.nilradical_toSubmodule]
  exact finrank_sup_of_disjoint P.disjoint_parabolicNilradical_leviNilradical

/-- Dimension splitting
$\dim_K \mathfrak{r}_P = \dim_K \mathfrak{n}_P + \dim_K \mathfrak{z}_{L_P}$. -/
lemma finrank_solvableRadical_eq_add (P : ParabolicDecomposition K L) :
    Module.finrank K P.solvableRadical =
      Module.finrank K P.parabolicNilradical + Module.finrank K P.leviCenter := by
  change Module.finrank K P.solvableRadical.toSubmodule = _
  rw [P.solvableRadical_toSubmodule]
  exact finrank_sup_of_disjoint P.disjoint_parabolicNilradical_leviCenter
end Field
end ParabolicDecomposition
end PaperLib.LieAlgebra

namespace PaperLib.LieAlgebra.SpecialLinear
open Matrix _root_.LieAlgebra.SpecialLinear
attribute [local instance 100] LieRing.ofAssociativeRing
private lemma sum_mul_eq_zero_of_not_rel {n R : Type*} [Fintype n] [CommRing R]
    {P Q U : n → n → Prop} (hPQU : ∀ i k j, P i k → Q k j → U i j)
    {A B : Matrix n n R} (hA : ∀ i k, ¬ P i k → A i k = 0)
    (hB : ∀ k j, ¬ Q k j → B k j = 0) {i j : n} (hij : ¬ U i j) : ∑ k : n, A i k * B k j = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by
    by_cases hik : P i k
    · rw [hB k j fun hkj ↦ hij (hPQU i k j hik hkj), mul_zero]
    · rw [hA i k hik, zero_mul]

private lemma submatrix_mem_sl {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (e : Equiv.Perm n) (x : sl n R) : x.val.submatrix e e ∈ sl n R :=
  LinearMap.mem_ker.mpr <| by
    have htr : Matrix.trace (x.val.submatrix e e) = Matrix.trace x.val := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e fun i ↦ x.val i i
    exact htr.trans (LinearMap.mem_ker.mp x.property)
section GeneralDefs
variable (R : Type*) {n : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Transitive-support Lie subalgebra $\mathfrak{sl}_n(R; S) = \{X \in \mathfrak{sl}_n(R) \mid
\forall i, j,\; \neg S(i, j) \implies X_{ij} = 0\}$. -/
@[expose] def supportSubalgebra (S : n → n → Prop) (hS : ∀ i k j, S i k → S k j → S i j) :
    LieSubalgebra R (sl n R) where
  carrier := {x | ∀ i j, ¬ S i j → x.val i j = 0}
  add_mem' {x y} hx hy i j hij := by simp [hx i j hij, hy i j hij]
  zero_mem' _ _ _ := rfl; smul_mem' c {x} hx i j hij := by simp [hx i j hij]
  lie_mem' {x y} hx hy i j hij := by
    rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      sum_mul_eq_zero_of_not_rel hS hx hy hij, sum_mul_eq_zero_of_not_rel hS hy hx hij, sub_self]

/-- Definitional carrier set of `PaperLib.LieAlgebra.SpecialLinear.supportSubalgebra`. -/
lemma supportSubalgebra_def (S : n → n → Prop) (hS : ∀ i k j, S i k → S k j → S i j) :
    (supportSubalgebra R S hS : Set (sl n R)) = {x | ∀ i j, ¬ S i j → x.val i j = 0} := rfl

/-- Weyl permutation conjugation $\mathrm{Ad}(w) : \mathfrak{sl}_n(R) \xrightarrow{\sim}
\mathfrak{sl}_n(R)$ sending $X \mapsto (X_{w^{-1}(i), w^{-1}(j)})_{i, j}$. -/
@[expose] def permConjLieEquiv (w : Equiv.Perm n) : sl n R ≃ₗ⁅R⁆ sl n R where
  toFun x := ⟨x.val.submatrix w.symm w.symm, by exact submatrix_mem_sl w.symm x⟩
  invFun x := ⟨x.val.submatrix w w, by exact submatrix_mem_sl w x⟩
  left_inv x := by ext i j; simp
  right_inv x := by ext i j; simp
  map_add' x y := by ext i j; simp
  map_smul' c x := by ext i j; simp
  map_lie' {x y} := by
    ext i j; change (⁅x, y⁆.val).submatrix w.symm w.symm i j = _; rw [sl_bracket, sl_bracket]
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply]; exact congrArg₂ Sub.sub
      (Equiv.sum_comp w.symm fun k ↦ x.val (w.symm i) k * y.val k (w.symm j)).symm
      (Equiv.sum_comp w.symm fun k ↦ y.val (w.symm i) k * x.val k (w.symm j)).symm

/-- Definitional matrix formula for `PaperLib.LieAlgebra.SpecialLinear.permConjLieEquiv`. -/
lemma permConjLieEquiv_def (w : Equiv.Perm n) (x : sl n R) :
    (permConjLieEquiv R w x).val = x.val.submatrix w.symm w.symm := rfl
end GeneralDefs
section GeneralLemmas
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Membership characterization for `PaperLib.LieAlgebra.SpecialLinear.supportSubalgebra`. -/
@[grind =] lemma mem_supportSubalgebra_iff {S : n → n → Prop}
    {hS : ∀ i k j, S i k → S k j → S i j} {x : sl n R} :
    x ∈ supportSubalgebra R S hS ↔ ∀ i j, ¬ S i j → x.val i j = 0 := Iff.rfl

/-- Inclusion of transitive support relations induces an inclusion of support Lie subalgebras. -/
theorem supportSubalgebra_mono {S T : n → n → Prop} {hS : ∀ i k j, S i k → S k j → S i j}
    {hT : ∀ i k j, T i k → T k j → T i j} (hST : ∀ i j, S i j → T i j) :
    supportSubalgebra R S hS ≤ supportSubalgebra R T hT :=
  fun _ hx i j hij ↦ hx i j fun hs ↦ hij (hST i j hs)

/-- If $S \circ T \subseteq T$ and $T \circ S \subseteq T$, then $\mathfrak{sl}_n(R; S)$ normalizes
$\mathfrak{sl}_n(R; T)$. -/
theorem supportSubalgebra_le_normalizer {S T : n → n → Prop}
    {hS : ∀ i k j, S i k → S k j → S i j} {hT : ∀ i k j, T i k → T k j → T i j}
    (hST : ∀ i k j, S i k → T k j → T i j) (hTS : ∀ i k j, T i k → S k j → T i j) :
    supportSubalgebra R S hS ≤ (supportSubalgebra R T hT).normalizer := fun x hx ↦
  (LieSubalgebra.mem_normalizer_iff' _ x).mpr fun y hy i j hij ↦ by
    rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      sum_mul_eq_zero_of_not_rel hTS hy hx hij, sum_mul_eq_zero_of_not_rel hST hx hy hij, sub_self]

/-- Matrix entry formula for `PaperLib.LieAlgebra.SpecialLinear.permConjLieEquiv`. -/
@[simp, grind =] lemma val_permConjLieEquiv_apply (w : Equiv.Perm n) (x : sl n R) (i j : n) :
    (permConjLieEquiv R w x).val i j = x.val (w.symm i) (w.symm j) := rfl

/-- Matrix entry formula for
`(PaperLib.LieAlgebra.SpecialLinear.permConjLieEquiv R w).symm`. -/
@[simp, grind =] lemma val_permConjLieEquiv_symm_apply (w : Equiv.Perm n) (x : sl n R) (i j : n) :
    ((permConjLieEquiv R w).symm x).val i j = x.val (w i) (w j) := rfl

/-- Weyl conjugation by the identity permutation is `LieEquiv.refl`. -/
@[simp, grind =] lemma permConjLieEquiv_one :
    permConjLieEquiv R (1 : Equiv.Perm n) = LieEquiv.refl := by ext x i j; rfl

/-- Multiplicativity $\mathrm{Ad}(u v) = \mathrm{Ad}(u) \circ \mathrm{Ad}(v)$ of Weyl
conjugation. -/
@[simp, grind =] lemma permConjLieEquiv_mul (u v : Equiv.Perm n) :
    permConjLieEquiv R (u * v) = (permConjLieEquiv R v).trans (permConjLieEquiv R u) := by
  ext x i j; rfl

/-- Weyl conjugation by $w^{-1}$ is the inverse equivalence of `permConjLieEquiv R w`. -/
@[simp, grind =] lemma permConjLieEquiv_inv (w : Equiv.Perm n) :
    permConjLieEquiv R w⁻¹ = (permConjLieEquiv R w).symm := by ext x i j; rfl

private lemma sl_val_add (x y : sl n R) : (x + y).val = x.val + y.val := rfl

private lemma supportSubalgebra_toSubmodule_eq_sup_single {S S₁ : n → n → Prop}
    {hS : ∀ i k j, S i k → S k j → S i j} {hS₁ : ∀ i k j, S₁ i k → S₁ k j → S₁ i j} {a b : n}
    (hab : a ≠ b) {hS₂ : ∀ i k j, (i = a ∧ k = b) → (k = a ∧ j = b) → (i = a ∧ j = b)}
    (hiff : ∀ i j, S i j ↔ S₁ i j ∨ (i = a ∧ j = b)) : (supportSubalgebra R S hS).toSubmodule =
      (supportSubalgebra R S₁ hS₁).toSubmodule ⊔
        (supportSubalgebra R (fun i j ↦ i = a ∧ j = b) hS₂).toSubmodule := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (supportSubalgebra_mono fun i j h ↦ (hiff i j).mpr (Or.inl h))
      (supportSubalgebra_mono fun i j h ↦ (hiff i j).mpr (Or.inr h)))
  let y : sl n R := single a b hab (x.val a b)
  have hy : y ∈ (supportSubalgebra R (fun i j ↦ i = a ∧ j = b) hS₂).toSubmodule := fun i j hij ↦ by
    simp only [y, val_single, Matrix.single_apply, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩; exact False.elim (hij ⟨rfl, rfl⟩)
  have hxmy : x - y ∈ (supportSubalgebra R S₁ hS₁).toSubmodule := fun i j hij ↦ by
    change x.val i j - y.val i j = 0; simp only [y, val_single, Matrix.single_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; exact sub_self _
    · rw [hx i j fun hs ↦ ((hiff i j).mp hs).elim hij fun ⟨rfl, rfl⟩ ↦ h ⟨rfl, rfl⟩, sub_zero]
  simpa only [sub_add_cancel] using Submodule.add_mem_sup hxmy hy

private lemma disjoint_supportSubalgebra_single {S₁ : n → n → Prop}
    {hS₁ : ∀ i k j, S₁ i k → S₁ k j → S₁ i j} {a b : n}
    {hS₂ : ∀ i k j, (i = a ∧ k = b) → (k = a ∧ j = b) → (i = a ∧ j = b)} (hnot : ¬ S₁ a b) :
    Disjoint (supportSubalgebra R S₁ hS₁).toSubmodule
      (supportSubalgebra R (fun i j ↦ i = a ∧ j = b) hS₂).toSubmodule := by
  refine Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ ?_
  ext i j; simp only [ZeroMemClass.coe_zero, Matrix.zero_apply]
  exact if h : i = a ∧ j = b then h.1 ▸ h.2 ▸ hx₁ a b hnot else hx₂ i j h

private lemma single_mem_support (a b : n) (hab : a ≠ b)
    {hS : ∀ i k j, (i = a ∧ k = b) → (k = a ∧ j = b) → (i = a ∧ j = b)} (r : R) :
    single a b hab r ∈ supportSubalgebra R (fun i j ↦ i = a ∧ j = b) hS := fun i j hij ↦ by
  simp only [val_single, Matrix.single_apply, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩; exact False.elim (hij ⟨rfl, rfl⟩)

private lemma single_support_val_eq (a b : n) (hab : a ≠ b) {x : sl n R}
    (hx : ∀ i j, ¬ (i = a ∧ j = b) → x.val i j = 0) : (single a b hab (x.val a b)).val = x.val := by
  ext i j; simp only [val_single, Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · exact (hx i j fun ⟨ha, hb⟩ ↦ h ⟨ha.symm, hb.symm⟩).symm
end GeneralLemmas
private lemma diag_sl_bracket_eq_zero {R : Type*} [CommRing R] {a b : sl (Fin 3) R}
    (ha : ∀ i j : Fin 3, i ≠ j → a.val i j = 0)
    (hb : ∀ i j : Fin 3, i ≠ j → b.val i j = 0) : ⁅a, b⁆ = 0 := by
  ext i j
  rw [sl_bracket, ZeroMemClass.coe_zero, Matrix.zero_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.mul_apply,
    Finset.sum_eq_single i (fun k _ hki ↦ by rw [ha i k hki.symm, zero_mul]) (by simp),
    Finset.sum_eq_single i (fun k _ hki ↦ by rw [hb i k hki.symm, zero_mul]) (by simp)]
  by_cases hij : i = j
  · subst hij; ring
  · rw [hb i j hij, ha i j hij, mul_zero, mul_zero, sub_self]
section Sl3Explicit
variable (R : Type*) [CommRing R]

/-- Standard upper Borel subalgebra $\mathfrak{b} \le \mathfrak{sl}_3(R)$ ($i \le j$). -/
@[expose] def sl3Borel : LieSubalgebra R (sl (Fin 3) R) :=
  supportSubalgebra R (fun i j : Fin 3 ↦ i ≤ j) (by omega)

/-- Definitional support-subalgebra formula for `sl3Borel`. -/
lemma sl3Borel_def : sl3Borel R = supportSubalgebra R (fun i j : Fin 3 ↦ i ≤ j) (by omega) := rfl

/-- Standard $(2, 1)$-block maximal parabolic subalgebra $\mathfrak{p} \le \mathfrak{sl}_3(R)$. -/
@[expose] def sl3Parabolic : LieSubalgebra R (sl (Fin 3) R) :=
  supportSubalgebra R (fun i j : Fin 3 ↦ i = 2 → j = 2) (by omega)

/-- Definitional support-subalgebra formula for `sl3Parabolic`. -/
lemma sl3Parabolic_def :
    sl3Parabolic R = supportSubalgebra R (fun i j : Fin 3 ↦ i = 2 → j = 2) (by omega) := rfl

/-- Strictly upper-triangular Borel nilradical $\mathfrak{n} \le \mathfrak{sl}_3(R)$ ($i < j$). -/
@[expose] def sl3Nilradical : LieSubalgebra R (sl (Fin 3) R) :=
  supportSubalgebra R (fun i j : Fin 3 ↦ i < j) (by omega)

/-- Definitional support-subalgebra formula for `sl3Nilradical`. -/
lemma sl3Nilradical_def :
    sl3Nilradical R = supportSubalgebra R (fun i j : Fin 3 ↦ i < j) (by omega) := rfl

/-- Strictly lower-triangular opposite nilradical
$\overline{\mathfrak{n}} \le \mathfrak{sl}_3(R)$. -/
@[expose] def sl3OppNilradical : LieSubalgebra R (sl (Fin 3) R) :=
  supportSubalgebra R (fun i j : Fin 3 ↦ j < i) (by omega)

/-- Definitional support-subalgebra formula for `sl3OppNilradical`. -/
lemma sl3OppNilradical_def :
    sl3OppNilradical R = supportSubalgebra R (fun i j : Fin 3 ↦ j < i) (by omega) := rfl

/-- Parabolic nilradical $\mathfrak{n}_P \le \mathfrak{sl}_3(R)$ supported on $(0, 2), (1, 2)$. -/
@[expose] def sl3ParabolicNilradical : LieSubalgebra R (sl (Fin 3) R) :=
  supportSubalgebra R (fun i j : Fin 3 ↦ i < 2 ∧ j = 2) (by omega)

/-- Definitional support-subalgebra formula for `sl3ParabolicNilradical`. -/
lemma sl3ParabolicNilradical_def :
    sl3ParabolicNilradical R = supportSubalgebra R (fun i j : Fin 3 ↦ i < 2 ∧ j = 2) (by omega) :=
  rfl

/-- Levi Borel nilradical $\mathfrak{n}_{L_P} \le \mathfrak{sl}_3(R)$ supported on $(0, 1)$. -/
@[expose] def sl3LeviNilradical : LieSubalgebra R (sl (Fin 3) R) :=
  supportSubalgebra R (fun i j : Fin 3 ↦ i = 0 ∧ j = 1) (by omega)

/-- Definitional support-subalgebra formula for `sl3LeviNilradical`. -/
lemma sl3LeviNilradical_def :
    sl3LeviNilradical R = supportSubalgebra R (fun i j : Fin 3 ↦ i = 0 ∧ j = 1) (by omega) := rfl

/-- Opposite Levi nilradical $\overline{\mathfrak{n}}_{L_P} \le \mathfrak{sl}_3(R)$ on $(1, 0)$. -/
@[expose] def sl3OppLeviNilradical : LieSubalgebra R (sl (Fin 3) R) :=
  supportSubalgebra R (fun i j : Fin 3 ↦ i = 1 ∧ j = 0) (by omega)

/-- Definitional support-subalgebra formula for `sl3OppLeviNilradical`. -/
lemma sl3OppLeviNilradical_def :
    sl3OppLeviNilradical R = supportSubalgebra R (fun i j : Fin 3 ↦ i = 1 ∧ j = 0) (by omega) :=
  rfl

/-- Abelian center $\mathfrak{z}_{L_P}$ of the $(2, 1)$-Levi subalgebra of $\mathfrak{sl}_3(R)$. -/
@[expose] def sl3LeviCenter : LieSubalgebra R (sl (Fin 3) R) where
  carrier := {x | (∀ i j : Fin 3, i ≠ j → x.val i j = 0) ∧ x.val 0 0 = x.val 1 1}
  add_mem' {x y} hx hy := ⟨fun i j hij ↦ by simp [hx.1 i j hij, hy.1 i j hij], by simp [hx.2, hy.2]⟩
  zero_mem' := ⟨fun _ _ _ ↦ rfl, rfl⟩
  smul_mem' c {x} hx := ⟨fun i j hij ↦ by simp [hx.1 i j hij], by simp [hx.2]⟩
  lie_mem' {x y} hx hy := by rw [diag_sl_bracket_eq_zero hx.1 hy.1]; exact ⟨fun _ _ _ ↦ rfl, rfl⟩

/-- Definitional carrier set of `sl3LeviCenter`. -/
lemma sl3LeviCenter_def : (sl3LeviCenter R : Set (sl (Fin 3) R)) =
    {x | (∀ i j : Fin 3, i ≠ j → x.val i j = 0) ∧ x.val 0 0 = x.val 1 1} := rfl

/-- The $(2, 1)$-Levi center `sl3LeviCenter R` is Lie-abelian over any commutative ring $R$. -/
instance instIsLieAbelianSl3LeviCenter : IsLieAbelian (sl3LeviCenter R) where
  trivial a b := by exact Subtype.ext (diag_sl_bracket_eq_zero a.2.1 b.2.1)

/-- The $(2, 1)$-Levi center normalizes the parabolic nilradical in $\mathfrak{sl}_3(R)$. -/
lemma sl3LeviCenter_le_normalizer_parabolicNilradical :
    sl3LeviCenter R ≤ (sl3ParabolicNilradical R).normalizer := fun z hz ↦
  (LieSubalgebra.mem_normalizer_iff' _ z).mpr fun n hn i j hij ↦ by
    rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hz.1 k j hkj, mul_zero]) (by simp),
      Finset.sum_eq_single i (fun k _ hki ↦ by rw [hz.1 i k hki.symm, zero_mul]) (by simp),
      hn i j hij, zero_mul, mul_zero, sub_self]

/-- Solvable radical $\mathfrak{r}_P = \mathfrak{n}_P + \mathfrak{z}_{L_P}$ in
$\mathfrak{sl}_3(R)$. -/
@[expose] def sl3SolvableRadical : LieSubalgebra R (sl (Fin 3) R) :=
  PaperLib.LieSubalgebra.supOfLeNormalizer (sl3ParabolicNilradical R) (sl3LeviCenter R)
    (by exact sl3LeviCenter_le_normalizer_parabolicNilradical R)

/-- Definitional semidirect-sum formula for `sl3SolvableRadical`. -/
lemma sl3SolvableRadical_def : sl3SolvableRadical R =
    PaperLib.LieSubalgebra.supOfLeNormalizer (sl3ParabolicNilradical R) (sl3LeviCenter R)
      (sl3LeviCenter_le_normalizer_parabolicNilradical R) := rfl

/-- The underlying submodule of `sl3SolvableRadical R` is $\mathfrak{n}_P + \mathfrak{z}_{L_P}$. -/
@[simp, grind =] lemma toSubmodule_sl3SolvableRadical : (sl3SolvableRadical R).toSubmodule =
    (sl3ParabolicNilradical R).toSubmodule ⊔ (sl3LeviCenter R).toSubmodule := rfl

private lemma isCompl_sl3Borel_sl3OppNilradical :
    IsCompl (sl3Borel R).toSubmodule (sl3OppNilradical R).toSubmodule := by
  refine ⟨Submodule.disjoint_def.mpr fun x hxB hxOpp ↦ ?_, codisjoint_iff.mpr ?_⟩
  · ext i j; simp only [ZeroMemClass.coe_zero, Matrix.zero_apply]
    exact (le_or_gt i j).elim (fun h ↦ hxOpp i j (not_lt_of_ge h)) fun h ↦ hxB i j (not_le_of_gt h)
  · ext x; simp only [Submodule.mem_top, iff_true]
    let xOppMat : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j ↦ if j < i then x.val i j else 0
    let xOpp : sl (Fin 3) R := ⟨xOppMat, LinearMap.mem_ker.mpr (by simp [xOppMat, Matrix.trace])⟩
    have hxOpp : xOpp ∈ (sl3OppNilradical R).toSubmodule := fun i j h ↦ by simp [xOpp, xOppMat, h]
    have hxB : x - xOpp ∈ (sl3Borel R).toSubmodule := fun i j h ↦ by
      simp [xOpp, xOppMat, lt_of_not_ge h]
    simpa only [sub_add_cancel] using Submodule.add_mem_sup hxB hxOpp

private lemma disjoint_sl3ParabolicNilradical_sl3LeviCenter :
    Disjoint (sl3ParabolicNilradical R).toSubmodule (sl3LeviCenter R).toSubmodule := by
  refine Submodule.disjoint_def.mpr fun x hxP hxZ ↦ ?_
  ext i j; simp only [ZeroMemClass.coe_zero, Matrix.zero_apply]
  exact if hij : i = j then hij ▸ hxP i i (by omega) else hxZ.1 i j hij

private lemma sl3Parabolic_le_normalizer_sl3SolvableRadical :
    sl3Parabolic R ≤ (sl3SolvableRadical R).normalizer := by
  have hParNil : sl3Parabolic R ≤ (sl3ParabolicNilradical R).normalizer :=
    supportSubalgebra_le_normalizer (by omega) (by omega)
  intro p hp; rw [LieSubalgebra.mem_normalizer_iff']; intro r hr
  change ⁅r, p⁆ ∈ (sl3ParabolicNilradical R).toSubmodule ⊔ (sl3LeviCenter R).toSubmodule
  rcases Submodule.mem_sup.mp hr with ⟨n, hn, z, hz, rfl⟩
  have hnp := ((sl3ParabolicNilradical R).mem_normalizer_iff' p).mp (hParNil hp) n hn
  have hzp : ⁅z, p⁆ ∈ (sl3ParabolicNilradical R).toSubmodule := fun i j hij ↦ by
    rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single i (fun k _ hki ↦ by rw [hz.1 i k hki.symm, zero_mul]) (by simp),
      Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hz.1 k j hkj, mul_zero]) (by simp)]
    have hp20 := hp 2 0 (by decide); have hp21 := hp 2 1 (by decide); have hz01 := hz.2
    fin_cases i <;> fin_cases j <;> simp_all <;> ring
  rw [add_lie]; exact Submodule.mem_sup_left (Submodule.add_mem _ hnp hzp)

/-- The standard $(2, 1)$-maximal parabolic triangular decomposition of $\mathfrak{sl}_3(R)$. -/
@[expose] def sl3MaximalParabolicDecomposition :
    PaperLib.LieAlgebra.ParabolicDecomposition R (sl (Fin 3) R) :=
  { borel := sl3Borel R, parabolic := sl3Parabolic R, nilradical := sl3Nilradical R
    oppNilradical := sl3OppNilradical R, parabolicNilradical := sl3ParabolicNilradical R
    leviNilradical := sl3LeviNilradical R, oppLeviNilradical := sl3OppLeviNilradical R
    solvableRadical := sl3SolvableRadical R, leviCenter := sl3LeviCenter R
    isCompl_borel_oppNilradical := by exact isCompl_sl3Borel_sl3OppNilradical R
    parabolic_toSubmodule := by
      exact supportSubalgebra_toSubmodule_eq_sup_single (by decide) (by omega)
    disjoint_borel_oppLeviNilradical := by exact disjoint_supportSubalgebra_single (by decide)
    nilradical_le_borel := supportSubalgebra_mono (by omega)
    borel_le_normalizer_nilradical := supportSubalgebra_le_normalizer (by omega) (by omega)
    solvableRadical_le_parabolic := by
      change (sl3SolvableRadical R).toSubmodule ≤ (sl3Parabolic R).toSubmodule
      rw [toSubmodule_sl3SolvableRadical]; exact sup_le (supportSubalgebra_mono (by omega))
        fun _ hx i j hij ↦ hx.1 i j fun h ↦ hij fun hi ↦ h ▸ hi
    parabolic_le_normalizer_parabolicNilradical :=
      supportSubalgebra_le_normalizer (by omega) (by omega)
    parabolic_le_normalizer_solvableRadical := by
      exact sl3Parabolic_le_normalizer_sl3SolvableRadical R
    isLieAbelian_leviCenter := inferInstance
    nilradical_toSubmodule := by
      exact supportSubalgebra_toSubmodule_eq_sup_single (by decide) (by omega)
    disjoint_parabolicNilradical_leviNilradical := by
      exact disjoint_supportSubalgebra_single (by decide)
    solvableRadical_toSubmodule := rfl
    disjoint_parabolicNilradical_leviCenter := by
      exact disjoint_sl3ParabolicNilradical_sl3LeviCenter R }

/-- Borel component of `sl3MaximalParabolicDecomposition R`. -/
@[simp, grind =] lemma sl3MaximalParabolicDecomposition_borel :
    (sl3MaximalParabolicDecomposition R).borel = sl3Borel R := rfl

/-- Parabolic component of `sl3MaximalParabolicDecomposition R`. -/
@[simp, grind =] lemma sl3MaximalParabolicDecomposition_parabolic :
    (sl3MaximalParabolicDecomposition R).parabolic = sl3Parabolic R := rfl

/-- Borel nilradical component of `sl3MaximalParabolicDecomposition R`. -/
@[simp, grind =] lemma sl3MaximalParabolicDecomposition_nilradical :
    (sl3MaximalParabolicDecomposition R).nilradical = sl3Nilradical R := rfl

/-- Opposite nilradical component of `sl3MaximalParabolicDecomposition R`. -/
@[simp, grind =] lemma sl3MaximalParabolicDecomposition_oppNilradical :
    (sl3MaximalParabolicDecomposition R).oppNilradical = sl3OppNilradical R := rfl

/-- Parabolic nilradical component of `sl3MaximalParabolicDecomposition R`. -/
@[simp, grind =] lemma sl3MaximalParabolicDecomposition_parabolicNilradical :
    (sl3MaximalParabolicDecomposition R).parabolicNilradical = sl3ParabolicNilradical R := rfl

/-- Levi Borel nilradical component of `sl3MaximalParabolicDecomposition R`. -/
@[simp, grind =] lemma sl3MaximalParabolicDecomposition_leviNilradical :
    (sl3MaximalParabolicDecomposition R).leviNilradical = sl3LeviNilradical R := rfl

/-- Opposite Levi nilradical component of `sl3MaximalParabolicDecomposition R`. -/
@[simp, grind =] lemma sl3MaximalParabolicDecomposition_oppLeviNilradical :
    (sl3MaximalParabolicDecomposition R).oppLeviNilradical = sl3OppLeviNilradical R := rfl

/-- Solvable radical component of `sl3MaximalParabolicDecomposition R`. -/
@[simp, grind =] lemma sl3MaximalParabolicDecomposition_solvableRadical :
    (sl3MaximalParabolicDecomposition R).solvableRadical = sl3SolvableRadical R := rfl

/-- Levi center component of `sl3MaximalParabolicDecomposition R`. -/
@[simp, grind =] lemma sl3MaximalParabolicDecomposition_leviCenter :
    (sl3MaximalParabolicDecomposition R).leviCenter = sl3LeviCenter R := rfl

/-- Explicit $R$-linear isomorphism $\mathfrak{n}_{L_P} \simeq_R R$ sending $X \mapsto X_{01}$. -/
@[expose] def sl3LeviNilradicalLinearEquiv : sl3LeviNilradical R ≃ₗ[R] R where
  toFun x := x.1.val 0 1
  invFun r := ⟨single 0 1 (by decide) r, by exact single_mem_support 0 1 (by decide) r⟩
  left_inv x := by exact Subtype.ext (Subtype.ext (single_support_val_eq 0 1 (by decide) x.2))
  right_inv _ := by simp
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional function formula for `sl3LeviNilradicalLinearEquiv`. -/
lemma sl3LeviNilradicalLinearEquiv_def :
    ⇑(sl3LeviNilradicalLinearEquiv R) = fun x ↦ x.1.val 0 1 := rfl

/-- Explicit $R$-linear isomorphism $\overline{\mathfrak{n}}_{L_P} \simeq_R R$ sending
$X \mapsto X_{10}$. -/
@[expose] def sl3OppLeviNilradicalLinearEquiv : sl3OppLeviNilradical R ≃ₗ[R] R where
  toFun x := x.1.val 1 0
  invFun r := ⟨single 1 0 (by decide) r, by exact single_mem_support 1 0 (by decide) r⟩
  left_inv x := by exact Subtype.ext (Subtype.ext (single_support_val_eq 1 0 (by decide) x.2))
  right_inv _ := by simp
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional function formula for `sl3OppLeviNilradicalLinearEquiv`. -/
lemma sl3OppLeviNilradicalLinearEquiv_def :
    ⇑(sl3OppLeviNilradicalLinearEquiv R) = fun x ↦ x.1.val 1 0 := rfl

/-- Explicit $R$-linear isomorphism $\mathfrak{n}_P \simeq_R R \times R$ sending
$X \mapsto (X_{02}, X_{12})$. -/
@[expose] def sl3ParabolicNilradicalLinearEquiv : sl3ParabolicNilradical R ≃ₗ[R] R × R where
  toFun x := (x.1.val 0 2, x.1.val 1 2)
  invFun p := ⟨single (0 : Fin 3) 2 (by decide) p.1 + single (1 : Fin 3) 2 (by decide) p.2,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sl_val_add]⟩
  left_inv x := by
    have hz (a b : Fin 3) (h : ¬ (a < 2 ∧ b = 2)) : x.1.val a b = 0 := x.2 a b h
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl_val_add, hz]
  right_inv _ := by ext <;> simp [sl_val_add]
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional function formula for `sl3ParabolicNilradicalLinearEquiv`. -/
lemma sl3ParabolicNilradicalLinearEquiv_def :
    ⇑(sl3ParabolicNilradicalLinearEquiv R) = fun x ↦ (x.1.val 0 2, x.1.val 1 2) := rfl

/-- Explicit $R$-linear isomorphism $\mathfrak{n} \simeq_R (R \times R) \times R$ sending
$X \mapsto ((X_{01}, X_{02}), X_{12})$. -/
@[expose] def sl3NilradicalLinearEquiv : sl3Nilradical R ≃ₗ[R] (R × R) × R where
  toFun x := ((x.1.val 0 1, x.1.val 0 2), x.1.val 1 2)
  invFun p := ⟨single 0 1 (by decide) p.1.1 + single 0 2 (by decide) p.1.2 +
      single 1 2 (by decide) p.2,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sl_val_add]⟩
  left_inv x := by
    have hz (a b : Fin 3) (h : ¬ a < b) : x.1.val a b = 0 := x.2 a b h
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl_val_add, hz]
  right_inv _ := by ext <;> simp [sl_val_add]
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional function formula for `sl3NilradicalLinearEquiv`. -/
lemma sl3NilradicalLinearEquiv_def :
    ⇑(sl3NilradicalLinearEquiv R) = fun x ↦ ((x.1.val 0 1, x.1.val 0 2), x.1.val 1 2) := rfl

/-- Explicit $R$-linear isomorphism $\overline{\mathfrak{n}} \simeq_R (R \times R) \times R$
sending $X \mapsto ((X_{10}, X_{20}), X_{21})$. -/
@[expose] def sl3OppNilradicalLinearEquiv : sl3OppNilradical R ≃ₗ[R] (R × R) × R where
  toFun x := ((x.1.val 1 0, x.1.val 2 0), x.1.val 2 1)
  invFun p := ⟨single 1 0 (by decide) p.1.1 + single 2 0 (by decide) p.1.2 +
      single 2 1 (by decide) p.2,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sl_val_add]⟩
  left_inv x := by
    have hz (a b : Fin 3) (h : ¬ b < a) : x.1.val a b = 0 := x.2 a b h
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl_val_add, hz]
  right_inv _ := by ext <;> simp [sl_val_add]
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional function formula for `sl3OppNilradicalLinearEquiv`. -/
lemma sl3OppNilradicalLinearEquiv_def :
    ⇑(sl3OppNilradicalLinearEquiv R) = fun x ↦ ((x.1.val 1 0, x.1.val 2 0), x.1.val 2 1) := rfl

/-- Explicit $R$-linear isomorphism $\mathfrak{z}_{L_P} \simeq_R R$ sending $D \mapsto D_{00}$ with
inverse $r \mapsto \mathrm{diag}(r, r, -2r)$. -/
@[expose] def sl3LeviCenterLinearEquiv : sl3LeviCenter R ≃ₗ[R] R where
  toFun x := x.1.val 0 0
  invFun r := ⟨singleSubSingle (0 : Fin 3) 2 r + singleSubSingle (1 : Fin 3) 2 r,
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sl_val_add], by simp [sl_val_add]⟩⟩
  left_inv x := by
    have htr0 : Matrix.trace x.1.val = 0 := LinearMap.mem_ker.mp x.1.2
    have htr : x.1.val 0 0 + x.1.val 1 1 + x.1.val 2 2 = 0 := by
      simpa only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply] using htr0
    have h22 : -x.1.val 0 0 + -x.1.val 0 0 = x.1.val 2 2 := by
      rw [← x.2.2] at htr
      exact ((add_zero _).symm.trans (congrArg _ htr.symm)).trans (by ring)
    have hz (a b : Fin 3) (h : a ≠ b) : x.1.val a b = 0 := x.2.1 a b h
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl_val_add, hz, x.2.2.symm, h22]
  right_inv _ := by simp [sl_val_add]
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional function formula for `sl3LeviCenterLinearEquiv`. -/
lemma sl3LeviCenterLinearEquiv_def :
    ⇑(sl3LeviCenterLinearEquiv R) = fun x ↦ x.1.val 0 0 := rfl

/-- The $(2, 1)$-maximal parabolic decomposition `sl3MaximalParabolicDecomposition R` on
$\mathfrak{sl}_3(R)$ is root-symmetric over any commutative ring $R$. -/
instance instIsRootSymmetricSl3MaximalParabolicDecomposition :
    (sl3MaximalParabolicDecomposition R).IsRootSymmetric where
  finrank_oppNilradical_eq :=
    ((sl3OppNilradicalLinearEquiv R).trans (sl3NilradicalLinearEquiv R).symm).finrank_eq
  finrank_oppLeviNilradical_eq :=
    ((sl3OppLeviNilradicalLinearEquiv R).trans (sl3LeviNilradicalLinearEquiv R).symm).finrank_eq

/-- Over any nontrivial commutative ring $R$, the Weyl-conjugate Borel fiber of $\mathfrak{sl}_3(R)$
at $(0\;1)$ is strictly distinct from the standard Borel fiber at $1$. -/
theorem map_sl3Borel_swap01_ne [Nontrivial R] :
    (sl3Borel R).map (permConjLieEquiv R (Equiv.swap (0 : Fin 3) 1) :
        sl (Fin 3) R →ₗ⁅R⁆ sl (Fin 3) R) ≠
      (sl3Borel R).map (permConjLieEquiv R (1 : Equiv.Perm (Fin 3)) :
        sl (Fin 3) R →ₗ⁅R⁆ sl (Fin 3) R) := by
  intro hEq; let e01 : sl (Fin 3) R := single 0 1 (by decide) 1
  have he01 : e01 ∈ sl3Borel R := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [e01]
  have hmem : permConjLieEquiv R (Equiv.swap (0 : Fin 3) 1) e01 ∈
      (sl3Borel R).map (permConjLieEquiv R (Equiv.swap (0 : Fin 3) 1) :
        sl (Fin 3) R →ₗ⁅R⁆ sl (Fin 3) R) := (LieSubalgebra.mem_map _ _ _).mpr ⟨e01, he01, rfl⟩
  rw [hEq] at hmem; rcases (LieSubalgebra.mem_map _ _ _).mp hmem with ⟨y, hy, hyEq⟩
  have h10 := congrArg (fun z : sl (Fin 3) R ↦ z.val 1 0) hyEq
  simp only [LieEquiv.coe_toLieHom, val_permConjLieEquiv_apply, Equiv.Perm.one_def,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_swap, Equiv.swap_apply_right,
    Equiv.swap_apply_left, e01, val_single, Matrix.single_apply, and_self, ↓reduceIte] at h10
  rw [hy 1 0 (by decide)] at h10; exact zero_ne_one h10
end Sl3Explicit
section Sl3Implicit
variable {R : Type*} [CommRing R]

/-- Membership characterization for `sl3Borel R`. -/
@[grind =] lemma mem_sl3Borel_iff {x : sl (Fin 3) R} :
    x ∈ sl3Borel R ↔ ∀ i j : Fin 3, ¬ i ≤ j → x.val i j = 0 := Iff.rfl

/-- Membership characterization for `sl3Parabolic R`. -/
@[grind =] lemma mem_sl3Parabolic_iff {x : sl (Fin 3) R} :
    x ∈ sl3Parabolic R ↔ ∀ i j : Fin 3, ¬ (i = 2 → j = 2) → x.val i j = 0 := Iff.rfl

/-- Membership characterization for `sl3Nilradical R`. -/
@[grind =] lemma mem_sl3Nilradical_iff {x : sl (Fin 3) R} :
    x ∈ sl3Nilradical R ↔ ∀ i j : Fin 3, ¬ i < j → x.val i j = 0 := Iff.rfl

/-- Membership characterization for `sl3OppNilradical R`. -/
@[grind =] lemma mem_sl3OppNilradical_iff {x : sl (Fin 3) R} :
    x ∈ sl3OppNilradical R ↔ ∀ i j : Fin 3, ¬ j < i → x.val i j = 0 := Iff.rfl

/-- Membership characterization for `sl3ParabolicNilradical R`. -/
@[grind =] lemma mem_sl3ParabolicNilradical_iff {x : sl (Fin 3) R} :
    x ∈ sl3ParabolicNilradical R ↔ ∀ i j : Fin 3, ¬ (i < 2 ∧ j = 2) → x.val i j = 0 := Iff.rfl

/-- Membership characterization for `sl3LeviNilradical R`. -/
@[grind =] lemma mem_sl3LeviNilradical_iff {x : sl (Fin 3) R} :
    x ∈ sl3LeviNilradical R ↔ ∀ i j : Fin 3, ¬ (i = 0 ∧ j = 1) → x.val i j = 0 := Iff.rfl

/-- Membership characterization for `sl3OppLeviNilradical R`. -/
@[grind =] lemma mem_sl3OppLeviNilradical_iff {x : sl (Fin 3) R} :
    x ∈ sl3OppLeviNilradical R ↔ ∀ i j : Fin 3, ¬ (i = 1 ∧ j = 0) → x.val i j = 0 := Iff.rfl

/-- Membership characterization for `sl3LeviCenter R`. -/
@[grind =] lemma mem_sl3LeviCenter_iff {x : sl (Fin 3) R} :
    x ∈ sl3LeviCenter R ↔ (∀ i j : Fin 3, i ≠ j → x.val i j = 0) ∧ x.val 0 0 = x.val 1 1 :=
  Iff.rfl

/-- Membership characterization for `sl3SolvableRadical R`. -/
@[simp, grind =] lemma mem_sl3SolvableRadical_iff {x : sl (Fin 3) R} : x ∈ sl3SolvableRadical R ↔
    x ∈ (sl3ParabolicNilradical R).toSubmodule ⊔ (sl3LeviCenter R).toSubmodule := Iff.rfl

/-- Forward evaluation of `sl3LeviNilradicalLinearEquiv R`. -/
@[simp, grind =] lemma sl3LeviNilradicalLinearEquiv_apply (x : sl3LeviNilradical R) :
    sl3LeviNilradicalLinearEquiv R x = x.1.val 0 1 := rfl

/-- Inverse evaluation of `sl3LeviNilradicalLinearEquiv R` coerced to $\mathfrak{sl}_3(R)$. -/
@[simp, grind =] lemma coe_sl3LeviNilradicalLinearEquiv_symm_apply (r : R) :
    ((sl3LeviNilradicalLinearEquiv R).symm r : sl (Fin 3) R) = single 0 1 (by decide) r := rfl

/-- Forward evaluation of `sl3OppLeviNilradicalLinearEquiv R`. -/
@[simp, grind =] lemma sl3OppLeviNilradicalLinearEquiv_apply (x : sl3OppLeviNilradical R) :
    sl3OppLeviNilradicalLinearEquiv R x = x.1.val 1 0 := rfl

/-- Inverse evaluation of `sl3OppLeviNilradicalLinearEquiv R` coerced to $\mathfrak{sl}_3(R)$. -/
@[simp, grind =] lemma coe_sl3OppLeviNilradicalLinearEquiv_symm_apply (r : R) :
    ((sl3OppLeviNilradicalLinearEquiv R).symm r : sl (Fin 3) R) = single 1 0 (by decide) r := rfl

/-- Forward evaluation of `sl3ParabolicNilradicalLinearEquiv R`. -/
@[simp, grind =] lemma sl3ParabolicNilradicalLinearEquiv_apply (x : sl3ParabolicNilradical R) :
    sl3ParabolicNilradicalLinearEquiv R x = (x.1.val 0 2, x.1.val 1 2) := rfl

/-- Inverse evaluation of `sl3ParabolicNilradicalLinearEquiv R` coerced to
$\mathfrak{sl}_3(R)$. -/
@[simp, grind =] lemma coe_sl3ParabolicNilradicalLinearEquiv_symm_apply (p : R × R) :
    ((sl3ParabolicNilradicalLinearEquiv R).symm p : sl (Fin 3) R) =
      single 0 2 (by decide) p.1 + single 1 2 (by decide) p.2 := rfl

/-- Forward evaluation of `sl3NilradicalLinearEquiv R`. -/
@[simp, grind =] lemma sl3NilradicalLinearEquiv_apply (x : sl3Nilradical R) :
    sl3NilradicalLinearEquiv R x = ((x.1.val 0 1, x.1.val 0 2), x.1.val 1 2) := rfl

/-- Inverse evaluation of `sl3NilradicalLinearEquiv R` coerced to $\mathfrak{sl}_3(R)$. -/
@[simp, grind =] lemma coe_sl3NilradicalLinearEquiv_symm_apply (p : (R × R) × R) :
    ((sl3NilradicalLinearEquiv R).symm p : sl (Fin 3) R) =
      single 0 1 (by decide) p.1.1 + single 0 2 (by decide) p.1.2 + single 1 2 (by decide) p.2 :=
  rfl

/-- Forward evaluation of `sl3OppNilradicalLinearEquiv R`. -/
@[simp, grind =] lemma sl3OppNilradicalLinearEquiv_apply (x : sl3OppNilradical R) :
    sl3OppNilradicalLinearEquiv R x = ((x.1.val 1 0, x.1.val 2 0), x.1.val 2 1) := rfl

/-- Inverse evaluation of `sl3OppNilradicalLinearEquiv R` coerced to $\mathfrak{sl}_3(R)$. -/
@[simp, grind =] lemma coe_sl3OppNilradicalLinearEquiv_symm_apply (p : (R × R) × R) :
    ((sl3OppNilradicalLinearEquiv R).symm p : sl (Fin 3) R) =
      single 1 0 (by decide) p.1.1 + single 2 0 (by decide) p.1.2 + single 2 1 (by decide) p.2 :=
  rfl

/-- Forward evaluation of `sl3LeviCenterLinearEquiv R`. -/
@[simp, grind =] lemma sl3LeviCenterLinearEquiv_apply (x : sl3LeviCenter R) :
    sl3LeviCenterLinearEquiv R x = x.1.val 0 0 := rfl

/-- Inverse evaluation of `sl3LeviCenterLinearEquiv R` coerced to $\mathfrak{sl}_3(R)$. -/
@[simp, grind =] lemma coe_sl3LeviCenterLinearEquiv_symm_apply (r : R) :
    ((sl3LeviCenterLinearEquiv R).symm r : sl (Fin 3) R) =
      singleSubSingle 0 2 r + singleSubSingle 1 2 r := rfl
end Sl3Implicit
section OverField
variable (K : Type*) [Field K]

/-- Over a field $K$, $\dim_K \mathfrak{n}_{L_P} = 1$ in $\mathfrak{sl}_3(K)$. -/
lemma finrank_sl3LeviNilradical : Module.finrank K (sl3LeviNilradical K) = 1 := by
  rw [(sl3LeviNilradicalLinearEquiv K).finrank_eq, Module.finrank_self]

/-- Over a field $K$, $\dim_K \mathfrak{n}_P = 2$ in $\mathfrak{sl}_3(K)$. -/
lemma finrank_sl3ParabolicNilradical : Module.finrank K (sl3ParabolicNilradical K) = 2 := by
  rw [(sl3ParabolicNilradicalLinearEquiv K).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Over a field $K$, $\dim_K \mathfrak{n} = 3$ in $\mathfrak{sl}_3(K)$. -/
lemma finrank_sl3Nilradical : Module.finrank K (sl3Nilradical K) = 3 := by
  rw [(sl3NilradicalLinearEquiv K).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self]

/-- Over a field $K$, $\dim_K \overline{\mathfrak{n}} = 3$ in $\mathfrak{sl}_3(K)$. -/
lemma finrank_sl3OppNilradical : Module.finrank K (sl3OppNilradical K) = 3 := by
  rw [(sl3OppNilradicalLinearEquiv K).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self]

/-- Over a field $K$, $\dim_K \mathfrak{z}_{L_P} = 1$ in $\mathfrak{sl}_3(K)$. -/
lemma finrank_sl3LeviCenter : Module.finrank K (sl3LeviCenter K) = 1 := by
  rw [(sl3LeviCenterLinearEquiv K).finrank_eq, Module.finrank_self]

/-- Over a field $K$, $\dim_K \mathfrak{r}_P = 3$ in $\mathfrak{sl}_3(K)$. -/
lemma finrank_sl3SolvableRadical : Module.finrank K (sl3SolvableRadical K) = 3 := by
  have h := (sl3MaximalParabolicDecomposition K).finrank_solvableRadical_eq_add
  rwa [sl3MaximalParabolicDecomposition_solvableRadical,
    sl3MaximalParabolicDecomposition_parabolicNilradical,
    sl3MaximalParabolicDecomposition_leviCenter, finrank_sl3ParabolicNilradical,
    finrank_sl3LeviCenter] at h

/-- Proper Borel-to-parabolic inclusion $\mathfrak{b} < \mathfrak{p}$ in $\mathfrak{sl}_3(K)$. -/
theorem sl3Borel_lt_sl3Parabolic : sl3Borel K < sl3Parabolic K := by
  refine lt_of_le_of_ne (sl3MaximalParabolicDecomposition K).borel_le_parabolic fun hEq ↦ ?_
  have h := (sl3MaximalParabolicDecomposition K).finrank_borel_add_leviNilradical
  rw [sl3MaximalParabolicDecomposition_borel, sl3MaximalParabolicDecomposition_leviNilradical,
    sl3MaximalParabolicDecomposition_parabolic, hEq, finrank_sl3LeviNilradical] at h; omega

/-- Proper parabolic inclusion $\mathfrak{p} < \mathfrak{sl}_3(K)$. -/
theorem sl3Parabolic_lt_top : sl3Parabolic K < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun hTop ↦ ?_
  let e20 : sl (Fin 3) K := single 2 0 (by decide) 1
  have hmem : e20 ∈ sl3Parabolic K := hTop ▸ trivial
  have h0 : e20.val 2 0 = 0 := hmem 2 0 (by decide); simp [e20] at h0

/-- Non-tautology witness for `PaperLib.LieAlgebra.ParabolicDecomposition.IsRootSymmetric`: over
any field $K$, $\mathfrak{sl}_3(K)$ admits a parabolic triangular decomposition failing
`IsRootSymmetric`. -/
theorem exists_not_isRootSymmetric_sl3 :
    ∃ P : PaperLib.LieAlgebra.ParabolicDecomposition K (sl (Fin 3) K), ¬ P.IsRootSymmetric := by
  refine ⟨{
    borel := sl3Borel K, parabolic := sl3Borel K, nilradical := sl3ParabolicNilradical K
    oppNilradical := sl3OppNilradical K, parabolicNilradical := sl3ParabolicNilradical K
    leviNilradical := ⊥, oppLeviNilradical := ⊥, solvableRadical := sl3SolvableRadical K
    leviCenter := sl3LeviCenter K
    isCompl_borel_oppNilradical := isCompl_sl3Borel_sl3OppNilradical K
    parabolic_toSubmodule := (sup_bot_eq _).symm
    disjoint_borel_oppLeviNilradical := disjoint_bot_right
    nilradical_le_borel := supportSubalgebra_mono (by omega)
    borel_le_normalizer_nilradical := supportSubalgebra_le_normalizer (by omega) (by omega)
    solvableRadical_le_parabolic := by
      change (sl3SolvableRadical K).toSubmodule ≤ (sl3Borel K).toSubmodule
      rw [toSubmodule_sl3SolvableRadical]; exact sup_le (supportSubalgebra_mono (by omega))
        fun _ hx i j hij ↦ hx.1 i j (ne_of_gt (lt_of_not_ge hij))
    parabolic_le_normalizer_parabolicNilradical :=
      supportSubalgebra_le_normalizer (by omega) (by omega)
    parabolic_le_normalizer_solvableRadical :=
      (sl3MaximalParabolicDecomposition K).borel_le_parabolic.trans
        (sl3Parabolic_le_normalizer_sl3SolvableRadical K)
    isLieAbelian_leviCenter := inferInstance, nilradical_toSubmodule := (sup_bot_eq _).symm
    disjoint_parabolicNilradical_leviNilradical := disjoint_bot_right
    solvableRadical_toSubmodule := rfl
    disjoint_parabolicNilradical_leviCenter := disjoint_sl3ParabolicNilradical_sl3LeviCenter K },
    fun hSym ↦ ?_⟩
  have h : Module.finrank K (sl3OppNilradical K) = Module.finrank K (sl3ParabolicNilradical K) :=
    hSym.finrank_oppNilradical_eq
  rw [finrank_sl3OppNilradical, finrank_sl3ParabolicNilradical] at h; omega

/-- Non-vacuity witness for `PaperLib.LieAlgebra.ParabolicDecomposition.IsRootSymmetric`: over any
field $K$, $\mathfrak{sl}_3(K)$ admits a root-symmetric parabolic triangular decomposition with
$\mathfrak{b} < \mathfrak{p} < \top$. -/
theorem exists_nontrivial_isRootSymmetric_sl3 :
    ∃ P : PaperLib.LieAlgebra.ParabolicDecomposition K (sl (Fin 3) K),
      P.IsRootSymmetric ∧ P.borel < P.parabolic ∧ P.parabolic < ⊤ :=
  ⟨sl3MaximalParabolicDecomposition K, inferInstance, sl3Borel_lt_sl3Parabolic K,
    sl3Parabolic_lt_top K⟩
end OverField

end PaperLib.LieAlgebra.SpecialLinear
