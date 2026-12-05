module

public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Orthogonal.Basic
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Constant-Form Similitude Group Schemes, Multiplier Exactness, and Classical Similitudes

For a commutative ring $R$, $n \in \mathbb{N}$, and $C \in M_n(R)$ (covering $n = 0$ and trivial
rings without nondegeneracy assumptions), we construct $\mathrm{GSim}_{n,R}(C) \hookrightarrow
\mathrm{GL}_{n,R} \times_{\mathrm{Spec}(R)} \mathbb{G}_{m,R}$, prove its functor of points,
multiplier character, isometric kernel, and $(\det g)^2 = \mu^n$, and contrast $\mathrm{GSp}_{2m}$
Lagrangian splitting with $\mathrm{GO}_n(\mathbb{R})$ multiplier positivity.

## Main definitions

* `PaperLib.ConstantForm.similitudeSubgroup`, `PaperLib.ConstantForm.mapSimilitudeSubgroup`:
  constant-form similitude subgroup $\mathrm{GSim}_n(C)(A) \le \mathrm{GL}_n(A) \times A^\times$
  and its covariant functoriality along $R$-algebra homomorphisms.
* `PaperLib.ConstantForm.ambientCoordHopfAlgebra`, `PaperLib.ConstantForm.ambientGenericMatrix`,
  `PaperLib.ConstantForm.ambientMultiplierT`, `PaperLib.ConstantForm.similitudeRelationMatrix`,
  `PaperLib.ConstantForm.similitudeHopfIdeal`, `PaperLib.ConstantForm.similitudeCoordHopfAlgebra`,
  `PaperLib.ConstantForm.similitudeCoordMap`, `PaperLib.ConstantForm.similitudeGroupScheme`:
  ambient product Hopf algebra, similitude relation matrix, Hopf ideal $I_C$, quotient coordinate
  Hopf algebra, and affine group scheme $\mathrm{GSim}_{n,R}(C)$.
* `PaperLib.ConstantForm.multiplierBialgHom`, `PaperLib.ConstantForm.multiplierCoordHom`,
  `PaperLib.ConstantForm.multiplierHom`, `PaperLib.ConstantForm.isometricSubgroup`:
  multiplier character morphism and constant-form isometric subgroup.
* `PaperLib.GeneralSymplectic.similitudeSubgroup`,
  `PaperLib.GeneralSymplectic.coordinateHopfAlgebra`,
  `PaperLib.GeneralSymplectic.groupScheme`, `PaperLib.GeneralSymplectic.diagonalSplitting`:
  general symplectic similitude group scheme $\mathrm{GSp}_{2m,R}$ and Lagrangian diagonal
  splitting.
* `PaperLib.GeneralOrthogonal.similitudeSubgroup`,
  `PaperLib.GeneralOrthogonal.coordinateHopfAlgebra`,
  `PaperLib.GeneralOrthogonal.groupScheme`: general orthogonal similitude group scheme
  $\mathrm{GO}_{n,R}$.

## Main results

* `PaperLib.ConstantForm.counit_similitudeRelationMatrix`,
  `PaperLib.ConstantForm.similitudeRelationMatrix_map_comul`,
  `PaperLib.ConstantForm.similitudeRelationMatrix_map_antipode`: Hopf-ideal closure framing
  identities for the similitude relation matrix $\mathcal{R}_C$.
* `PaperLib.ConstantForm.similitudeHopfIdeal_toIdeal_le_ker_iff`,
  `PaperLib.ConstantForm.similitudePointsMulEquiv`,
  `PaperLib.ConstantForm.similitudePointsMulEquiv_mapValue`,
  `PaperLib.ConstantForm.fst_injective_of_isUnit_entry`: universal functor-of-points isomorphism,
  naturality, and matrix faithfulness when $C$ has a unit entry.
* `PaperLib.ConstantForm.pointsMulEquiv_comp_multiplierBialgHom`,
  `PaperLib.ConstantForm.kerMultiplierMulEquiv`, `PaperLib.ConstantForm.constantFormPointsMulEquiv`,
  `PaperLib.ConstantForm.det_sq_eq_multiplier_pow`: multiplier compatibility, isometric kernel
  identification, and $(\det g)^2 = \mu^n$.
* `PaperLib.GeneralSymplectic.surjective_multiplierHom`,
  `PaperLib.GeneralSymplectic.neg_one_mem_range_multiplierHom_real`,
  `PaperLib.GeneralOrthogonal.multiplier_pos_real`,
  `PaperLib.GeneralOrthogonal.range_multiplierHom_real`,
  `PaperLib.GeneralOrthogonal.neg_one_notMem_range_multiplierHom_real`,
  `PaperLib.GeneralOrthogonal.not_surjective_multiplierHom_real`,
  `PaperLib.GeneralOrthogonal.neg_one_symplectic_vs_orthogonal_real`: split surjectivity of the
  $\mathrm{GSp}_{2m}$ multiplier versus real positivity of the $\mathrm{GO}_n(\mathbb{R})$
  multiplier, contrast at $-1$, and rational witnesses.

## References

* William C. Waterhouse, *Introduction to Affine Group Schemes*, Springer-Verlag, New York, 1979.
  DOI: 10.1007/978-1-4612-6217-6.
* James S. Milne, *Algebraic Groups*, Cambridge University Press, 2017.
  DOI: 10.1017/9781316711736.
* Tonny A. Springer, *Linear Algebraic Groups*, Birkhäuser, Boston, MA, 1998.
  DOI: 10.1007/978-0-8176-4840-4.
-/

public section
open CategoryTheory Matrix WithConv
open scoped TensorProduct LaurentPolynomial

namespace PaperLib.ConstantForm
open TauCeti TauCeti.ConstantForm
universe u w w'
section Subgroup
variable (R : Type u) [CommRing R] (n : ℕ) (C : Matrix (Fin n) (Fin n) R)
private theorem mul_form_mul_transpose {A : Type w} [CommRing A] (g h : GL (Fin n) A)
    (M : Matrix (Fin n) (Fin n) A) :
    ((g * h : GL (Fin n) A) : Matrix _ _ A) * M * ((g * h : GL (Fin n) A) : Matrix _ _ A)ᵀ =
      (g : Matrix _ _ A) * ((h : Matrix _ _ A) * M * (h : Matrix _ _ A)ᵀ) * (g : Matrix _ _ A)ᵀ :=
  by simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Similitude subgroup $\mathrm{GSim}_n(C)(A) \le \mathrm{GL}_n(A) \times A^\times$. -/
def similitudeSubgroup (A : Type w) [CommRing A] [Algebra R A] : Subgroup (GL (Fin n) A × Aˣ) where
  carrier := {p | (p.1 : Matrix (Fin n) (Fin n) A) * C.map (algebraMap R A) *
    (p.1 : Matrix (Fin n) (Fin n) A)ᵀ = (p.2 : A) • C.map (algebraMap R A)}
  one_mem' := by simp [Set.mem_ofPred_eq]
  mul_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul] at hp hq ⊢
    rw [mul_form_mul_transpose n p.1 q.1, hq, Matrix.mul_smul, Matrix.smul_mul, hp, smul_smul,
      Units.val_mul, mul_comm]
  inv_mem' {p} hp := by
    simp only [Set.mem_ofPred_eq] at hp ⊢
    let gM : Matrix (Fin n) (Fin n) A := p.1; let gI : Matrix (Fin n) (Fin n) A := (p.1⁻¹ : GL _ A)
    have hl : gI * gM = 1 := Units.inv_mul p.1
    have hr : gMᵀ * gIᵀ = 1 := by rw [← Matrix.transpose_mul, hl, Matrix.transpose_one]
    have h1 : (p.2 : A) • (gI * C.map (algebraMap R A) * gIᵀ) = C.map (algebraMap R A) := by
      have ha : gI * (gM * C.map (algebraMap R A) * gMᵀ) * gIᵀ =
          (gI * gM) * C.map (algebraMap R A) * (gMᵀ * gIᵀ) := by simp only [Matrix.mul_assoc]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hp, ha, hl, hr, Matrix.one_mul, Matrix.mul_one]
    change gI * C.map (algebraMap R A) * gIᵀ = ((p.2⁻¹ : Aˣ) : A) • C.map (algebraMap R A)
    have hinv : ((p.2⁻¹ : Aˣ) : A) * (p.2 : A) = 1 := Units.inv_mul p.2
    rw [← one_smul A (gI * C.map (algebraMap R A) * gIᵀ), ← hinv, mul_smul, h1]

/-- Underlying carrier set of `similitudeSubgroup`. -/
theorem similitudeSubgroup_def (A : Type w) [CommRing A] [Algebra R A] :
    (similitudeSubgroup R n C A : Set (GL (Fin n) A × Aˣ)) =
      {p : GL (Fin n) A × Aˣ | (p.1 : Matrix (Fin n) (Fin n) A) * C.map (algebraMap R A) *
        (p.1 : Matrix (Fin n) (Fin n) A)ᵀ = (p.2 : A) • C.map (algebraMap R A)} := by rfl

/-- Membership criterion for `similitudeSubgroup`. -/
@[simp, grind =]
theorem mem_similitudeSubgroup_iff {A : Type w} [CommRing A] [Algebra R A] {p : GL (Fin n) A × Aˣ} :
    p ∈ similitudeSubgroup R n C A ↔ (p.1 : Matrix (Fin n) (Fin n) A) * C.map (algebraMap R A) *
      (p.1 : Matrix (Fin n) (Fin n) A)ᵀ = (p.2 : A) • C.map (algebraMap R A) := Iff.rfl

/-- Covariant functoriality of `similitudeSubgroup` along $\varphi : A \to B$. -/
def mapSimilitudeSubgroup {A : Type w} {B : Type w'} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) :
    similitudeSubgroup R n C A →* similitudeSubgroup R n C B where
  toFun x := ⟨(GeneralLinearGroup.map (φ : A →+* B) x.1.1, Units.map (φ : A →* B) x.1.2), by
    have hC : (C.map (algebraMap R A)).map φ = C.map (algebraMap R B) := by
      rw [Matrix.map_map]; exact congrArg C.map (funext fun r ↦ φ.commutes r)
    have hmap := congrArg (fun M : Matrix (Fin n) (Fin n) A ↦ M.map φ) x.2
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hC] at hmap
    exact hmap.trans (by rw [← hC]; ext i j; simp [smul_eq_mul])⟩
  map_one' := Subtype.ext <| Prod.ext (map_one _) (map_one _)
  map_mul' x y := Subtype.ext <| Prod.ext (map_mul _ x.1.1 y.1.1) (map_mul _ x.1.2 y.1.2)

/-- Underlying pair of `mapSimilitudeSubgroup` applied to an element. -/
@[grind =]
theorem mapSimilitudeSubgroup_apply {A : Type w} {B : Type w'} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (x : similitudeSubgroup R n C A) :
    (mapSimilitudeSubgroup R n C φ x : GL (Fin n) B × Bˣ) =
      (GeneralLinearGroup.map (φ : A →+* B) x.1.1, Units.map (φ : A →* B) x.1.2) := by rfl

/-- Functoriality identity: `mapSimilitudeSubgroup` preserves `AlgHom.id`. -/
@[simp]
theorem mapSimilitudeSubgroup_id (A : Type w) [CommRing A] [Algebra R A] :
    mapSimilitudeSubgroup R n C (AlgHom.id R A) = MonoidHom.id (similitudeSubgroup R n C A) := by
  ext x : 1
  exact Subtype.ext <| Prod.ext (by simp [mapSimilitudeSubgroup_apply, AlgHom.id_toRingHom])
    (Units.ext rfl)

/-- Functoriality composition: `mapSimilitudeSubgroup` preserves `AlgHom.comp`. -/
@[simp]
theorem mapSimilitudeSubgroup_comp {A : Type w} {B : Type w'} {D : Type*} [CommRing A] [CommRing B]
    [CommRing D] [Algebra R A] [Algebra R B] [Algebra R D] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] D) :
    mapSimilitudeSubgroup R n C (ψ.comp φ) =
      (mapSimilitudeSubgroup R n C ψ).comp (mapSimilitudeSubgroup R n C φ) := by
  ext x : 1; exact Subtype.ext <| Prod.ext
    (by simp [mapSimilitudeSubgroup_apply, AlgHom.comp_toRingHom, GeneralLinearGroup.map_comp])
    (Units.ext rfl)
end Subgroup
section AmbientHopf
variable (R : Type u) [CommRing R] (n : ℕ)
/-- Ambient Hopf algebra $\mathcal{H}_{n,R} = \mathcal{O}(\mathrm{GL}_n) \otimes_R R[T,T^{-1}]$. -/
noncomputable abbrev ambientCoordHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  _root_.CommHopfAlgCat.of R (GeneralLinear.coordinateHopfAlgebra R n ⊗[R] R[T;T⁻¹])

/-- Generic matrix $X_{\mathrm{amb}} \in M_n(\mathcal{H}_{n,R})$ along $h \mapsto h \otimes 1$. -/
noncomputable def ambientGenericMatrix : Matrix (Fin n) (Fin n) (ambientCoordHopfAlgebra R n) :=
  (GeneralLinear.genericMatrix R n).map (Algebra.TensorProduct.includeLeft (R := R) (S := R)
    (A := GeneralLinear.coordinateHopfAlgebra R n) (B := R[T;T⁻¹]))

/-- Definitional formula for `ambientGenericMatrix`. -/
theorem ambientGenericMatrix_def : ambientGenericMatrix R n =
    (GeneralLinear.genericMatrix R n).map (Algebra.TensorProduct.includeLeft (R := R) (S := R)
      (A := GeneralLinear.coordinateHopfAlgebra R n) (B := R[T;T⁻¹])) := by rfl

/-- Entrywise formula for `ambientGenericMatrix`. -/
@[grind =]
theorem ambientGenericMatrix_apply (i j : Fin n) : ambientGenericMatrix R n i j =
    GeneralLinear.genericMatrix R n i j ⊗ₜ[R] (1 : R[T;T⁻¹]) := by rfl

/-- Determinant invertibility $\det(X_{\mathrm{amb}}) \in \mathcal{H}_{n,R}^\times$. -/
theorem isUnit_det_ambientGenericMatrix : IsUnit (ambientGenericMatrix R n).det := by
  rw [ambientGenericMatrix_def, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  exact (GeneralLinear.isUnit_det_genericMatrix R n).map _

/-- Group-like multiplier generator $T_{\mathrm{amb}} = 1 \otimes T \in \mathcal{H}_{n,R}$. -/
noncomputable def ambientMultiplierT : ambientCoordHopfAlgebra R n :=
  Algebra.TensorProduct.includeRight (R := R)
    (A := GeneralLinear.coordinateHopfAlgebra R n) (B := R[T;T⁻¹]) (LaurentPolynomial.T 1)

/-- Definitional formula for `ambientMultiplierT`. -/
theorem ambientMultiplierT_def : ambientMultiplierT R n =
    Algebra.TensorProduct.includeRight (R := R)
      (A := GeneralLinear.coordinateHopfAlgebra R n) (B := R[T;T⁻¹])
      (LaurentPolynomial.T 1) := by rfl

/-- Multiplier coordinate $T_{\mathrm{amb}}$ bundled as a unit of $\mathcal{H}_{n,R}$. -/
noncomputable def ambientMultiplierUnit : (ambientCoordHopfAlgebra R n)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight (R := R)
    (A := GeneralLinear.coordinateHopfAlgebra R n) (B := R[T;T⁻¹])).toRingHom.toMonoidHom
    (LaurentPolynomial.genericUnit R)

/-- Underlying element of `ambientMultiplierUnit` is `ambientMultiplierT`. -/
@[simp, grind =]
theorem val_ambientMultiplierUnit :
    (ambientMultiplierUnit R n : ambientCoordHopfAlgebra R n) = ambientMultiplierT R n := by
  simp [ambientMultiplierUnit, ambientMultiplierT]

/-- Underlying element of the inverse of `ambientMultiplierUnit`. -/
@[simp, grind =]
theorem val_inv_ambientMultiplierUnit :
    (((ambientMultiplierUnit R n)⁻¹ : (ambientCoordHopfAlgebra R n)ˣ) :
      ambientCoordHopfAlgebra R n) = Algebra.TensorProduct.includeRight (R := R)
      (A := GeneralLinear.coordinateHopfAlgebra R n) (B := R[T;T⁻¹]) (LaurentPolynomial.T (-1)) :=
  by rw [ambientMultiplierUnit, ← map_inv]; simp

/-- Counit of `ambientGenericMatrix` equals the identity matrix. -/
@[simp]
theorem map_counit_ambientGenericMatrix : (ambientGenericMatrix R n).map
    (Bialgebra.counitAlgHom R (ambientCoordHopfAlgebra R n)) = 1 := by
  have hcomp : (Bialgebra.counitAlgHom R (ambientCoordHopfAlgebra R n)).comp
      (Algebra.TensorProduct.includeLeft (R := R) (S := R)
        (A := GeneralLinear.coordinateHopfAlgebra R n) (B := R[T;T⁻¹])) =
      Bialgebra.counitAlgHom R (GeneralLinear.coordinateHopfAlgebra R n) := by ext x; simp
  rw [ambientGenericMatrix_def, Matrix.map_map]
  change (GeneralLinear.genericMatrix R n).map
    ((Bialgebra.counitAlgHom R (ambientCoordHopfAlgebra R n)).comp
      (Algebra.TensorProduct.includeLeft (R := R) (S := R))) = 1
  rw [hcomp, GeneralLinear.map_counit_genericMatrix]

/-- Counit of `ambientMultiplierT` equals $1$. -/
theorem counit_ambientMultiplierT :
    Bialgebra.counitAlgHom R (ambientCoordHopfAlgebra R n) (ambientMultiplierT R n) = 1 := by
  simp [ambientMultiplierT_def]

/-- Matrix comultiplication formula for `ambientGenericMatrix`. -/
@[simp]
theorem map_comul_ambientGenericMatrix :
    (ambientGenericMatrix R n).map (Bialgebra.comulAlgHom R (ambientCoordHopfAlgebra R n)) =
      (ambientGenericMatrix R n).map (Algebra.TensorProduct.includeLeft (R := R) (S := R)) *
        (ambientGenericMatrix R n).map (Algebra.TensorProduct.includeRight (R := R)) := by
  have hbag := (Bialgebra.TensorProduct.includeLeft (R := R)
    (H₁ := GeneralLinear.coordinateHopfAlgebra R n) (H₂ := R[T;T⁻¹])).map_comp_comulAlgHom
  ext i j; have hij := congrFun (congrFun (GeneralLinear.map_comul_genericMatrix R n) i) j
  simp only [ambientGenericMatrix_def, Matrix.map_apply, Matrix.mul_apply] at hij ⊢
  have h1 := AlgHom.congr_fun hbag (GeneralLinear.genericMatrix R n i j)
  simp only [Bialgebra.TensorProduct.includeLeft_toAlgHom, AlgHom.comp_apply] at h1
  rw [← h1, hij, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Group-like comultiplication formula for `ambientMultiplierT`. -/
theorem comul_ambientMultiplierT :
    Bialgebra.comulAlgHom R (ambientCoordHopfAlgebra R n) (ambientMultiplierT R n) =
      Algebra.TensorProduct.includeLeft (R := R) (S := R) (ambientMultiplierT R n) *
        Algebra.TensorProduct.includeRight (R := R) (ambientMultiplierT R n) := by
  have hbag := AlgHom.congr_fun (Bialgebra.TensorProduct.includeRight (R := R)
    (H₁ := GeneralLinear.coordinateHopfAlgebra R n) (H₂ := R[T;T⁻¹])).map_comp_comulAlgHom
    (LaurentPolynomial.T 1)
  simp only [Bialgebra.TensorProduct.includeRight_toAlgHom, AlgHom.comp_apply] at hbag
  rw [ambientMultiplierT_def, ← hbag]; simp [LaurentPolynomial.comul_T]

/-- Matrix antipode formula for `ambientGenericMatrix`. -/
@[simp]
theorem map_antipode_ambientGenericMatrix : (ambientGenericMatrix R n).map
    (HopfAlgebra.antipodeAlgHom (R := R) (A := ambientCoordHopfAlgebra R n)) =
    (ambientGenericMatrix R n)⁻¹ := by
  have hmat : (ambientGenericMatrix R n).map
      (HopfAlgebra.antipodeAlgHom (R := R) (A := ambientCoordHopfAlgebra R n)) =
      ((GeneralLinear.genericMatrix R n).map (HopfAlgebra.antipodeAlgHom (R := R)
        (A := GeneralLinear.coordinateHopfAlgebra R n))).map
        (Algebra.TensorProduct.includeLeft (R := R) (S := R)) := by
    ext i j; rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, ambientGenericMatrix_apply,
      HopfAlgebra.antipodeAlgHom_apply, HopfAlgebra.antipodeAlgHom_apply,
      TensorProduct.antipode_def, TensorProduct.AlgebraTensorModule.map_tmul,
      HopfAlgebra.antipode_one, Algebra.TensorProduct.includeLeft_apply]
  rw [hmat, GeneralLinear.map_antipode_genericMatrix, GeneralLinear.map_inv_genericMatrix,
    ambientGenericMatrix_def]

/-- Antipode of `ambientMultiplierT` equals the inverse of `ambientMultiplierUnit`. -/
theorem antipode_ambientMultiplierT :
    HopfAlgebra.antipode R (A := ambientCoordHopfAlgebra R n) (ambientMultiplierT R n) =
      (((ambientMultiplierUnit R n)⁻¹ : (ambientCoordHopfAlgebra R n)ˣ) :
        ambientCoordHopfAlgebra R n) := by
  rw [ambientMultiplierT_def, val_inv_ambientMultiplierUnit]; simp
variable (C : Matrix (Fin n) (Fin n) R)
/-- Similitude relation matrix $\mathcal{R}_C \in M_n(\mathcal{H}_{n,R})$. -/
noncomputable def similitudeRelationMatrix : Matrix (Fin n) (Fin n) (ambientCoordHopfAlgebra R n) :=
  ambientGenericMatrix R n * C.map (algebraMap R (ambientCoordHopfAlgebra R n)) *
    (ambientGenericMatrix R n)ᵀ -
  ambientMultiplierT R n • C.map (algebraMap R (ambientCoordHopfAlgebra R n))

/-- Definitional formula for `similitudeRelationMatrix`. -/
theorem similitudeRelationMatrix_def : similitudeRelationMatrix R n C =
    ambientGenericMatrix R n * C.map (algebraMap R (ambientCoordHopfAlgebra R n)) *
      (ambientGenericMatrix R n)ᵀ -
    ambientMultiplierT R n • C.map (algebraMap R (ambientCoordHopfAlgebra R n)) := by rfl

/-- Set $\mathcal{S}_C \subseteq \mathcal{H}_{n,R}$ of entries of `similitudeRelationMatrix`. -/
noncomputable def similitudeRelationSet : Set (ambientCoordHopfAlgebra R n) :=
  Set.range fun ij : Fin n × Fin n ↦ similitudeRelationMatrix R n C ij.1 ij.2

/-- Definitional formula for `similitudeRelationSet`. -/
theorem similitudeRelationSet_def : similitudeRelationSet R n C =
    Set.range fun ij : Fin n × Fin n ↦ similitudeRelationMatrix R n C ij.1 ij.2 := by rfl

/-- Each entry of `similitudeRelationMatrix` belongs to `similitudeRelationSet`. -/
theorem similitudeRelationMatrix_mem_similitudeRelationSet (i j : Fin n) :
    similitudeRelationMatrix R n C i j ∈ similitudeRelationSet R n C := ⟨(i, j), rfl⟩

/-- Membership criterion for `similitudeRelationSet`. -/
@[grind =]
theorem mem_similitudeRelationSet_iff {x : ambientCoordHopfAlgebra R n} :
    x ∈ similitudeRelationSet R n C ↔ ∃ i j, similitudeRelationMatrix R n C i j = x :=
  Set.mem_range.trans Prod.exists

/-- Image of `similitudeRelationMatrix` under an $R$-algebra homomorphism. -/
@[simp]
theorem similitudeRelationMatrix_map {S : Type*} [Ring S] [Algebra R S]
    (ψ : ambientCoordHopfAlgebra R n →ₐ[R] S) :
    (similitudeRelationMatrix R n C).map ψ = (ambientGenericMatrix R n).map ψ *
      C.map (algebraMap R S) * ((ambientGenericMatrix R n).map ψ)ᵀ -
      ψ (ambientMultiplierT R n) • C.map (algebraMap R S) := by
  have hC : (C.map (algebraMap R (ambientCoordHopfAlgebra R n))).map ψ = C.map (algebraMap R S) :=
    by rw [Matrix.map_map]; exact congrArg C.map (funext fun r ↦ ψ.commutes r)
  rw [similitudeRelationMatrix_def, Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul,
    hC, Matrix.transpose_map]; congr 1; rw [← hC]; ext i j; simp [smul_eq_mul]

/-- Every entry of `similitudeRelationMatrix` is annihilated by the counit. -/
theorem counit_similitudeRelationMatrix (i j : Fin n) :
    Coalgebra.counit (R := R) (similitudeRelationMatrix R n C i j) = 0 := by
  have hm : (similitudeRelationMatrix R n C).map
      (Bialgebra.counitAlgHom R (ambientCoordHopfAlgebra R n)) = 0 := by
    rw [similitudeRelationMatrix_map, map_counit_ambientGenericMatrix, counit_ambientMultiplierT,
      Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, one_smul, sub_self]
  simpa only [Matrix.map_apply, Bialgebra.counitAlgHom_apply, Matrix.zero_apply] using
    congrFun (congrFun hm i) j

/-- Matrix comultiplication framing identity for $\Delta(\mathcal{R}_C)$. -/
theorem similitudeRelationMatrix_map_comul :
    (similitudeRelationMatrix R n C).map (Bialgebra.comulAlgHom R (ambientCoordHopfAlgebra R n)) =
      (ambientGenericMatrix R n).map (Algebra.TensorProduct.includeLeft (R := R) (S := R)) *
        (similitudeRelationMatrix R n C).map (Algebra.TensorProduct.includeRight (R := R)) *
        ((ambientGenericMatrix R n).map (Algebra.TensorProduct.includeLeft (R := R) (S := R)))ᵀ +
      Algebra.TensorProduct.includeRight (R := R) (A := ambientCoordHopfAlgebra R n)
          (ambientMultiplierT R n) •
        (similitudeRelationMatrix R n C).map (Algebra.TensorProduct.includeLeft (R := R) (S := R))
    := by
  have halg : ∀ {S : Type u} [CommRing S] (Y Z Ct : Matrix (Fin n) (Fin n) S) (U V : S),
      (Y * Z) * Ct * (Y * Z)ᵀ - (U * V) • Ct =
        Y * (Z * Ct * Zᵀ - V • Ct) * Yᵀ + V • (Y * Ct * Yᵀ - U • Ct) := fun Y Z Ct U V ↦ by
    rw [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, mul_comm V U, sub_add_sub_cancel]; simp only [Matrix.mul_assoc]
  have hc := similitudeRelationMatrix_map R n C
    (S := ambientCoordHopfAlgebra R n ⊗[R] ambientCoordHopfAlgebra R n)
    (Bialgebra.comulAlgHom R (ambientCoordHopfAlgebra R n))
  have hl := similitudeRelationMatrix_map R n C
    (S := ambientCoordHopfAlgebra R n ⊗[R] ambientCoordHopfAlgebra R n)
    (Algebra.TensorProduct.includeLeft (R := R) (S := R) (B := ambientCoordHopfAlgebra R n))
  have hr := similitudeRelationMatrix_map R n C
    (S := ambientCoordHopfAlgebra R n ⊗[R] ambientCoordHopfAlgebra R n)
    (Algebra.TensorProduct.includeRight (R := R) (A := ambientCoordHopfAlgebra R n))
  rw [hc, hl, hr, map_comul_ambientGenericMatrix, comul_ambientMultiplierT]
  exact halg (S := ambientCoordHopfAlgebra R n ⊗[R] ambientCoordHopfAlgebra R n) _ _ _ _ _

private theorem twoSided_mul_mem {S : Type*} [CommRing S] {I : Ideal S}
    (P A Q : Matrix (Fin n) (Fin n) S) (hA : ∀ k l, A k l ∈ I) (i j : Fin n) :
    (P * A * Q) i j ∈ I := by
  rw [Matrix.mul_apply]; refine Ideal.sum_mem _ fun k _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]; refine Ideal.sum_mem _ fun l _ ↦ ?_
  exact mul_comm (P i l * A l k) (Q k j) ▸ Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (hA l k))

/-- Comultiplication closure of `similitudeRelationMatrix` entries. -/
theorem comul_similitudeRelationMatrix_mem (i j : Fin n) :
    Coalgebra.comul (R := R) (similitudeRelationMatrix R n C i j) ∈
      Ideal.leftTensorIdeal (R := R) (B := ambientCoordHopfAlgebra R n)
          (Ideal.span (similitudeRelationSet R n C)) ⊔
        Ideal.rightTensorIdeal (R := R) (A := ambientCoordHopfAlgebra R n)
          (Ideal.span (similitudeRelationSet R n C)) := by
  have h := congrFun (congrFun (similitudeRelationMatrix_map_comul R n C) i) j
  rw [Matrix.map_apply, Bialgebra.comulAlgHom_apply] at h; rw [h, Matrix.add_apply]
  refine Ideal.add_mem _ (Ideal.mem_sup_right ?_) (Ideal.mem_sup_left ?_)
  · refine twoSided_mul_mem (S := ambientCoordHopfAlgebra R n ⊗[R] ambientCoordHopfAlgebra R n) n
      _ _ _ (fun k l ↦ ?_) i j
    rw [Matrix.map_apply]; exact Ideal.includeRight_mem_rightTensorIdeal (R := R) _
      (Ideal.subset_span (similitudeRelationMatrix_mem_similitudeRelationSet R n C k l))
  · rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.includeLeft_mem_leftTensorIdeal (R := R) _
      (Ideal.subset_span (similitudeRelationMatrix_mem_similitudeRelationSet R n C i j)))

/-- Matrix antipode framing identity for $S(\mathcal{R}_C)$. -/
theorem similitudeRelationMatrix_map_antipode :
    (similitudeRelationMatrix R n C).map
        (HopfAlgebra.antipodeAlgHom (R := R) (A := ambientCoordHopfAlgebra R n)) =
      -((((ambientMultiplierUnit R n)⁻¹ : (ambientCoordHopfAlgebra R n)ˣ) :
          ambientCoordHopfAlgebra R n) •
        ((ambientGenericMatrix R n)⁻¹ * similitudeRelationMatrix R n C *
          ((ambientGenericMatrix R n)⁻¹)ᵀ)) := by
  have hdet := isUnit_det_ambientGenericMatrix R n
  have hsm : ∀ {S : Type u} [CommRing S] (P M Q : Matrix (Fin n) (Fin n) S) (c : S),
      P * (c • M) * Q = c • (P * M * Q) := fun _ _ _ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]
  have hkey : (ambientGenericMatrix R n)⁻¹ * similitudeRelationMatrix R n C *
      ((ambientGenericMatrix R n)⁻¹)ᵀ = C.map (algebraMap R (ambientCoordHopfAlgebra R n)) -
      ambientMultiplierT R n • ((ambientGenericMatrix R n)⁻¹ *
        C.map (algebraMap R (ambientCoordHopfAlgebra R n)) * ((ambientGenericMatrix R n)⁻¹)ᵀ) := by
    rw [similitudeRelationMatrix_def, Matrix.mul_sub, Matrix.sub_mul]; congr 1
    · simp only [Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet,
        Matrix.transpose_one, Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
    · exact hsm _ _ _ _
  rw [similitudeRelationMatrix_map R n C (S := ambientCoordHopfAlgebra R n)
      (HopfAlgebra.antipodeAlgHom (R := R) (A := ambientCoordHopfAlgebra R n)),
    map_antipode_ambientGenericMatrix, HopfAlgebra.antipodeAlgHom_apply,
    antipode_ambientMultiplierT, hkey, smul_sub, smul_smul, ← val_ambientMultiplierUnit,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, neg_sub]

/-- Antipode closure of `similitudeRelationMatrix` entries in `Ideal.span similitudeRelationSet`. -/
theorem antipode_similitudeRelationMatrix_mem (i j : Fin n) :
    HopfAlgebra.antipode R (similitudeRelationMatrix R n C i j) ∈
      Ideal.span (similitudeRelationSet R n C) := by
  have h := congrFun (congrFun (similitudeRelationMatrix_map_antipode R n C) i) j
  rw [Matrix.map_apply, HopfAlgebra.antipodeAlgHom_apply] at h
  rw [h, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  exact neg_mem (Ideal.mul_mem_left _ _ (twoSided_mul_mem (S := ambientCoordHopfAlgebra R n) n
    _ _ _ (fun k l ↦ Ideal.subset_span
      (similitudeRelationMatrix_mem_similitudeRelationSet R n C k l)) i j))

/-- Hopf ideal $I_C \subseteq \mathcal{H}_{n,R}$ generated by `similitudeRelationSet`. -/
noncomputable def similitudeHopfIdeal : HopfIdeal R (ambientCoordHopfAlgebra R n) :=
  HopfIdeal.ofSpan (similitudeRelationSet R n C)
    (fun _ ⟨ij, h⟩ ↦ h ▸ comul_similitudeRelationMatrix_mem R n C ij.1 ij.2)
    (fun _ ⟨ij, h⟩ ↦ h ▸ counit_similitudeRelationMatrix R n C ij.1 ij.2)
    (fun _ ⟨ij, h⟩ ↦ h ▸ antipode_similitudeRelationMatrix_mem R n C ij.1 ij.2)

/-- Underlying ideal of `similitudeHopfIdeal` is the span of `similitudeRelationSet`. -/
@[simp]
theorem similitudeHopfIdeal_toIdeal :
    (similitudeHopfIdeal R n C).toIdeal = Ideal.span (similitudeRelationSet R n C) := by
  rw [similitudeHopfIdeal, HopfIdeal.ofSpan_toIdeal]
end AmbientHopf
section QuotientAndPoints
variable (R : Type u) [CommRing R] (n : ℕ) (C : Matrix (Fin n) (Fin n) R)
/-- Kernel-containment characterization for $I_C$ along $\psi : \mathcal{H}_{n,R} \to S$. -/
@[simp↓]
theorem similitudeHopfIdeal_toIdeal_le_ker_iff {S : Type*} [Ring S] [Algebra R S]
    (ψ : ambientCoordHopfAlgebra R n →ₐ[R] S) :
    (similitudeHopfIdeal R n C).toIdeal ≤ RingHom.ker (ψ : _ →+* S) ↔
      (ambientGenericMatrix R n).map ψ * C.map (algebraMap R S) *
        ((ambientGenericMatrix R n).map ψ)ᵀ = ψ (ambientMultiplierT R n) • C.map (algebraMap R S) :=
  by rw [similitudeHopfIdeal_toIdeal, Ideal.span_le, ← sub_eq_zero, ← similitudeRelationMatrix_map]
     exact ⟨fun h ↦ Matrix.ext fun i j ↦
       h (similitudeRelationMatrix_mem_similitudeRelationSet R n C i j),
       fun h _ ⟨ij, h'⟩ ↦ h' ▸ congrFun (congrFun h ij.1) ij.2⟩

/-- Quotient coordinate Hopf algebra $\mathcal{O}(\mathrm{GSim}_n(C)) = \mathcal{H}_{n,R} / I_C$. -/
noncomputable abbrev similitudeCoordHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (ambientCoordHopfAlgebra R n) (similitudeHopfIdeal R n C)

/-- Quotient coordinate morphism $q_C : \mathcal{H}_{n,R} \to \mathcal{O}(\mathrm{GSim}_n(C))$. -/
@[expose] noncomputable def similitudeCoordMap :
    ambientCoordHopfAlgebra R n ⟶ similitudeCoordHopfAlgebra R n C :=
  CommHopfAlgCat.mkQuotient (ambientCoordHopfAlgebra R n) (similitudeHopfIdeal R n C)

/-- Definitional formula for `similitudeCoordMap`. -/
theorem similitudeCoordMap_def : similitudeCoordMap R n C =
    CommHopfAlgCat.mkQuotient (ambientCoordHopfAlgebra R n) (similitudeHopfIdeal R n C) := rfl

/-- The quotient map `similitudeCoordMap` annihilates every entry of `similitudeRelationMatrix`. -/
@[simp]
theorem similitudeCoordMap_similitudeRelationMatrix (i j : Fin n) :
    (similitudeCoordMap R n C).hom (similitudeRelationMatrix R n C i j) = 0 :=
  (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr (HopfIdeal.mem_toIdeal.mp
    (similitudeHopfIdeal_toIdeal R n C ▸
      Ideal.subset_span (similitudeRelationMatrix_mem_similitudeRelationSet R n C i j)))

/-- Constant-form similitude affine $R$-group scheme $\mathrm{GSim}_{n,R}(C)$. -/
noncomputable abbrev similitudeGroupScheme :=
  CommHopfAlgCat.quotientSpec (ambientCoordHopfAlgebra R n) (similitudeHopfIdeal R n C)

/-- Ambient product convolution-points group isomorphism onto $\mathrm{GL}_n(A) \times A^\times$. -/
@[expose] noncomputable def ambientPointsMulEquiv {A : Type w} [CommRing A] [Algebra R A] :
    WithConv (ambientCoordHopfAlgebra R n →ₐ[R] A) ≃* GL (Fin n) A × Aˣ :=
  (AffineGroup.Product.pointsMulEquiv (R := R)
      (H₁ := GeneralLinear.coordinateHopfAlgebra R n) (H₂ := R[T;T⁻¹]) (A := A)).trans
    ((GeneralLinear.pointsMulEquiv (R := R) (A := A) n).prodCongr
      (MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)))

/-- Matrix coordinate of `ambientPointsMulEquiv` evaluates `ambientGenericMatrix`. -/
@[simp]
theorem coe_fst_ambientPointsMulEquiv_apply {A : Type w} [CommRing A] [Algebra R A]
    (ψ : WithConv (ambientCoordHopfAlgebra R n →ₐ[R] A)) :
    ((ambientPointsMulEquiv R n ψ).1 : Matrix (Fin n) (Fin n) A) =
      (ambientGenericMatrix R n).map ψ.ofConv := by
  change ((GeneralLinear.pointsMulEquiv n ((AffineGroup.Product.pointsMulEquiv ψ).1) :
    GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = _
  rw [AffineGroup.Product.pointsMulEquiv_apply, GeneralLinear.pointsMulEquiv_apply,
    BialgHom.mapDomain_apply, ← GeneralLinear.map_genericMatrix_eq_coe_pointToGeneralLinear,
    Bialgebra.TensorProduct.includeLeft_toAlgHom, ambientGenericMatrix_def, Matrix.map_map]; rfl

/-- Scalar multiplier coordinate of `ambientPointsMulEquiv` evaluates `ambientMultiplierT`. -/
@[simp]
theorem coe_snd_ambientPointsMulEquiv_apply {A : Type w} [CommRing A] [Algebra R A]
    (ψ : WithConv (ambientCoordHopfAlgebra R n →ₐ[R] A)) :
    ((ambientPointsMulEquiv R n ψ).2 : A) = ψ.ofConv (ambientMultiplierT R n) := by
  change (MultiplicativeGroup.pointsMulEquiv ((AffineGroup.Product.pointsMulEquiv ψ).2) : A) = _
  rw [AffineGroup.Product.pointsMulEquiv_apply, MultiplicativeGroup.pointsMulEquiv_apply,
    laurentEvalEquiv_symm_apply, BialgHom.mapDomain_apply_apply,
    ← BialgHom.coe_toAlgHom, Bialgebra.TensorProduct.includeRight_toAlgHom, ambientMultiplierT_def]

/-- Formula for the inverse of `ambientPointsMulEquiv`. -/
@[simp]
theorem ambientPointsMulEquiv_symm_apply {A : Type w} [CommRing A] [Algebra R A]
    (p : GL (Fin n) A × Aˣ) :
    (ambientPointsMulEquiv R n).symm p = toConv (Algebra.TensorProduct.productMap
      ((GeneralLinear.pointsMulEquiv (R := R) (A := A) n).symm p.1).ofConv
      (laurentEval (R := R) p.2)) := by
  change AffineGroup.Product.pointsMulEquiv.symm
    ((GeneralLinear.pointsMulEquiv (R := R) (A := A) n).symm p.1,
     (MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).symm p.2) = _
  rw [AffineGroup.Product.pointsMulEquiv_symm_apply, MultiplicativeGroup.pointsMulEquiv_symm_apply,
    ofConv_toConv]

/-- Naturality of `ambientPointsMulEquiv` in the value algebra. -/
theorem ambientPointsMulEquiv_mapValue {A : Type w} {B : Type w'} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
    (ψ : WithConv (ambientCoordHopfAlgebra R n →ₐ[R] A)) :
    ambientPointsMulEquiv R n (AlgHom.mapValue (H := ambientCoordHopfAlgebra R n) φ ψ) =
      (GeneralLinearGroup.map (φ : A →+* B) (ambientPointsMulEquiv R n ψ).1,
        Units.map (φ : A →* B) (ambientPointsMulEquiv R n ψ).2) :=
  Prod.ext
    (by change GeneralLinear.pointsMulEquiv n
          ((AffineGroup.Product.pointsMulEquiv (AlgHom.mapValue φ ψ)).1) = _
        rw [AffineGroup.Product.pointsMulEquiv_mapValue, GeneralLinear.pointsMulEquiv_mapValue]
        rfl)
    (by change MultiplicativeGroup.pointsMulEquiv
          ((AffineGroup.Product.pointsMulEquiv (AlgHom.mapValue φ ψ)).2) = _
        rw [AffineGroup.Product.pointsMulEquiv_mapValue,
          MultiplicativeGroup.pointsMulEquiv_mapValue]; rfl)

/-- Ambient point membership in the subgroup cut out by `similitudeHopfIdeal`. -/
theorem mem_similitudeQuotientPointsSubgroup_iff {A : Type w} [CommRing A] [Algebra R A]
    (ψ : HopfAlgebra.points (R := R) (H := ambientCoordHopfAlgebra R n) (CommAlgCat.of R A)) :
    ψ ∈ CommHopfAlgCat.quotientPointsSubgroup (ambientCoordHopfAlgebra R n)
        (similitudeHopfIdeal R n C) (CommAlgCat.of R A) ↔
      ambientPointsMulEquiv R n ψ ∈ similitudeSubgroup R n C A := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff, mem_similitudeSubgroup_iff,
    coe_fst_ambientPointsMulEquiv_apply, coe_snd_ambientPointsMulEquiv_apply,
    ← similitudeHopfIdeal_toIdeal_le_ker_iff]
  exact ⟨fun h x hx ↦ RingHom.mem_ker.mpr (h x (HopfIdeal.mem_toIdeal.mp hx)),
    fun h x hx ↦ RingHom.mem_ker.mp (h (HopfIdeal.mem_toIdeal.mpr hx))⟩

/-- Canonical convolution-points isomorphism $\Phi_{C,A}$ onto `similitudeSubgroup`. -/
noncomputable def similitudePointsMulEquiv {A : Type w} [CommRing A] [Algebra R A] :
    WithConv (similitudeCoordHopfAlgebra R n C →ₐ[R] A) ≃* similitudeSubgroup R n C A :=
  (CommHopfAlgCat.quotientPointsSubgroupIso (ambientCoordHopfAlgebra R n)
      (similitudeHopfIdeal R n C) (CommAlgCat.of R A)).groupIsoToMulEquiv.trans
    { toFun := fun g ↦ ⟨ambientPointsMulEquiv R n g.1,
        (mem_similitudeQuotientPointsSubgroup_iff R n C g.1).mp g.2⟩
      invFun := fun x ↦ ⟨(ambientPointsMulEquiv R n).symm x.1,
        (mem_similitudeQuotientPointsSubgroup_iff R n C _).mpr
          (((ambientPointsMulEquiv R n).apply_symm_apply x.1).symm ▸ x.2)⟩
      left_inv := fun g ↦ Subtype.ext ((ambientPointsMulEquiv R n).symm_apply_apply g.1)
      right_inv := fun x ↦ Subtype.ext ((ambientPointsMulEquiv R n).apply_symm_apply x.1)
      map_mul' := fun g h ↦ Subtype.ext (map_mul (ambientPointsMulEquiv R n) g.1 h.1) }

/-- Underlying pair of `similitudePointsMulEquiv` via `ambientPointsMulEquiv`. -/
@[simp]
theorem similitudePointsMulEquiv_apply {A : Type w} [CommRing A] [Algebra R A]
    (f : WithConv (similitudeCoordHopfAlgebra R n C →ₐ[R] A)) :
    (similitudePointsMulEquiv R n C f : GL (Fin n) A × Aˣ) =
      ambientPointsMulEquiv R n (toConv (f.ofConv.comp ((similitudeCoordMap R n C).hom :
        ambientCoordHopfAlgebra R n →ₐ[R] similitudeCoordHopfAlgebra R n C))) :=
  (congrArg (fun g : CommHopfAlgCat.quotientPointsSubgroup (ambientCoordHopfAlgebra R n)
      (similitudeHopfIdeal R n C) (CommAlgCat.of R A) ↦ ambientPointsMulEquiv R n g.1)
    (CommHopfAlgCat.quotientPointsSubgroupIso_hom_apply (ambientCoordHopfAlgebra R n)
      (similitudeHopfIdeal R n C) (CommAlgCat.of R A) f)).trans
    (congrArg (ambientPointsMulEquiv R n) (CommHopfAlgCat.quotientPointsHom_apply
      (ambientCoordHopfAlgebra R n) (similitudeHopfIdeal R n C) (CommAlgCat.of R A) f))

/-- Evaluation of `(similitudePointsMulEquiv).symm` on elements in the image of $q_C$. -/
@[simp]
theorem similitudePointsMulEquiv_symm_apply {A : Type w} [CommRing A] [Algebra R A]
    (x : similitudeSubgroup R n C A) (h : ambientCoordHopfAlgebra R n) :
    (((similitudePointsMulEquiv R n C).symm x).ofConv) ((similitudeCoordMap R n C).hom h) =
      ((ambientPointsMulEquiv R n).symm x.1).ofConv h := by
  have hhom : CommHopfAlgCat.quotientPointsHom (ambientCoordHopfAlgebra R n)
      (similitudeHopfIdeal R n C) (CommAlgCat.of R A) ((similitudePointsMulEquiv R n C).symm x) =
      (ambientPointsMulEquiv R n).symm x.1 := (ambientPointsMulEquiv R n).injective <| by
    rw [MulEquiv.apply_symm_apply, CommHopfAlgCat.quotientPointsHom_apply, ← similitudeCoordMap_def,
      ← similitudePointsMulEquiv_apply, MulEquiv.apply_symm_apply]
  have hq := congrArg (fun p : WithConv (ambientCoordHopfAlgebra R n →ₐ[R] A) ↦ p.ofConv h) hhom
  rwa [CommHopfAlgCat.quotientPointsHom_apply_apply,
    ← CommHopfAlgCat.mkQuotient_apply (ambientCoordHopfAlgebra R n) (similitudeHopfIdeal R n C) h]
    at hq

/-- Naturality of `similitudePointsMulEquiv` along $\varphi : A \to B$. -/
theorem similitudePointsMulEquiv_mapValue {A : Type w} {B : Type w'} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
    (f : WithConv (similitudeCoordHopfAlgebra R n C →ₐ[R] A)) :
    similitudePointsMulEquiv R n C (AlgHom.mapValue (H := similitudeCoordHopfAlgebra R n C) φ f) =
      mapSimilitudeSubgroup R n C φ (similitudePointsMulEquiv R n C f) := by
  apply Subtype.ext
  have hnat := (CommHopfAlgCat.mapValue_quotientPointsHom (ambientCoordHopfAlgebra R n)
    (similitudeHopfIdeal R n C) φ f).symm
  rw [CommHopfAlgCat.quotientPointsHom_apply, CommHopfAlgCat.quotientPointsHom_apply] at hnat
  rw [similitudePointsMulEquiv_apply, similitudeCoordMap_def, hnat, ambientPointsMulEquiv_mapValue,
    mapSimilitudeSubgroup_apply, similitudePointsMulEquiv_apply, similitudeCoordMap_def]

/-- First-projection homomorphism $\mathrm{pr}_1 : \mathrm{GSim}_n(C)(A) \to \mathrm{GL}_n(A)$. -/
def fstHom (A : Type w) [CommRing A] [Algebra R A] : similitudeSubgroup R n C A →* GL (Fin n) A :=
  (MonoidHom.fst (GL (Fin n) A) Aˣ).comp (similitudeSubgroup R n C A).subtype

/-- Definitional formula for `fstHom`. -/
theorem fstHom_def (A : Type w) [CommRing A] [Algebra R A] :
    fstHom R n C A = (MonoidHom.fst (GL (Fin n) A) Aˣ).comp (similitudeSubgroup R n C A).subtype :=
  by rfl

/-- Evaluation of `fstHom` returns the underlying matrix unit. -/
@[grind =]
theorem fstHom_apply {A : Type w} [CommRing A] [Algebra R A] (x : similitudeSubgroup R n C A) :
    fstHom R n C A x = x.1.1 := by rfl

/-- Image of $\mathrm{pr}_1 : \mathrm{GSim}_n(C)(A) \to \mathrm{GL}_n(A)$. -/
theorem range_fstHom (A : Type w) [CommRing A] [Algebra R A] :
    ((fstHom R n C A).range : Set (GL (Fin n) A)) =
      {g : GL (Fin n) A | ∃ μ : Aˣ, (g : Matrix (Fin n) (Fin n) A) * C.map (algebraMap R A) *
        (g : Matrix (Fin n) (Fin n) A)ᵀ = (μ : A) • C.map (algebraMap R A)} := by
  ext g; rw [SetLike.mem_coe, MonoidHom.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1.2, hx ▸ x.2⟩, fun ⟨μ, hμ⟩ ↦ ⟨⟨(g, μ), hμ⟩, rfl⟩⟩

/-- Matrix faithfulness: when $C$ has at least one unit entry, `fstHom` is injective. -/
theorem fst_injective_of_isUnit_entry (A : Type w) [CommRing A] [Algebra R A]
    (hC : ∃ i₀ j₀, IsUnit (C i₀ j₀)) : Function.Injective (fstHom R n C A) := by
  obtain ⟨i₀, j₀, hu⟩ := hC; intro x y hxy; refine Subtype.ext <| Prod.ext hxy (Units.ext ?_)
  have hx := (mem_similitudeSubgroup_iff R n C).mp x.2
  rw [show x.1.1 = y.1.1 from hxy] at hx
  have hentry := congrFun (congrFun (hx.symm.trans y.2) i₀) j₀
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hentry
  exact (hu.map (algebraMap R A)).mul_right_cancel hentry
end QuotientAndPoints
section MultiplierAndDet
variable (R : Type u) [CommRing R] (n : ℕ) (C : Matrix (Fin n) (Fin n) R)
/-- Multiplier bialgebra morphism $\mu_{\mathrm{coord}}$ into $\mathcal{O}(\mathrm{GSim}_n(C))$. -/
noncomputable def multiplierBialgHom : R[T;T⁻¹] →ₐc[R] similitudeCoordHopfAlgebra R n C :=
  (similitudeCoordMap R n C).hom.comp (Bialgebra.TensorProduct.includeRight (R := R)
    (H₁ := GeneralLinear.coordinateHopfAlgebra R n) (H₂ := R[T;T⁻¹]))

/-- Definitional formula for `multiplierBialgHom`. -/
theorem multiplierBialgHom_def : multiplierBialgHom R n C =
    (similitudeCoordMap R n C).hom.comp (Bialgebra.TensorProduct.includeRight (R := R)
      (H₁ := GeneralLinear.coordinateHopfAlgebra R n) (H₂ := R[T;T⁻¹])) := by rfl

/-- Evaluation of `multiplierBialgHom` on a Laurent polynomial. -/
@[simp]
theorem multiplierBialgHom_apply (f : R[T;T⁻¹]) : multiplierBialgHom R n C f =
    (similitudeCoordMap R n C).hom ((1 : GeneralLinear.coordinateHopfAlgebra R n) ⊗ₜ[R] f) := by
  rw [multiplierBialgHom_def, BialgHom.comp_apply, Bialgebra.TensorProduct.includeRight_apply]

/-- Multiplier coordinate morphism in `CommHopfAlgCat R`. -/
noncomputable def multiplierCoordHom :
    _root_.CommHopfAlgCat.of R R[T;T⁻¹] ⟶ similitudeCoordHopfAlgebra R n C :=
  _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.includeRight (R := R)) ≫
    similitudeCoordMap R n C

/-- Definitional formula for `multiplierCoordHom`. -/
theorem multiplierCoordHom_def : multiplierCoordHom R n C =
    _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.includeRight (R := R)) ≫
      similitudeCoordMap R n C := by rfl

/-- Underlying bialgebra homomorphism of `multiplierCoordHom`. -/
theorem hom_multiplierCoordHom :
    (multiplierCoordHom R n C).hom = multiplierBialgHom R n C := by rfl

/-- Second-projection multiplier homomorphism $\mu_A : \mathrm{GSim}_n(C)(A) \to A^\times$. -/
def multiplierHom (A : Type w) [CommRing A] [Algebra R A] : similitudeSubgroup R n C A →* Aˣ :=
  (MonoidHom.snd (GL (Fin n) A) Aˣ).comp (similitudeSubgroup R n C A).subtype

/-- Definitional formula for `multiplierHom`. -/
theorem multiplierHom_def (A : Type w) [CommRing A] [Algebra R A] :
    multiplierHom R n C A =
      (MonoidHom.snd (GL (Fin n) A) Aˣ).comp (similitudeSubgroup R n C A).subtype := by rfl

/-- Evaluation of `multiplierHom` returns the scalar multiplier unit. -/
@[grind =]
theorem multiplierHom_apply {A : Type w} [CommRing A] [Algebra R A]
    (x : similitudeSubgroup R n C A) : multiplierHom R n C A x = x.1.2 := by rfl

/-- Pointwise compatibility of `multiplierBialgHom` with `multiplierHom`. -/
theorem pointsMulEquiv_mapDomain_multiplierBialgHom {A : Type w} [CommRing A] [Algebra R A]
    (f : WithConv (similitudeCoordHopfAlgebra R n C →ₐ[R] A)) :
    MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)
        (BialgHom.mapDomain (multiplierBialgHom R n C) f) =
      multiplierHom R n C A (similitudePointsMulEquiv R n C f) := by
  apply Units.ext
  rw [MultiplicativeGroup.pointsMulEquiv_apply, BialgHom.mapDomain_apply, ofConv_toConv,
    laurentEvalEquiv_symm_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom, multiplierBialgHom_apply,
    multiplierHom_apply]
  have hsnd := coe_snd_ambientPointsMulEquiv_apply R n (toConv (f.ofConv.comp
    ((similitudeCoordMap R n C).hom : ambientCoordHopfAlgebra R n →ₐ[R] _)))
  rw [ofConv_toConv, AlgHom.comp_apply, ambientMultiplierT_def,
    Algebra.TensorProduct.includeRight_apply] at hsnd
  exact hsnd.symm.trans (congrArg (fun p : GL (Fin n) A × Aˣ ↦ (p.2 : A))
    (similitudePointsMulEquiv_apply R n C f).symm)

/-- Precomposition with `multiplierBialgHom` induces `multiplierHom` on $A$-points. -/
theorem pointsMulEquiv_comp_multiplierBialgHom (A : Type w) [CommRing A] [Algebra R A] :
    (MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).toMonoidHom.comp
        (BialgHom.mapDomain (A := A) (multiplierBialgHom R n C)) =
      (multiplierHom R n C A).comp (similitudePointsMulEquiv R n C (A := A)).toMonoidHom := by
  ext f : 1; exact pointsMulEquiv_mapDomain_multiplierBialgHom R n C f

/-- Constant-form isometric subgroup $\mathrm{Iso}_n(C)(A) \le \mathrm{GL}_n(A)$. -/
def isometricSubgroup (A : Type w) [CommRing A] [Algebra R A] : Subgroup (GL (Fin n) A) where
  carrier := {g : GL (Fin n) A | (g : Matrix (Fin n) (Fin n) A) * C.map (algebraMap R A) *
    (g : Matrix (Fin n) (Fin n) A)ᵀ = C.map (algebraMap R A)}
  one_mem' := by simp [Set.mem_ofPred_eq]
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at hg hh ⊢; rw [mul_form_mul_transpose n g h, hh, hg]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have hsim : (g, (1 : Aˣ)) ∈ similitudeSubgroup R n C A := by
      rw [mem_similitudeSubgroup_iff, Units.val_one, one_smul]; exact hg
    simpa only [mem_similitudeSubgroup_iff, Prod.fst_inv, Prod.snd_inv, inv_one,
      Units.val_one, one_smul] using (similitudeSubgroup R n C A).inv_mem hsim

/-- Underlying carrier set of `isometricSubgroup`. -/
theorem isometricSubgroup_def (A : Type w) [CommRing A] [Algebra R A] :
    (isometricSubgroup R n C A : Set (GL (Fin n) A)) =
      {g : GL (Fin n) A | (g : Matrix (Fin n) (Fin n) A) * C.map (algebraMap R A) *
        (g : Matrix (Fin n) (Fin n) A)ᵀ = C.map (algebraMap R A)} := by rfl

/-- Membership criterion for `isometricSubgroup`. -/
@[simp, grind =]
theorem mem_isometricSubgroup_iff {A : Type w} [CommRing A] [Algebra R A] {g : GL (Fin n) A} :
    g ∈ isometricSubgroup R n C A ↔ (g : Matrix (Fin n) (Fin n) A) * C.map (algebraMap R A) *
      (g : Matrix (Fin n) (Fin n) A)ᵀ = C.map (algebraMap R A) := Iff.rfl

/-- Canonical group isomorphism $\ker(\mu_A) \xrightarrow{\sim} \mathrm{Iso}_n(C)(A)$. -/
def kerMultiplierMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    (multiplierHom R n C A).ker ≃* isometricSubgroup R n C A where
  toFun x := ⟨x.1.1.1, by
    have hx := (mem_similitudeSubgroup_iff R n C).mp x.1.2
    rw [show x.1.1.2 = 1 from MonoidHom.mem_ker.mp x.2, Units.val_one, one_smul] at hx; exact hx⟩
  invFun g := ⟨⟨(g.1, 1), by rw [mem_similitudeSubgroup_iff, Units.val_one, one_smul]; exact g.2⟩,
    rfl⟩
  left_inv x := Subtype.ext <| Subtype.ext <| Prod.ext rfl (MonoidHom.mem_ker.mp x.2).symm
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl

/-- Underlying matrix unit of `kerMultiplierMulEquiv`. -/
@[grind =]
theorem coe_kerMultiplierMulEquiv_apply {A : Type w} [CommRing A] [Algebra R A]
    (x : (multiplierHom R n C A).ker) :
    (kerMultiplierMulEquiv R n C A x : GL (Fin n) A) = x.1.1.1 := by rfl

/-- Underlying pair of `(kerMultiplierMulEquiv).symm` has multiplier $1$. -/
@[grind =]
theorem coe_kerMultiplierMulEquiv_symm_apply {A : Type w} [CommRing A] [Algebra R A]
    (g : isometricSubgroup R n C A) :
    (((kerMultiplierMulEquiv R n C A).symm g).1.1 : GL (Fin n) A × Aˣ) = (g.1, 1) := by rfl

/-- Bridge to `TauCeti.ConstantForm`: `isometricSubgroup` equals the Hopf-ideal point subgroup. -/
theorem isometricSubgroup_eq_hopfIdealPointsSubgroup (A : Type w) [CommRing A] [Algebra R A] :
    isometricSubgroup R n C A =
      GeneralLinear.hopfIdealPointsSubgroup n (definingHopfIdeal R n C) A := by
  ext g; rw [mem_isometricSubgroup_iff, GeneralLinear.mem_hopfIdealPointsSubgroup_iff,
    ← CommHopfAlgCat.mem_quotientPointsSubgroup_iff
      (GeneralLinear.coordinateHopfAlgebra R n) (definingHopfIdeal R n C) (CommAlgCat.of R A),
    mem_definingPointsSubgroup_iff, MulEquiv.apply_symm_apply]

/-- Bridge from $A$-points of `ConstantForm.coordinateHopfAlgebra` to `isometricSubgroup`. -/
noncomputable def constantFormPointsMulEquiv {A : Type w} [CommRing A] [Algebra R A] :
    WithConv (coordinateHopfAlgebra R n C →ₐ[R] A) ≃* isometricSubgroup R n C A :=
  (CommHopfAlgCat.quotientPointsSubgroupIso (GeneralLinear.coordinateHopfAlgebra R n)
      (definingHopfIdeal R n C) (CommAlgCat.of R A)).groupIsoToMulEquiv.trans
    { toFun := fun g ↦ ⟨GeneralLinear.pointsMulEquiv n g.1,
        (mem_definingPointsSubgroup_iff R n C g.1).mp g.2⟩
      invFun := fun g ↦ ⟨(GeneralLinear.pointsMulEquiv (R := R) (A := A) n).symm g.1,
        (mem_definingPointsSubgroup_iff R n C _).mpr
          (((GeneralLinear.pointsMulEquiv (R := R) (A := A) n).apply_symm_apply g.1).symm ▸ g.2)⟩
      left_inv := fun g ↦ Subtype.ext ((GeneralLinear.pointsMulEquiv n).symm_apply_apply g.1)
      right_inv := fun g ↦ Subtype.ext ((GeneralLinear.pointsMulEquiv n).apply_symm_apply g.1)
      map_mul' := fun g h ↦ Subtype.ext (map_mul (GeneralLinear.pointsMulEquiv n) g.1 h.1) }

/-- Determinant--multiplier identity $(\det g)^2 = \mu^n$ when $\det C \in R^\times$. -/
theorem det_sq_eq_multiplier_pow {A : Type w} [CommRing A] [Algebra R A] (hC : IsUnit C.det)
    {g : GL (Fin n) A} {μ : Aˣ} (hg : (g, μ) ∈ similitudeSubgroup R n C A) :
    GeneralLinearGroup.det g ^ 2 = μ ^ n := by
  rw [mem_similitudeSubgroup_iff] at hg
  apply Units.ext; simp only [Units.val_pow_eq_pow_val]
  change (g : Matrix (Fin n) (Fin n) A).det ^ 2 = (μ : A) ^ n
  have hdet := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
    show (g : Matrix (Fin n) (Fin n) A).det * (C.map (algebraMap R A)).det *
      (g : Matrix (Fin n) (Fin n) A).det = (g : Matrix (Fin n) (Fin n) A).det ^ 2 *
      (C.map (algebraMap R A)).det by ring, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  exact (hC.map (algebraMap R A)).mul_right_cancel hdet
end MultiplierAndDet
end PaperLib.ConstantForm

namespace PaperLib.GeneralSymplectic
open TauCeti (JFin JFin_map JFin_submatrix GLSymplecticFin)
universe u w
variable (R : Type u) [CommRing R] (m : ℕ)
/-- General symplectic similitude subgroup $\mathrm{GSp}_{2m}(A) = \mathrm{GSim}_{2m}(J_m)(A)$. -/
@[expose] def similitudeSubgroup (A : Type w) [CommRing A] [Algebra R A] :
    Subgroup (GL (Fin (m + m)) A × Aˣ) := ConstantForm.similitudeSubgroup R (m + m) (JFin m R) A

/-- Definitional formula for `GeneralSymplectic.similitudeSubgroup`. -/
theorem similitudeSubgroup_def (A : Type w) [CommRing A] [Algebra R A] :
    similitudeSubgroup R m A = ConstantForm.similitudeSubgroup R (m + m) (JFin m R) A := by rfl

/-- Membership criterion for `GeneralSymplectic.similitudeSubgroup`. -/
@[simp, grind =]
theorem mem_similitudeSubgroup_iff {A : Type w} [CommRing A] [Algebra R A]
    {p : GL (Fin (m + m)) A × Aˣ} :
    p ∈ similitudeSubgroup R m A ↔ (p.1 : Matrix _ _ A) * JFin m A * (p.1 : Matrix _ _ A)ᵀ =
      (p.2 : A) • JFin m A := by
  rw [similitudeSubgroup_def, ConstantForm.mem_similitudeSubgroup_iff, JFin_map]

/-- Coordinate Hopf algebra $\mathcal{O}(\mathrm{GSp}_{2m,R})$. -/
noncomputable abbrev coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  ConstantForm.similitudeCoordHopfAlgebra R (m + m) (JFin m R)

/-- General symplectic affine group scheme $\mathrm{GSp}_{2m,R}$. -/
noncomputable abbrev groupScheme := ConstantForm.similitudeGroupScheme R (m + m) (JFin m R)

/-- Natural convolution-points group isomorphism for $\mathrm{GSp}_{2m,R}$. -/
noncomputable def pointsMulEquiv {A : Type w} [CommRing A] [Algebra R A] :
    WithConv (coordinateHopfAlgebra R m →ₐ[R] A) ≃* similitudeSubgroup R m A :=
  ConstantForm.similitudePointsMulEquiv R (m + m) (JFin m R)

/-- Multiplier homomorphism $\mu_A : \mathrm{GSp}_{2m}(A) \to A^\times$. -/
def multiplierHom (A : Type w) [CommRing A] [Algebra R A] : similitudeSubgroup R m A →* Aˣ :=
  ConstantForm.multiplierHom R (m + m) (JFin m R) A

/-- Definitional formula for `GeneralSymplectic.multiplierHom`. -/
theorem multiplierHom_def (A : Type w) [CommRing A] [Algebra R A] :
    multiplierHom R m A = ConstantForm.multiplierHom R (m + m) (JFin m R) A := by rfl

/-- Evaluation of `GeneralSymplectic.multiplierHom` returns the scalar multiplier unit. -/
@[grind =]
theorem multiplierHom_apply {A : Type w} [CommRing A] [Algebra R A]
    (x : similitudeSubgroup R m A) : multiplierHom R m A x = x.1.2 := by rfl

/-- Bridge to `TauCeti.GLSymplecticFin`: $\ker(\mu_A) \simeq \mathrm{Sp}_{2m}(A)$. -/
def kerMultiplierMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    (multiplierHom R m A).ker ≃* GLSymplecticFin m A where
  toFun x := ⟨x.1.1.1, by
    have hx := (mem_similitudeSubgroup_iff R m).mp x.1.2
    rw [show x.1.1.2 = 1 from MonoidHom.mem_ker.mp x.2, Units.val_one, one_smul,
      ← GLSymplecticFin.mem_iff] at hx; exact hx⟩
  invFun g := ⟨⟨(g.1, 1), by
    rw [mem_similitudeSubgroup_iff, Units.val_one, one_smul]; exact GLSymplecticFin.mem_iff.mp g.2⟩,
    rfl⟩
  left_inv x := Subtype.ext <| Subtype.ext <| Prod.ext rfl (MonoidHom.mem_ker.mp x.2).symm
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl

/-- Underlying matrix unit of `GeneralSymplectic.kerMultiplierMulEquiv`. -/
@[grind =]
theorem coe_kerMultiplierMulEquiv_apply {A : Type w} [CommRing A] [Algebra R A]
    (x : (multiplierHom R m A).ker) :
    (kerMultiplierMulEquiv R m A x : GL (Fin (m + m)) A) = x.1.1.1 := by rfl

/-- Underlying pair of `(GeneralSymplectic.kerMultiplierMulEquiv).symm` has multiplier $1$. -/
@[grind =]
theorem coe_kerMultiplierMulEquiv_symm_apply {A : Type w} [CommRing A] [Algebra R A]
    (g : GLSymplecticFin m A) :
    (((kerMultiplierMulEquiv R m A).symm g).1.1 : GL (Fin (m + m)) A × Aˣ) = (g.1, 1) := by rfl

/-- Diagonal entry vector $(a, \dots, a, 1, \dots, 1)$ for $D_m(a) = \mathrm{diag}(a I_m, I_m)$. -/
def lagrangianDiagVec {A : Type w} [CommRing A] (a : A) : Fin (m + m) → A :=
  Sum.elim (fun _ : Fin m ↦ a) (fun _ : Fin m ↦ 1) ∘ finSumFinEquiv.symm

private theorem lagrangianDiagVec_one {A : Type w} [CommRing A] :
    lagrangianDiagVec m (1 : A) = fun _ ↦ 1 := by
  ext i; simp only [lagrangianDiagVec, Function.comp_apply]
  rcases finSumFinEquiv.symm i with _ | _ <;> rfl

private theorem lagrangianDiagVec_mul {A : Type w} [CommRing A] (a b : A) :
    lagrangianDiagVec m (a * b) = lagrangianDiagVec m a * lagrangianDiagVec m b := by
  ext i; simp only [Pi.mul_apply, lagrangianDiagVec, Function.comp_apply]
  rcases finSumFinEquiv.symm i with _ | _ <;> simp

/-- Invertible Lagrangian block-diagonal matrix $D_m(\lambda) = \mathrm{diag}(\lambda I_m, I_m)$. -/
def lagrangianDiagGL (A : Type w) [CommRing A] (u : Aˣ) : GL (Fin (m + m)) A where
  val := Matrix.diagonal (lagrangianDiagVec m (u : A))
  inv := Matrix.diagonal (lagrangianDiagVec m ((u⁻¹ : Aˣ) : A))
  val_inv := by rw [Matrix.diagonal_mul_diagonal, ← Pi.mul_def, ← lagrangianDiagVec_mul,
    Units.mul_inv, lagrangianDiagVec_one, Matrix.diagonal_one]
  inv_val := by rw [Matrix.diagonal_mul_diagonal, ← Pi.mul_def, ← lagrangianDiagVec_mul,
    Units.inv_mul, lagrangianDiagVec_one, Matrix.diagonal_one]

/-- Underlying matrix of `lagrangianDiagGL` is diagonal with entries `lagrangianDiagVec`. -/
theorem coe_lagrangianDiagGL {A : Type w} [CommRing A] (u : Aˣ) :
    (lagrangianDiagGL m A u : Matrix _ _ A) =
      Matrix.diagonal (lagrangianDiagVec m (u : A)) := by rfl

/-- Symplectic similitude identity $D_m(\lambda) J_m D_m(\lambda)^{\mathsf{T}} = \lambda J_m$. -/
theorem lagrangianDiagGL_mul_JFin_mul_transpose {A : Type w} [CommRing A] (u : Aˣ) :
    (lagrangianDiagGL m A u : Matrix _ _ A) * JFin m A *
      (lagrangianDiagGL m A u : Matrix _ _ A)ᵀ = (u : A) • JFin m A := by
  rw [coe_lagrangianDiagGL, Matrix.diagonal_transpose]; ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i; obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective j
  have hJ : JFin m A (finSumFinEquiv p) (finSumFinEquiv q) = Matrix.J (Fin m) A p q := by
    simpa only [Matrix.submatrix_apply] using congrFun (congrFun (JFin_submatrix m A) p) q
  rw [hJ]; simp only [lagrangianDiagVec, Function.comp_apply, Equiv.symm_apply_apply]
  rcases p with p | p <;> rcases q with q | q <;> simp [Matrix.J, mul_comm]

/-- Lagrangian diagonal splitting $s_{m,A} : A^\times \to \mathrm{GSp}_{2m}(A)$. -/
def diagonalSplitting (A : Type w) [CommRing A] [Algebra R A] :
    Aˣ →* similitudeSubgroup R m A where
  toFun u := ⟨(lagrangianDiagGL m A u, u),
    (mem_similitudeSubgroup_iff R m).mpr (lagrangianDiagGL_mul_JFin_mul_transpose m u)⟩
  map_one' := Subtype.ext <| Prod.ext (Units.ext <| by
    change Matrix.diagonal (lagrangianDiagVec m ((1 : Aˣ) : A)) = 1
    rw [Units.val_one, lagrangianDiagVec_one, Matrix.diagonal_one]) rfl
  map_mul' u v := Subtype.ext <| Prod.ext (Units.ext <| by
    change Matrix.diagonal (lagrangianDiagVec m ((u * v : Aˣ) : A)) =
      Matrix.diagonal (lagrangianDiagVec m (u : A)) * Matrix.diagonal (lagrangianDiagVec m (v : A))
    rw [Units.val_mul, Matrix.diagonal_mul_diagonal, ← Pi.mul_def, lagrangianDiagVec_mul]) rfl

/-- Definitional pair formula for `diagonalSplitting`. -/
theorem diagonalSplitting_def (A : Type w) [CommRing A] [Algebra R A] (u : Aˣ) :
    (diagonalSplitting R m A u : GL (Fin (m + m)) A × Aˣ) = (lagrangianDiagGL m A u, u) := by rfl

/-- Underlying pair of `diagonalSplitting` applied to a unit. -/
@[grind =]
theorem coe_diagonalSplitting_apply {A : Type w} [CommRing A] [Algebra R A] (u : Aˣ) :
    (diagonalSplitting R m A u : GL (Fin (m + m)) A × Aˣ) = (lagrangianDiagGL m A u, u) := by rfl

/-- Pointwise right-inverse property $\mu_A(s_{m,A}(u)) = u$. -/
@[grind =]
theorem multiplierHom_diagonalSplitting {A : Type w} [CommRing A] [Algebra R A] (u : Aˣ) :
    multiplierHom R m A (diagonalSplitting R m A u) = u := by rfl

/-- Right-inverse identity $\mu_A \circ s_{m,A} = \mathrm{id}_{A^\times}$. -/
theorem multiplierHom_comp_diagonalSplitting (A : Type w) [CommRing A] [Algebra R A] :
    (multiplierHom R m A).comp (diagonalSplitting R m A) = MonoidHom.id Aˣ := by rfl

/-- Unconditional surjectivity of $\mu_A : \mathrm{GSp}_{2m}(A) \to A^\times$. -/
theorem surjective_multiplierHom (A : Type w) [CommRing A] [Algebra R A] :
    Function.Surjective (multiplierHom R m A) :=
  fun u ↦ ⟨diagonalSplitting R m A u, multiplierHom_diagonalSplitting R m u⟩

/-- Real specialization: $-1 \in \mathrm{im}(\mu_{\mathrm{GSp}_{2m}(\mathbb{R})})$ for all $m$. -/
theorem neg_one_mem_range_multiplierHom_real : (-1 : ℝˣ) ∈ (multiplierHom ℝ m ℝ).range :=
  ⟨diagonalSplitting ℝ m ℝ (-1), multiplierHom_diagonalSplitting ℝ m (-1)⟩
end PaperLib.GeneralSymplectic

namespace PaperLib.GeneralOrthogonal
open TauCeti (JFin JFin_submatrix)
universe u w
section General
variable (R : Type u) [CommRing R] (n : ℕ)
/-- General orthogonal similitude subgroup $\mathrm{GO}_n(A) = \mathrm{GSim}_n(I_n)(A)$. -/
@[expose] def similitudeSubgroup (A : Type w) [CommRing A] [Algebra R A] :
    Subgroup (GL (Fin n) A × Aˣ) :=
  ConstantForm.similitudeSubgroup R n 1 A

/-- Definitional formula for `GeneralOrthogonal.similitudeSubgroup`. -/
theorem similitudeSubgroup_def (A : Type w) [CommRing A] [Algebra R A] :
    similitudeSubgroup R n A = ConstantForm.similitudeSubgroup R n 1 A := by rfl

/-- Membership criterion for `GeneralOrthogonal.similitudeSubgroup`. -/
@[simp, grind =]
theorem mem_similitudeSubgroup_iff {A : Type w} [CommRing A] [Algebra R A] {p : GL (Fin n) A × Aˣ} :
    p ∈ similitudeSubgroup R n A ↔ (p.1 : Matrix (Fin n) (Fin n) A) *
      (p.1 : Matrix (Fin n) (Fin n) A)ᵀ = (p.2 : A) • (1 : Matrix (Fin n) (Fin n) A) := by
  rw [similitudeSubgroup_def, ConstantForm.mem_similitudeSubgroup_iff,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

/-- Coordinate Hopf algebra $\mathcal{O}(\mathrm{GO}_{n,R})$. -/
noncomputable abbrev coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  ConstantForm.similitudeCoordHopfAlgebra R n 1

/-- General orthogonal affine group scheme $\mathrm{GO}_{n,R}$. -/
noncomputable abbrev groupScheme := ConstantForm.similitudeGroupScheme R n 1

/-- Natural convolution-points group isomorphism for $\mathrm{GO}_{n,R}$. -/
noncomputable def pointsMulEquiv {A : Type w} [CommRing A] [Algebra R A] :
    WithConv (coordinateHopfAlgebra R n →ₐ[R] A) ≃* similitudeSubgroup R n A :=
  ConstantForm.similitudePointsMulEquiv R n 1

/-- Multiplier homomorphism $\mu_A : \mathrm{GO}_n(A) \to A^\times$. -/
def multiplierHom (A : Type w) [CommRing A] [Algebra R A] : similitudeSubgroup R n A →* Aˣ :=
  ConstantForm.multiplierHom R n 1 A

/-- Definitional formula for `GeneralOrthogonal.multiplierHom`. -/
theorem multiplierHom_def (A : Type w) [CommRing A] [Algebra R A] :
    multiplierHom R n A = ConstantForm.multiplierHom R n 1 A := by rfl

/-- Evaluation of `GeneralOrthogonal.multiplierHom` returns the scalar multiplier unit. -/
@[grind =]
theorem multiplierHom_apply {A : Type w} [CommRing A] [Algebra R A]
    (x : similitudeSubgroup R n A) : multiplierHom R n A x = x.1.2 := by rfl
section OrthogonalKernel
attribute [local instance] starRingOfComm
/-- Bridge to `Matrix.orthogonalGroup`: $\ker(\mu_A) \simeq \mathrm{O}_n(A)$. -/
def kerMultiplierMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    (multiplierHom R n A).ker ≃* Matrix.orthogonalGroup (Fin n) A where
  toFun x := ⟨(x.1.1.1 : Matrix (Fin n) (Fin n) A), by
    have hx := (mem_similitudeSubgroup_iff R n).mp x.1.2
    rw [show x.1.1.2 = 1 from MonoidHom.mem_ker.mp x.2, Units.val_one, one_smul] at hx
    exact (Matrix.mem_orthogonalGroup_iff (Fin n) A).mpr hx⟩
  invFun g := ⟨⟨(Unitary.toUnits g, 1), by
    rw [mem_similitudeSubgroup_iff, Units.val_one, one_smul]
    exact Unitary.val_toUnits_apply g ▸ (Matrix.mem_orthogonalGroup_iff (Fin n) A).mp g.2⟩, rfl⟩
  left_inv x := Subtype.ext <| Subtype.ext <|
    Prod.ext (TauCeti.Orthogonal.toUnits_mk n x.1.1.1 _) (MonoidHom.mem_ker.mp x.2).symm
  right_inv g := Subtype.ext (Unitary.val_toUnits_apply g)
  map_mul' _ _ := rfl

/-- Underlying matrix of `GeneralOrthogonal.kerMultiplierMulEquiv`. -/
theorem coe_kerMultiplierMulEquiv_apply {A : Type w} [CommRing A] [Algebra R A]
    (x : (multiplierHom R n A).ker) :
    (kerMultiplierMulEquiv R n A x : Matrix (Fin n) (Fin n) A) =
      (x.1.1.1 : Matrix _ _ A) := by rfl

/-- Underlying pair of `(GeneralOrthogonal.kerMultiplierMulEquiv).symm` has multiplier $1$. -/
theorem coe_kerMultiplierMulEquiv_symm_apply {A : Type w} [CommRing A] [Algebra R A]
    (g : Matrix.orthogonalGroup (Fin n) A) :
    (((kerMultiplierMulEquiv R n A).symm g).1.1 : GL (Fin n) A × Aˣ) =
      (Unitary.toUnits g, 1) := by rfl
end OrthogonalKernel
end General
section RealPositivity
/-- For $n \ge 1$, every $(g, \mu) \in \mathrm{GO}_n(\mathbb{R})$ has $\mu > 0$ in $\mathbb{R}$. -/
theorem multiplier_pos_real (n : ℕ) [NeZero n] {g : GL (Fin n) ℝ} {μ : ℝˣ}
    (hg : (g, μ) ∈ similitudeSubgroup ℝ n ℝ) : (0 : ℝ) < (μ : ℝ) := by
  have h00 := congrFun (congrFun ((mem_similitudeSubgroup_iff ℝ n).mp hg) (0 : Fin n)) (0 : Fin n)
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact lt_of_le_of_ne (h00 ▸ Finset.sum_nonneg fun _ _ ↦ by
    rw [Matrix.transpose_apply]; exact mul_self_nonneg _) (Units.ne_zero μ).symm

/-- For $n \ge 1$, $\mathrm{im}(\mu_{\mathrm{GO}_n(\mathbb{R})}) = \mathbb{R}_{>0}^\times$. -/
theorem range_multiplierHom_real (n : ℕ) [NeZero n] :
    (multiplierHom ℝ n ℝ).range = Units.posSubgroup ℝ := by
  ext r; rw [MonoidHom.mem_range, Units.mem_posSubgroup]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ multiplier_pos_real n x.2, fun hr ↦ ?_⟩
  let s : ℝˣ := Units.mk0 (√(r : ℝ)) (Real.sqrt_ne_zero'.mpr hr)
  refine ⟨⟨(Units.map (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ)).toMonoidHom s, r), ?_⟩, rfl⟩
  rw [mem_similitudeSubgroup_iff]
  change algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (s : ℝ) *
    (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (s : ℝ))ᵀ = (r : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
  exact congrArg (· • (1 : Matrix (Fin n) (Fin n) ℝ)) (Real.mul_self_sqrt hr.le)

/-- For $n \ge 1$ (`[NeZero n]`), $-1 \notin \mathrm{im}(\mu_{\mathrm{GO}_n(\mathbb{R})})$. -/
theorem neg_one_notMem_range_multiplierHom_real (n : ℕ) [NeZero n] :
    (-1 : ℝˣ) ∉ (multiplierHom ℝ n ℝ).range := by
  rw [range_multiplierHom_real, Units.mem_posSubgroup, Units.val_neg, Units.val_one]
  exact not_lt.mpr (by norm_num)

/-- For $n \ge 1$ (`[NeZero n]`), $\mu_{\mathrm{GO}_n(\mathbb{R})}$ is not surjective. -/
theorem not_surjective_multiplierHom_real (n : ℕ) [NeZero n] :
    ¬ Function.Surjective (multiplierHom ℝ n ℝ) :=
  fun hsurj ↦ neg_one_notMem_range_multiplierHom_real n (hsurj (-1))

/-- Contrast at $-1 \in \mathbb{R}^\times$ between $\mathrm{GSp}_{2m}$ and $\mathrm{GO}_n$. -/
theorem neg_one_symplectic_vs_orthogonal_real (m n : ℕ) [NeZero n] :
    (-1 : ℝˣ) ∈ (GeneralSymplectic.multiplierHom ℝ m ℝ).range ∧
      (-1 : ℝˣ) ∉ (multiplierHom ℝ n ℝ).range :=
  ⟨GeneralSymplectic.neg_one_mem_range_multiplierHom_real m,
    neg_one_notMem_range_multiplierHom_real n⟩
end RealPositivity
section RationalWitnesses
/-- Rational rotation-dilation $\begin{psmallmatrix} 3 & 4 \\ -4 & 3 \end{psmallmatrix}$. -/
private def pythagoreanGLTwoRat : GL (Fin 2) ℚ where
  val := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 3 else 4) else (if j = 0 then -4 else 3)
  inv := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 3 / 25 else -4 / 25) else (if j = 0 then 4 / 25 else 3 / 25)
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Positive non-isometric orthogonal similitude witness over $\mathbb{Q}$. -/
theorem exists_nonIsometric_similitude_rat :
    ∃ p : GL (Fin 2) ℚ × ℚˣ,
      p ∈ ConstantForm.similitudeSubgroup ℚ 2 (1 : Matrix (Fin 2) (Fin 2) ℚ) ℚ ∧
        p.2 ≠ 1 ∧ p.1 ∉ ConstantForm.isometricSubgroup ℚ 2 (1 : Matrix (Fin 2) (Fin 2) ℚ) ℚ := by
  refine ⟨(pythagoreanGLTwoRat, Units.mk0 (25 : ℚ) (by norm_num)), ?_,
    fun h ↦ by have hv := congrArg Units.val h; norm_num at hv, fun h ↦ ?_⟩
  · rw [ConstantForm.mem_similitudeSubgroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pythagoreanGLTwoRat, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [ConstantForm.mem_isometricSubgroup_iff] at h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [pythagoreanGLTwoRat, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Negative orthogonal non-similitude and symplectic similitude witness $\mathrm{diag}(2, 1)$. -/
theorem exists_nonSimilitude_and_symplectic_witness_rat :
    ∃ (g : GL (Fin (1 + 1)) ℚ) (μ₀ : ℚˣ), (μ₀ : ℚ) = 2 ∧
      (∀ μ : ℚˣ, (g, μ) ∉ ConstantForm.similitudeSubgroup ℚ (1 + 1) (1 : Matrix _ _ ℚ) ℚ) ∧
      (g, μ₀) ∈ GeneralSymplectic.similitudeSubgroup ℚ 1 ℚ ∧
      (g, (1 : ℚˣ)) ∉ GeneralSymplectic.similitudeSubgroup ℚ 1 ℚ := by
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  have he0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by rw [Equiv.symm_apply_eq]; rfl
  have he1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by rw [Equiv.symm_apply_eq]; rfl
  refine ⟨GeneralSymplectic.lagrangianDiagGL 1 ℚ u2, u2, rfl, fun μ hmem ↦ ?_,
    (GeneralSymplectic.diagonalSplitting ℚ 1 ℚ u2).2, fun h1 ↦ ?_⟩
  · rw [ConstantForm.mem_similitudeSubgroup_iff] at hmem
    have h00 := congrFun (congrFun hmem 0) 0; have h11 := congrFun (congrFun hmem 1) 1
    simp only [GeneralSymplectic.coe_lagrangianDiagGL, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, ite_true, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, GeneralSymplectic.lagrangianDiagVec, Function.comp_apply, he0, he1, Sum.elim_inl,
      Sum.elim_inr] at h00 h11
    have h41 : (2 : ℚ) * 2 = 1 := h00.trans h11.symm; norm_num at h41
  · have hJ : JFin 1 ℚ 1 0 = 1 := by
      have hsub := congrFun (congrFun (JFin_submatrix 1 ℚ) (Sum.inr 0)) (Sum.inl 0)
      rw [Matrix.submatrix_apply, show finSumFinEquiv (Sum.inr 0) = (1 : Fin (1 + 1)) from rfl,
        show finSumFinEquiv (Sum.inl 0) = (0 : Fin (1 + 1)) from rfl] at hsub
      exact hsub.trans (by simp [Matrix.J])
    have hinj := ConstantForm.fst_injective_of_isUnit_entry ℚ (1 + 1) (JFin 1 ℚ) ℚ
      ⟨1, 0, hJ ▸ isUnit_one⟩
    have hval : (u2 : ℚ) = 1 := congrArg (fun z ↦ (z.1.2 : ℚ))
      (@hinj (GeneralSymplectic.diagonalSplitting ℚ 1 ℚ u2) ⟨_, h1⟩ rfl)
    norm_num [u2] at hval
end RationalWitnesses
end PaperLib.GeneralOrthogonal
