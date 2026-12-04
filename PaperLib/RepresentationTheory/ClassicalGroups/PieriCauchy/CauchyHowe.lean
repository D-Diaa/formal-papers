module

public import PaperLib.RepresentationTheory.Tensor.External
public import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
public import TauCeti.RepresentationTheory.Rep.DirectSum.Basic

import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
import PaperLib.RepresentationTheory.ClassicalGroups.PieriCauchy.BiRational
import PaperLib.RepresentationTheory.Tensor.ExternalKunneth
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

/-!
# Bimodule Cauchy and Dual Cauchy ($\mathrm{GL}_m \times \mathrm{GL}_n$ Howe) Decompositions

Using the bi-rational product-torus determination theorem from
`PaperLib.RepresentationTheory.ClassicalGroups.PieriCauchy.BiRational`, evaluating characters on
the product diagonal torus promotes the symmetric-function Cauchy and dual Cauchy identities to
multiplicity-free representation-level direct-sum decompositions over
$\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$:

- `TauCeti.nonempty_equiv_symmetricPower_externalTensor_stdRep` and
  `TauCeti.finrank_symmetricPower_externalTensor_stdRep` prove symmetric $\mathrm{GL}_m \times
  \mathrm{GL}_n$ Howe duality for $\mathrm{Sym}^d(\mathbb{C}^m \otimes_{\mathbb{C}}
  \mathbb{C}^n)$.
- `TauCeti.nonempty_equiv_exteriorPower_externalTensor_stdRep` and
  `TauCeti.choose_mul_eq_sum_finrank_weylModuleOfShape_conjugate` prove skew $\mathrm{GL}_m
  \times \mathrm{GL}_n$ Howe duality for $\bigwedge^d(\mathbb{C}^m \otimes_{\mathbb{C}}
  \mathbb{C}^n)$, with irreducibility and pairwise non-equivalence of external Weyl summands
  (`TauCeti.isIrreducible_externalTensor_weylRepOfShape`,
  `TauCeti.finrank_intertwiningMap_externalTensor_weylRepOfShape`,
  `TauCeti.nonempty_equiv_externalTensor_weylRepOfShape_iff`).

## Main declarations

- `TauCeti.nonempty_equiv_symmetricPower_externalTensor_stdRep`,
  `TauCeti.finrank_symmetricPower_externalTensor_stdRep`: symmetric Cauchy–Howe bimodule
  decomposition and dimension identity.
- `TauCeti.nonempty_equiv_exteriorPower_externalTensor_stdRep`,
  `TauCeti.choose_mul_eq_sum_finrank_weylModuleOfShape_conjugate`: exterior dual Cauchy–Howe
  bimodule decomposition and dimension identity.
- `TauCeti.isIrreducible_externalTensor_weylRepOfShape`,
  `TauCeti.finrank_intertwiningMap_externalTensor_weylRepOfShape`,
  `TauCeti.nonempty_equiv_externalTensor_weylRepOfShape_iff`: irreducibility, intertwining-space
  dimensions, and pairwise non-equivalence of external Weyl summands.
-/

public section

open Matrix MvPolynomial TensorProduct
open TauCeti.Matrix.GeneralLinearGroup
open YoungDiagram (ofPartition)

namespace TauCeti

/-! ### Cauchy and Dual Cauchy ($\mathrm{GL}_m \times \mathrm{GL}_n$ Howe) Decompositions -/

section CauchyHowe

private theorem externalTensor_stdRep_diagGL_apply_basis {m n : ℕ}
    (u : Fin m → ℂˣ) (v : Fin n → ℂˣ) (p : Fin m × Fin n) :
    ((stdRep ℂ m).externalTensor (stdRep ℂ n)) (diagGL u, diagGL v)
        (((Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin n))) p) =
      ((u p.1 : ℂ) * (v p.2 : ℂ)) •
        (((Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin n))) p) := by
  rcases p with ⟨i, j⟩
  simp only [Module.Basis.tensorProduct_apply, Representation.externalTensor_apply_tmul,
    stdRep_diagGL_apply_basisFun, TensorProduct.smul_tmul_smul]

private theorem trace_symmetricPower_externalTensor_stdRep_diagonal (m n d : ℕ)
    (u : Fin m → ℂˣ) (v : Fin n → ℂˣ) :
    LinearMap.trace ℂ (Sym[ℂ]^d ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)))
        ((((stdRep ℂ m).externalTensor (stdRep ℂ n)).symmetricPower d) (diagGL u, diagGL v)) =
      eval (fun p : Fin m × Fin n ↦ (u p.1 : ℂ) * (v p.2 : ℂ))
        (hsymm (Fin m × Fin n) ℂ d) := by
  let b := (Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin n))
  rw [Representation.symmetricPower_apply,
    b.trace_map_symmetricPower_of_apply _ _ d (externalTensor_stdRep_diagGL_apply_basis u v),
    eval_hsymm]

private theorem char_exteriorPower_externalTensor_stdRep_diagonal (m n d : ℕ)
    (u : Fin m → ℂˣ) (v : Fin n → ℂˣ) :
    (((stdRep ℂ m).externalTensor (stdRep ℂ n)).exteriorPower d).character
        (diagGL u, diagGL v) =
      eval (fun p : Fin m × Fin n ↦ (u p.1 : ℂ) * (v p.2 : ℂ))
        (esymm (Fin m × Fin n) ℂ d) := by
  let b := (Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin n))
  rw [Representation.character, Representation.exteriorPower_apply,
    b.trace_map_exteriorPower_of_apply _ _ d (externalTensor_stdRep_diagGL_apply_basis u v)]
  simp only [esymm, eval_sum, eval_prod, eval_X]
  exact (Finset.sum_subtype (Finset.powersetCard d Finset.univ)
    (fun _ ↦ Finset.mem_powersetCard_univ)
    fun (s : Finset (Fin m × Fin n)) ↦ ∏ p ∈ s, (u p.1 : ℂ) * (v p.2 : ℂ)).symm

private theorem isBiRationalRep_externalTensor_weylRepOfShape (m n : ℕ) (μ ν : YoungDiagram) :
    IsBiRationalRep ((weylRepOfShape ℂ m μ).externalTensor (weylRepOfShape ℂ n ν)) :=
  (isPolynomialRep_weylRepOfShape m μ).isRationalRep.isBiRationalRep_externalTensor
    (isPolynomialRep_weylRepOfShape n ν).isRationalRep

private theorem sum_eval_schurPoly_mul_eq_sum_colLen_le {m n d : ℕ}
    (g : d.Partition → d.Partition) (u : Fin m → ℂ) (v : Fin n → ℂ) :
    (∑ μ : d.Partition,
        eval u (schurPoly (Fin m) ℂ μ) * eval v (schurPoly (Fin n) ℂ (g μ))) =
      ∑ μ : {μ : d.Partition //
          (ofPartition μ).colLen 0 ≤ m ∧ (ofPartition (g μ)).colLen 0 ≤ n},
        eval u (schurPoly (Fin m) ℂ μ.1) * eval v (schurPoly (Fin n) ℂ (g μ.1)) := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype
    (p := fun μ : d.Partition ↦
      (ofPartition μ).colLen 0 ≤ m ∧ (ofPartition (g μ)).colLen 0 ≤ n)
    (f := fun μ ↦ eval u (schurPoly (Fin m) ℂ μ) * eval v (schurPoly (Fin n) ℂ (g μ)))]
  have hzero : ∑ x : {μ : d.Partition //
      ¬((ofPartition μ).colLen 0 ≤ m ∧ (ofPartition (g μ)).colLen 0 ≤ n)},
      eval u (schurPoly (Fin m) ℂ x.1) * eval v (schurPoly (Fin n) ℂ (g x.1)) = 0 := by
    refine Fintype.sum_eq_zero _ fun x ↦ ?_
    by_cases hm : (ofPartition x.1).colLen 0 ≤ m
    · have hn : Fintype.card (Fin n) < (g x.1).parts.card := by
        rw [Fintype.card_fin, ← YoungDiagram.colLen_zero_ofPartition]
        exact Nat.lt_of_not_le fun hle ↦ x.2 ⟨hm, hle⟩
      rw [schurPoly_eq_zero_of_card_lt (σ := Fin n) (R := ℂ) (g x.1) hn, map_zero, mul_zero]
    · have hm' : Fintype.card (Fin m) < x.1.parts.card := by
        rw [Fintype.card_fin, ← YoungDiagram.colLen_zero_ofPartition]
        exact Nat.lt_of_not_le hm
      rw [schurPoly_eq_zero_of_card_lt (σ := Fin m) (R := ℂ) x.1 hm', map_zero, zero_mul]
  rw [hzero, add_zero]

/-- **Symmetric Cauchy / $\mathrm{GL}_m$–$\mathrm{GL}_n$ Howe duality**. For all $m, n, d \in
\mathbb{N}$, the $d$-th symmetric power $\mathrm{Sym}^d(\mathbb{C}^m \otimes_{\mathbb{C}}
\mathbb{C}^n)$ is equivalent over $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$ to
the direct sum of $\mathbb{S}^\mu(\mathbb{C}^m) \boxtimes \mathbb{S}^\mu(\mathbb{C}^n)$ over
partitions $\mu \vdash d$ with at most $m$ and at most $n$ rows. -/
theorem nonempty_equiv_symmetricPower_externalTensor_stdRep (m n d : ℕ) :
    Nonempty (Representation.Equiv
      (((stdRep ℂ m).externalTensor (stdRep ℂ n)).symmetricPower d)
      (Representation.directSum fun μ : {μ : d.Partition //
          (ofPartition μ).colLen 0 ≤ m ∧ (ofPartition μ).colLen 0 ≤ n} ↦
        (weylRepOfShape ℂ m (ofPartition μ.1)).externalTensor
          (weylRepOfShape ℂ n (ofPartition μ.1)))) := by
  let ι := {μ : d.Partition // (ofPartition μ).colLen 0 ≤ m ∧ (ofPartition μ).colLen 0 ≤ n}
  let _ : AddCommGroup (Sym[ℂ]^d ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) :=
    Module.addCommMonoidToAddCommGroup ℂ
  let _ (μ : d.Partition) : AddCommGroup (weylModuleOfShape ℂ m (ofPartition μ)).toSubmodule :=
    inferInstance
  let _ (μ : d.Partition) : AddCommGroup (weylModuleOfShape ℂ n (ofPartition μ)).toSubmodule :=
    inferInstance
  let _ (μ : d.Partition) : FiniteDimensional ℂ
      (weylModuleOfShape ℂ m (ofPartition μ)).toSubmodule :=
    (isPolynomialRep_weylRepOfShape m (ofPartition μ)).isRationalRep.finite
  let _ (μ : d.Partition) : FiniteDimensional ℂ
      (weylModuleOfShape ℂ n (ofPartition μ)).toSubmodule :=
    (isPolynomialRep_weylRepOfShape n (ofPartition μ)).isRationalRep.finite
  let _ (μ : ι) : AddCommGroup
      ((weylModuleOfShape ℂ m (ofPartition μ.1)).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n (ofPartition μ.1)).toSubmodule) :=
    TensorProduct.addCommGroup
  refine IsBiRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (isBiRationalRep_symmetricPower_externalTensor_stdRep m n d)
    (IsBiRationalRep.directSum fun μ ↦
      isBiRationalRep_externalTensor_weylRepOfShape m n (ofPartition μ.1) (ofPartition μ.1))
    fun u v ↦ ?_
  rw [Representation.char_directSum]
  change LinearMap.trace ℂ _ _ = _
  rw [trace_symmetricPower_externalTensor_stdRep_diagonal]
  have hcauchy := sum_aeval_schurPoly_mul_aeval_schurPoly (R := ℂ) (S := ℂ)
    (fun i : Fin m ↦ (u i : ℂ)) (fun j : Fin n ↦ (v j : ℂ)) d
  simp only [aeval_eq_eval] at hcauchy
  rw [← hcauchy, sum_eval_schurPoly_mul_eq_sum_colLen_le (fun μ ↦ μ)]
  exact Fintype.sum_congr _ _ fun μ ↦ by
    rw [Representation.char_externalTensor, char_weylRepOfShape_ofPartition_diagonal,
      char_weylRepOfShape_ofPartition_diagonal]

/-- **Dimension identity for symmetric Cauchy–Howe duality**:
$\dim_{\mathbb{C}} \mathrm{Sym}^d(\mathbb{C}^m \otimes_{\mathbb{C}} \mathbb{C}^n)$ equals the sum
of $\dim_{\mathbb{C}} \mathbb{S}^\mu(\mathbb{C}^m) \cdot \dim_{\mathbb{C}}
\mathbb{S}^\mu(\mathbb{C}^n)$ over partitions $\mu \vdash d$ with $\ell(\mu) \le m$ and
$\ell(\mu) \le n$. -/
theorem finrank_symmetricPower_externalTensor_stdRep (m n d : ℕ) :
    Module.finrank ℂ (Sym[ℂ]^d ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) =
      ∑ μ : {μ : d.Partition //
          (ofPartition μ).colLen 0 ≤ m ∧ (ofPartition μ).colLen 0 ≤ n},
        Module.finrank ℂ (weylModuleOfShape ℂ m (ofPartition μ.1)).toSubmodule *
          Module.finrank ℂ (weylModuleOfShape ℂ n (ofPartition μ.1)).toSubmodule := by
  let ι := {μ : d.Partition // (ofPartition μ).colLen 0 ≤ m ∧ (ofPartition μ).colLen 0 ≤ n}
  let _ (μ : d.Partition) : AddCommGroup (weylModuleOfShape ℂ m (ofPartition μ)).toSubmodule :=
    inferInstance
  let _ (μ : d.Partition) : AddCommGroup (weylModuleOfShape ℂ n (ofPartition μ)).toSubmodule :=
    inferInstance
  let _ (μ : ι) : AddCommGroup
      ((weylModuleOfShape ℂ m (ofPartition μ.1)).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n (ofPartition μ.1)).toSubmodule) :=
    TensorProduct.addCommGroup
  obtain ⟨e⟩ := nonempty_equiv_symmetricPower_externalTensor_stdRep m n d
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_directSum]
  exact Fintype.sum_congr _ _ fun _ ↦ Module.finrank_tensorProduct

/-- **Exterior dual Cauchy / skew $\mathrm{GL}_m$–$\mathrm{GL}_n$ Howe duality**. For all
$m, n, d \in \mathbb{N}$, the $d$-th exterior power $\bigwedge^d(\mathbb{C}^m \otimes_{\mathbb{C}}
\mathbb{C}^n)$ is equivalent over $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$ to
the direct sum of $\mathbb{S}^\mu(\mathbb{C}^m) \boxtimes \mathbb{S}^{\mu'}(\mathbb{C}^n)$ over
partitions $\mu \vdash d$ with $\ell(\mu) \le m$ and $\ell(\mu') \le n$. -/
theorem nonempty_equiv_exteriorPower_externalTensor_stdRep (m n d : ℕ) :
    Nonempty (Representation.Equiv
      (((stdRep ℂ m).externalTensor (stdRep ℂ n)).exteriorPower d)
      (Representation.directSum fun μ : {μ : d.Partition //
          (ofPartition μ).colLen 0 ≤ m ∧ (ofPartition μ.conjugate).colLen 0 ≤ n} ↦
        (weylRepOfShape ℂ m (ofPartition μ.1)).externalTensor
          (weylRepOfShape ℂ n (ofPartition μ.1.conjugate)))) := by
  let ι := {μ : d.Partition //
    (ofPartition μ).colLen 0 ≤ m ∧ (ofPartition μ.conjugate).colLen 0 ≤ n}
  let _ (μ : d.Partition) : AddCommGroup (weylModuleOfShape ℂ m (ofPartition μ)).toSubmodule :=
    inferInstance
  let _ (μ : d.Partition) : AddCommGroup (weylModuleOfShape ℂ n (ofPartition μ)).toSubmodule :=
    inferInstance
  let _ (μ : d.Partition) : FiniteDimensional ℂ
      (weylModuleOfShape ℂ m (ofPartition μ)).toSubmodule :=
    (isPolynomialRep_weylRepOfShape m (ofPartition μ)).isRationalRep.finite
  let _ (μ : d.Partition) : FiniteDimensional ℂ
      (weylModuleOfShape ℂ n (ofPartition μ)).toSubmodule :=
    (isPolynomialRep_weylRepOfShape n (ofPartition μ)).isRationalRep.finite
  let _ (μ : ι) : AddCommGroup
      ((weylModuleOfShape ℂ m (ofPartition μ.1)).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n (ofPartition μ.1.conjugate)).toSubmodule) :=
    TensorProduct.addCommGroup
  refine IsBiRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (isBiRationalRep_exteriorPower_externalTensor_stdRep m n d)
    (IsBiRationalRep.directSum fun μ ↦
      isBiRationalRep_externalTensor_weylRepOfShape m n
        (ofPartition μ.1) (ofPartition μ.1.conjugate))
    fun u v ↦ ?_
  rw [char_exteriorPower_externalTensor_stdRep_diagonal, Representation.char_directSum]
  have hdual := sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate (R := ℂ) (S := ℂ)
    (fun i : Fin m ↦ (u i : ℂ)) (fun j : Fin n ↦ (v j : ℂ)) d
  simp only [aeval_eq_eval] at hdual
  rw [← hdual, sum_eval_schurPoly_mul_eq_sum_colLen_le Nat.Partition.conjugate]
  exact Fintype.sum_congr _ _ fun μ ↦ by
    rw [Representation.char_externalTensor, char_weylRepOfShape_ofPartition_diagonal,
      char_weylRepOfShape_ofPartition_diagonal]

/-- **Dimension identity for exterior dual Cauchy–Howe duality**: $\binom{m n}{d}$ equals the sum
of $\dim_{\mathbb{C}} \mathbb{S}^\mu(\mathbb{C}^m) \cdot \dim_{\mathbb{C}}
\mathbb{S}^{\mu'}(\mathbb{C}^n)$ over partitions $\mu \vdash d$ fitting inside the $m \times n$
rectangle ($\ell(\mu) \le m$ and $\ell(\mu') \le n$). -/
theorem choose_mul_eq_sum_finrank_weylModuleOfShape_conjugate (m n d : ℕ) :
    (m * n).choose d =
      ∑ μ : {μ : d.Partition //
          (ofPartition μ).colLen 0 ≤ m ∧ (ofPartition μ.conjugate).colLen 0 ≤ n},
        Module.finrank ℂ (weylModuleOfShape ℂ m (ofPartition μ.1)).toSubmodule *
          Module.finrank ℂ (weylModuleOfShape ℂ n (ofPartition μ.1.conjugate)).toSubmodule := by
  let ι := {μ : d.Partition //
    (ofPartition μ).colLen 0 ≤ m ∧ (ofPartition μ.conjugate).colLen 0 ≤ n}
  let _ (μ : d.Partition) : AddCommGroup (weylModuleOfShape ℂ m (ofPartition μ)).toSubmodule :=
    inferInstance
  let _ (μ : d.Partition) : AddCommGroup (weylModuleOfShape ℂ n (ofPartition μ)).toSubmodule :=
    inferInstance
  let _ (μ : ι) : AddCommGroup
      ((weylModuleOfShape ℂ m (ofPartition μ.1)).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n (ofPartition μ.1.conjugate)).toSubmodule) :=
    TensorProduct.addCommGroup
  obtain ⟨e⟩ := nonempty_equiv_exteriorPower_externalTensor_stdRep m n d
  have hdimL : Module.finrank ℂ (⋀[ℂ]^d ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) = (m * n).choose d := by
    rw [exteriorPower.finrank_eq, Module.finrank_tensorProduct, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
  rw [← hdimL, e.toLinearEquiv.finrank_eq, Module.finrank_directSum]
  exact Fintype.sum_congr _ _ fun _ ↦ Module.finrank_tensorProduct

/-- **Irreducibility of external Weyl summands**: whenever $\ell(\mu) \le m$ and $\ell(\nu) \le n$,
the external tensor product $\mathbb{S}^\mu(\mathbb{C}^m) \boxtimes \mathbb{S}^\nu(\mathbb{C}^n)$
is an irreducible representation of $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$
(proved via the Künneth endomorphism formula and complete reducibility). -/
theorem isIrreducible_externalTensor_weylRepOfShape {m n : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ m) (hν : ν.colLen 0 ≤ n) :
    let _ : AddCommGroup
      ((weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n ν).toSubmodule) :=
      Module.addCommMonoidToAddCommGroup ℂ
    Representation.IsIrreducible
      (V := (weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n ν).toSubmodule)
      ((weylRepOfShape ℂ m μ).externalTensor (weylRepOfShape ℂ n ν)) := by
  let _ : AddCommGroup (weylModuleOfShape ℂ m μ).toSubmodule := inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ n ν).toSubmodule := inferInstance
  let _ : AddCommGroup
      ((weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n ν).toSubmodule) :=
    TensorProduct.addCommGroup
  have hbi := isBiRationalRep_externalTensor_weylRepOfShape m n μ ν
  have : ((weylRepOfShape ℂ m μ).externalTensor
      (weylRepOfShape ℂ n ν)).IsSemisimpleRepresentation := hbi.isSemisimpleRepresentation
  have : FiniteDimensional ℂ (weylModuleOfShape ℂ m μ).toSubmodule :=
    (isPolynomialRep_weylRepOfShape m μ).isRationalRep.finite
  have : FiniteDimensional ℂ (weylModuleOfShape ℂ n ν).toSubmodule :=
    (isPolynomialRep_weylRepOfShape n ν).isRationalRep.finite
  have : (weylRepOfShape ℂ m μ).IsIrreducible := (isIrreducible_weylRepOfShape_iff μ).mpr hμ
  have : (weylRepOfShape ℂ n ν).IsIrreducible := (isIrreducible_weylRepOfShape_iff ν).mpr hν
  refine Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one ?_
  rw [Representation.finrank_intertwiningMap_externalTensor,
    Representation.IsIrreducible.finrank_intertwiningMap_self,
    Representation.IsIrreducible.finrank_intertwiningMap_self, mul_one]

/-- **Intertwining-space dimension between external Weyl summands**: for Young diagrams $\mu, \mu'$
with at most $m$ rows and $\nu, \nu'$ with at most $n$ rows, the space of intertwining maps from
$\mathbb{S}^\mu(\mathbb{C}^m) \boxtimes \mathbb{S}^\nu(\mathbb{C}^n)$ to
$\mathbb{S}^{\mu'}(\mathbb{C}^m) \boxtimes \mathbb{S}^{\nu'}(\mathbb{C}^n)$ has dimension $1$ if
$(\mu, \nu) = (\mu', \nu')$ and $0$ otherwise. -/
theorem finrank_intertwiningMap_externalTensor_weylRepOfShape {m n : ℕ}
    {μ μ' ν ν' : YoungDiagram}
    (hμ : μ.colLen 0 ≤ m) (hμ' : μ'.colLen 0 ≤ m)
    (hν : ν.colLen 0 ≤ n) (hν' : ν'.colLen 0 ≤ n)
    [Decidable (μ = μ' ∧ ν = ν')] :
    let _ : AddCommGroup
      ((weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n ν).toSubmodule) :=
      Module.addCommMonoidToAddCommGroup ℂ
    let _ : AddCommGroup
      ((weylModuleOfShape ℂ m μ').toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n ν').toSubmodule) :=
      Module.addCommMonoidToAddCommGroup ℂ
    Module.finrank ℂ (Representation.IntertwiningMap
      ((weylRepOfShape ℂ m μ).externalTensor (weylRepOfShape ℂ n ν))
      ((weylRepOfShape ℂ m μ').externalTensor (weylRepOfShape ℂ n ν'))) =
      if μ = μ' ∧ ν = ν' then 1 else 0 := by
  classical
  let _ : AddCommGroup (weylModuleOfShape ℂ m μ).toSubmodule := inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ m μ').toSubmodule := inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ n ν).toSubmodule := inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ n ν').toSubmodule := inferInstance
  let _ : AddCommGroup
      ((weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n ν).toSubmodule) :=
    TensorProduct.addCommGroup
  let _ : AddCommGroup
      ((weylModuleOfShape ℂ m μ').toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n ν').toSubmodule) :=
    TensorProduct.addCommGroup
  have : FiniteDimensional ℂ (weylModuleOfShape ℂ m μ).toSubmodule :=
    (isPolynomialRep_weylRepOfShape m μ).isRationalRep.finite
  have : FiniteDimensional ℂ (weylModuleOfShape ℂ m μ').toSubmodule :=
    (isPolynomialRep_weylRepOfShape m μ').isRationalRep.finite
  have : FiniteDimensional ℂ (weylModuleOfShape ℂ n ν).toSubmodule :=
    (isPolynomialRep_weylRepOfShape n ν).isRationalRep.finite
  have : FiniteDimensional ℂ (weylModuleOfShape ℂ n ν').toSubmodule :=
    (isPolynomialRep_weylRepOfShape n ν').isRationalRep.finite
  have : (weylRepOfShape ℂ m μ).IsIrreducible := (isIrreducible_weylRepOfShape_iff μ).mpr hμ
  have : (weylRepOfShape ℂ m μ').IsIrreducible := (isIrreducible_weylRepOfShape_iff μ').mpr hμ'
  have : (weylRepOfShape ℂ n ν).IsIrreducible := (isIrreducible_weylRepOfShape_iff ν).mpr hν
  have : (weylRepOfShape ℂ n ν').IsIrreducible := (isIrreducible_weylRepOfShape_iff ν').mpr hν'
  rw [Representation.finrank_intertwiningMap_externalTensor]
  by_cases h1 : μ = μ'
  · subst h1
    rw [Representation.IsIrreducible.finrank_intertwiningMap_self, one_mul]
    by_cases h2 : ν = ν'
    · subst h2
      simp [Representation.IsIrreducible.finrank_intertwiningMap_self]
    · have : IsEmpty ((weylRepOfShape ℂ n ν).Equiv (weylRepOfShape ℂ n ν')) :=
        ⟨fun f ↦ h2 ((nonempty_equiv_weylRepOfShape_iff ℂ hν).mp ⟨f⟩)⟩
      simp [h2, Module.finrank_zero_of_subsingleton]
  · have : IsEmpty ((weylRepOfShape ℂ m μ).Equiv (weylRepOfShape ℂ m μ')) :=
      ⟨fun f ↦ h1 ((nonempty_equiv_weylRepOfShape_iff ℂ hμ).mp ⟨f⟩)⟩
    simp [h1, Module.finrank_zero_of_subsingleton]

/-- **Classification of equivalences between external Weyl summands**: when $\ell(\mu) \le m$ and
$\ell(\nu) \le n$, $\mathbb{S}^\mu(\mathbb{C}^m) \boxtimes \mathbb{S}^\nu(\mathbb{C}^n)$ and
$\mathbb{S}^{\mu'}(\mathbb{C}^m) \boxtimes \mathbb{S}^{\nu'}(\mathbb{C}^n)$ are equivalent over
$\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$ if and only if $\mu = \mu'$ and
$\nu = \nu'$. -/
theorem nonempty_equiv_externalTensor_weylRepOfShape_iff {m n : ℕ}
    {μ μ' ν ν' : YoungDiagram} (hμ : μ.colLen 0 ≤ m) (hν : ν.colLen 0 ≤ n) :
    Nonempty (Representation.Equiv
      ((weylRepOfShape ℂ m μ).externalTensor (weylRepOfShape ℂ n ν))
      ((weylRepOfShape ℂ m μ').externalTensor (weylRepOfShape ℂ n ν'))) ↔
      μ = μ' ∧ ν = ν' := by
  classical
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨.refl _⟩⟩
  let _ : AddCommGroup (weylModuleOfShape ℂ m μ).toSubmodule := inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ m μ').toSubmodule := inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ n ν).toSubmodule := inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ n ν').toSubmodule := inferInstance
  have hntL : Nontrivial
      ((weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n ν).toSubmodule) := by
    have := nontrivial_weylModuleOfShape ℂ m μ hμ
    have := nontrivial_weylModuleOfShape ℂ n ν hν
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : (weylModuleOfShape ℂ m μ).toSubmodule)
    exact TensorProduct.nontrivial_of_linearMap_injective_of_flat_right ℂ _ _
      (LinearMap.toSpanSingleton ℂ _ v₀) (smul_left_injective ℂ hv₀)
  have hntR : Nontrivial
      ((weylModuleOfShape ℂ m μ').toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n ν').toSubmodule) :=
    e.toLinearEquiv.symm.toEquiv.nontrivial
  have hμ' : μ'.colLen 0 ≤ m := by
    by_contra! hlt
    have hbot : (weylModuleOfShape ℂ m μ').toSubmodule = ⊥ := by
      rw [(weylModuleOfShape_eq_bot_iff ℂ m μ').mpr hlt, Subrepresentation.toSubmodule_bot]
    have : Subsingleton (weylModuleOfShape ℂ m μ').toSubmodule := by rw [hbot]; infer_instance
    exact not_subsingleton _ (inferInstance : Subsingleton
      ((weylModuleOfShape ℂ m μ').toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n ν').toSubmodule))
  have hν' : ν'.colLen 0 ≤ n := by
    by_contra! hlt
    have hbot : (weylModuleOfShape ℂ n ν').toSubmodule = ⊥ := by
      rw [(weylModuleOfShape_eq_bot_iff ℂ n ν').mpr hlt, Subrepresentation.toSubmodule_bot]
    have : Subsingleton (weylModuleOfShape ℂ n ν').toSubmodule := by rw [hbot]; infer_instance
    exact not_subsingleton _ (inferInstance : Subsingleton
      ((weylModuleOfShape ℂ m μ').toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n ν').toSubmodule))
  let _ : AddCommGroup
      ((weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n ν).toSubmodule) :=
    TensorProduct.addCommGroup
  let _ : AddCommGroup
      ((weylModuleOfShape ℂ m μ').toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n ν').toSubmodule) :=
    TensorProduct.addCommGroup
  have : FiniteDimensional ℂ (weylModuleOfShape ℂ m μ).toSubmodule :=
    (isPolynomialRep_weylRepOfShape m μ).isRationalRep.finite
  have : FiniteDimensional ℂ (weylModuleOfShape ℂ m μ').toSubmodule :=
    (isPolynomialRep_weylRepOfShape m μ').isRationalRep.finite
  have : FiniteDimensional ℂ (weylModuleOfShape ℂ n ν).toSubmodule :=
    (isPolynomialRep_weylRepOfShape n ν).isRationalRep.finite
  have : FiniteDimensional ℂ (weylModuleOfShape ℂ n ν').toSubmodule :=
    (isPolynomialRep_weylRepOfShape n ν').isRationalRep.finite
  have : (weylRepOfShape ℂ m μ).IsIrreducible := (isIrreducible_weylRepOfShape_iff μ).mpr hμ
  have : (weylRepOfShape ℂ m μ').IsIrreducible := (isIrreducible_weylRepOfShape_iff μ').mpr hμ'
  have : (weylRepOfShape ℂ n ν).IsIrreducible := (isIrreducible_weylRepOfShape_iff ν).mpr hν
  have : (weylRepOfShape ℂ n ν').IsIrreducible := (isIrreducible_weylRepOfShape_iff ν').mpr hν'
  have hne0 : (e.toIntertwiningMap : Representation.IntertwiningMap
      ((weylRepOfShape ℂ m μ).externalTensor (weylRepOfShape ℂ n ν))
      ((weylRepOfShape ℂ m μ').externalTensor (weylRepOfShape ℂ n ν'))) ≠ 0 := by
    obtain ⟨z, hz⟩ := exists_ne
      (0 : (weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n ν).toSubmodule)
    intro h0
    have hez : e.toLinearEquiv z = 0 :=
      LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h0) z
    exact hz (e.toLinearEquiv.injective (hez.trans (map_zero e.toLinearEquiv).symm))
  have hntHom : Nontrivial (Representation.IntertwiningMap
      ((weylRepOfShape ℂ m μ).externalTensor (weylRepOfShape ℂ n ν))
      ((weylRepOfShape ℂ m μ').externalTensor (weylRepOfShape ℂ n ν'))) := ⟨⟨_, 0, hne0⟩⟩
  have hntTensor := (Representation.externalTensorIntertwiningEquiv
    (weylRepOfShape ℂ m μ) (weylRepOfShape ℂ m μ')
    (weylRepOfShape ℂ n ν) (weylRepOfShape ℂ n ν')).toEquiv.nontrivial
  refine ⟨?_, ?_⟩
  · by_contra h1
    have : IsEmpty ((weylRepOfShape ℂ m μ).Equiv (weylRepOfShape ℂ m μ')) :=
      ⟨fun f ↦ h1 ((nonempty_equiv_weylRepOfShape_iff ℂ hμ).mp ⟨f⟩)⟩
    exact not_subsingleton _ (inferInstance : Subsingleton
      (Representation.IntertwiningMap (weylRepOfShape ℂ m μ) (weylRepOfShape ℂ m μ') ⊗[ℂ]
        Representation.IntertwiningMap (weylRepOfShape ℂ n ν) (weylRepOfShape ℂ n ν')))
  · by_contra h2
    have : IsEmpty ((weylRepOfShape ℂ n ν).Equiv (weylRepOfShape ℂ n ν')) :=
      ⟨fun f ↦ h2 ((nonempty_equiv_weylRepOfShape_iff ℂ hν).mp ⟨f⟩)⟩
    exact not_subsingleton _ (inferInstance : Subsingleton
      (Representation.IntertwiningMap (weylRepOfShape ℂ m μ) (weylRepOfShape ℂ m μ') ⊗[ℂ]
        Representation.IntertwiningMap (weylRepOfShape ℂ n ν) (weylRepOfShape ℂ n ν')))

end CauchyHowe

end TauCeti
