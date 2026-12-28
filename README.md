# KreinLattice

A Lean 4 / Mathlib formalization of the paper

> M. P. van Loon, *A lattice characterization of Krein spaces*. Preprint on Zenodo,
> [doi:10.5281/zenodo.25495677](https://doi.org/10.5281/zenodo.25495677) (this DOI always
> points to the latest version).

The paper characterizes the lattices of closed subspaces of Krein spaces among lattices with
an involution x ↦ x′ in which an element may meet its own complement (x ⋏ x′ ≠ 0,
"isotropic" elements). The formalization checks both directions of the main theorem and the
results on splitting elements, with no assumptions beyond Lean's standard axioms.

## Main theorem

Let α be a complete lattice with an order-reversing involution x ↦ x′ (a *relative
lattice*). The following are equivalent:

1. α is a **Krein lattice**: it is atomistic with the covering law (A), every line contains a
   third atom (I), and there is an element p with
   (K1) p ⋏ p′ = 0, (K2) the orthomodular law below p and below p′, and
   (K3) a Solèr sequence below p;
2. α is isomorphic, as a relative lattice, to the lattice of closed subspaces (M′′ = M) of an
   infinite-dimensional Krein space over ℝ, ℂ or the quaternions ℍ.

Lean: `KreinLattice.krein_theorem` in
[`KreinLattice/Main/Theorem.lean`](KreinLattice/Main/Theorem.lean).

Along the way the following results from the literature are **proved**, not assumed:

| Result | Source | Folder |
|---|---|---|
| Coordinatization of the projective geometry of atoms (Desargues, the division ring of a line, homogeneous coordinates) | classical | `Lattice/`, `Coord/` |
| The Birkhoff–von Neumann theorem on polarities (Holland's Theorem 3.6): a polarity gives an involution and a hermitian form, also with isotropic vectors | S. S. Holland, Bull. AMS 32 (1995) | `Holland/` |
| Solèr's theorem: an orthomodular space with an orthonormal sequence lives over ℝ, ℂ or ℍ | M. P. Solèr, Comm. Algebra 23 (1995); A. Prestel, Manuscripta Math. 86 (1995) | `Soler/` |
| Amemiya–Araki: orthomodular definite spaces are complete (over ℝ, ℂ and ℍ) | I. Amemiya, H. Araki, Publ. RIMS 2 (1966) | `Amemiya/` |

## Splitting elements (Section 6 of the paper)

An element p with (K1)–(K3) is *splitting*; in vectors it is a fundamental decomposition
E = P ⊕ P^⊥ into two definite parts. Over ℝ, ℂ and ℍ:

* **Proposition.** There is a lattice automorphism g with g(p) = q if and only if
  κ(p) = κ(q) and κ(p′) = κ(q′), where κ(x) is the cardinality of a maximal orthogonal
  family of atoms below x. Lean: `HForm.connected_iff`, `HForm.connected_iff_ℍ`.
* **Corollary.** If the form is indefinite, splitting elements whose subspaces have the same
  sign are related by an automorphism (`HForm.same_sign_rc`, `HForm.same_sign_ℍ`); if every
  orthogonal family of atoms below a splitting element is countable (as when the space is
  separable), all splitting elements are related
  (`HForm.separable_rc`, `HForm.separable_ℍ`).
* **Example.** In an infinite-dimensional Hilbert space, p = 1 and q = v^⊥ are both
  splitting but not related (`HForm.hilbert_example`, over ℝ and ℂ).

All in [`KreinLattice/Splitting/`](KreinLattice/Splitting/).

## Positive elements with (K1) and (K2), and the operator C

Proposition 6.8 of the paper (added after version 6 of the preprint), over ℝ and ℂ. Let
`E = P ⊕ P′` be a Krein space and `L` a closed subspace on which the form is positive
definite, with the form negative definite on `L′`. Then the following are equivalent:

* the orthomodular law holds below `L` and below `L′`, that is, (K2);
* `L + L′ = E`;
* `⟪a, a⟫_J ≤ c · B(a, a)` on `L` for some constant `c` (`L` is uniformly positive).

(`isCompl_iff_bounded`, `oml_iff_bounded`.) In that case the operator `C` that is `+1` on `L`
and `−1` on `L′` is bounded (`cOp_bounded`), and `B(C x, y)` makes `E` a Hilbert space
(`cOp_hilbert`); (K2) is equivalent to the existence of this bounded operator (`oml_iff_cOp`).
The case of the quaternions and the comparison with the literature on `C`-symmetries are in the
paper only. In
[`Dynamics/FiniteDistance.lean`](KreinLattice/Dynamics/FiniteDistance.lean).

## Finite height: symmetry instead of (K3) (not in the paper)

Solèr's theorem needs an infinite sequence. In finite height, symmetry below p can take over
part of its role. Let the lattice satisfy (A) and (I), have finite height, and contain four
mutually orthogonal non-isotropic atoms. The conditions on p are:

* (K) there are no isotropic atoms below p or below p′, and at least two atoms below p;
* (T) on every line below p, the automorphisms that fix all atoms orthogonal to the line act
  transitively;
* (M) some atom a ≤ p is joined to every atom below p′ by a line with an isotropic atom.

**Theorem** (`symmetry_theorem`). These hold if and only if the lattice is the subspace lattice
of a space with an orthogonal basis of vectors of length 1 (spanning p) and −1, over a division
ring in which every 1 + xx* is some yy* with y ≠ 0. If moreover commuting automorphisms suffice
on one line below p, the scalars are commutative with trivial involution, and conversely
(`symmetry_theorem_comm`); then −1 is not a sum of squares (`symmetry_formally_real`).
Minkowski space is an example (`minkowski_example`). The scalars need not be ℝ.

**Hilbert lattices with a fundamental symmetry** (`krein_iff_hilbert` in
[`Main/Hilbert.lean`](KreinLattice/Main/Hilbert.lean); Corollary 5.8 of the paper). The lattices
of the main theorem are the lattices of closed subspaces of an infinite-dimensional Hilbert space
over ℝ, ℂ or ℍ, with `M′ = (JM)^⊥` for a linear `J` with `J = J*` and `J² = 1`.

**The models exist** (`kreinModel_of_symmetry`, `exists_kreinLattice` in
[`Main/Example.lean`](KreinLattice/Main/Example.lean)). A complete real inner product space of
infinite dimension with a self-adjoint involution `J` gives a Krein model. For ℓ²(ℕ) with the
reflection in the first basis vector this is a relative lattice with (A), (I), (K1)–(K3) and an
isotropic atom; so both sides of the main theorem can hold, also in a lattice that is not
orthomodular.

**(K3) as a symmetry condition** (`soler_iff_symSeq`, `krein_theorem_sym`; Proposition 3.5 of the
paper). Given (A), (I),
(K1) and (K2), a Solèr sequence below p exists if and only if there are mutually orthogonal
atoms a₀, a₁, … ≤ p and, for every n, an automorphism that maps aₙ to aₙ₊₁ and fixes every atom
orthogonal to the line aₙ ⋎ aₙ₊₁. So the main theorem holds with this condition in place of
(K3). For orthomodular lattices, conditions of this kind are known: Holland's ample unitary
group (1995) and the plane transitivity of Aerts and Van Steirteghem (2000).

For the case without isotropic atoms (p = 1), the finite-height theorem is due to Korbelář,
Paseka and Vetterlein, *Characterisation of quadratic spaces over the Hilbert field by means of
the orthogonality relation*, J. Geom. (2025), arXiv:2504.19563.

All in [`KreinLattice/Symmetry/`](KreinLattice/Symmetry/).

## The covering law from a weaker axiom (stated without proof in Section 8 of the paper)

Axiom (A) asks for atomisticity and the covering law. Given (I), (K1) and (K2), the covering
law may be replaced by a condition on lines only (`LineMeet`): for every atom a and every two
distinct atoms b, c, some atom below the line b ⋎ c is orthogonal to a. In words, every line
meets every hyperplane a′.

* `ac_of_lineMeet`: an atomistic lattice with `LineMeet`, (I), (K1) and (K2) satisfies the
  covering law. (K3) is not needed.
* `lineMeet_of_ac`: the covering law implies `LineMeet`.
* `krein_theorem_lineMeet`: the main theorem with `LineMeet` in place of the covering law.

The proof does not use coordinates. Its central step (`on_fiber`) shows that every atom below
neither p nor p′ lies on a line through an atom below p and an atom below p′: the lattice form
of K = P ⊕ P′. In [`Lattice/LineMeet.lean`](KreinLattice/Lattice/LineMeet.lean) and
[`Main/LineMeet.lean`](KreinLattice/Main/LineMeet.lean).

## Axioms

`#print axioms` for each theorem above gives only

    [propext, Classical.choice, Quot.sound]

the standard axioms of Lean and Mathlib. There is no `sorry` and no custom `axiom`. The
checks are in [`KreinLattice/Axioms.lean`](KreinLattice/Axioms.lean).

## Layout

| Folder | Contents |
|---|---|
| `Lattice/` | Relative lattices, ordinary elements (Lemma 2.3), Krein lattices, the projective geometry of atoms, the covering law from a weaker axiom (`LineMeet`), Desargues, harmonic conjugates, the scalars of a line, the affine space and its vectors. Does not use Mathlib. |
| `Coord/` | The scalars as a Mathlib `DivisionRing`, the vectors as a `Module`, homogeneous coordinates: every element of the lattice becomes a subspace. |
| `Form/` | Forms and their closed subspaces; Lemmas 5.4 and 5.5 and the Krein structure, for sesquilinear forms over ℝ and ℂ and for hermitian forms over a division ring with involution (`HForm`, which covers ℍ); coordinatizations L ≅ L(E). |
| `Holland/` | The Birkhoff–von Neumann theorem on polarities, following Holland's Theorem 3.6. |
| `Soler/` | Solèr's theorem: Prestel's argument when the symmetric scalars are central, and Solèr's Lemmas 4–6, which show that this is always the case. `Short.lean` gives a second, shorter proof of that last step. |
| `Amemiya/` | The Amemiya–Araki theorem. |
| `Converse/` | An infinite-dimensional Krein space gives a Krein lattice. `Reduction.lean` (with `Lattice/Reduction.lean`; not in the paper): for `n ≤ n′` the interval `[n, n′]` is again a lattice with `′`, and over `ℝ` and `ℂ` it is orthomodular exactly when `n` is a maximal isotropic element (`reduction_rc`). `ReductionQuotient.lean`: over any division ring the interval is the lattice of the quotient `N′ / N` with the induced form (`intervalIso`). `ReductionKrein.lean`: over `ℝ` and `ℂ` that quotient is again a Krein space (`reduction_krein`). `ReductionQuat.lean`: the same over `ℍ` (`reduction_ℍ`, `reduction_krein_ℍ`). |
| `Dynamics/` | Not in the paper, except `FiniteDistance.lean` (Proposition 6.8, over ℝ and ℂ). `Trichotomy.lean`: a linear map `U` that preserves a non-degenerate hermitian form on a finite-dimensional complex space either fixes a splitting element (`E = P ⊕ P′`, `P` positive, `P′` negative, both mapped to themselves) or fixes an isotropic atom (`fixes_splitting_or_isotropic`). If two orthogonal isotropic vectors are always proportional (one negative or one positive direction), exactly one of three cases holds: `U` fixes a splitting element, or it does not and fixes exactly one isotropic atom, or it does not and fixes exactly two (`trichotomy`). `Distance.lean`: with one positive direction the positive atoms are the splitting atoms; `splitDist B x y = 2 arcosh (|B(x, y)| / √(B(x, x) B(y, y)))` is a distance between them: reversed Cauchy–Schwarz (`one_le_coshHalf`), zero iff the atoms are equal (`splitDist_eq_zero_iff`), triangle inequality (`splitDist_triangle`), preserved by motions (`splitDist_isometry`). `CrossRatio.lean`: the example `ℂ²` with the form `x₁* y₁ − x₂* y₂`; the cross ratio of two splitting atoms and their complements is `(p, q; p′, q′) = 1 / cosh²(d/2)` (`crossRatio_eq_coshHalf`), in coordinates `(1 − |z₁|²)(1 − |z₂|²) / |1 − z₁* z₂|²` (`crossRatio_disc`). `Coupling.lean`: for `H = (1 g; −g −1)` with `0 ≤ g < 1` the fixed splitting atom lies at distance `d` from `ℂ (1, 0)` with `tanh d = g` (`tanh_splitDist_fixedVec`); with `g = tanh 2r` the eigenvector is `(cosh r, −sinh r)` and `d = 2r` (`ham_bogVec`, `splitDist_bogVec`). `FiniteDistance.lean`: in a Krein space `E = P ⊕ P′`, a closed positive subspace `L` satisfies `L + L′ = E` iff `⟪a, a⟫_J ≤ C · B(a, a)` on `L` for some `C` (`isCompl_iff_bounded`); over `ℂ`, `⟪a, a⟫_J = cosh d · B(a, a)` with `d` the distance between `ℂ a` and the atom of its component in `P` (`formJ_eq_cosh`). So `L` is complemented iff it lies at finite distance from `P`. If moreover `L′` is negative, the orthomodular law holds below `L` and below `L′` iff that bound holds (`oml_iff_bounded`): splitting is the same as finite distance. The C-operator of `L` (`+1` on `L`, `−1` on `L′`) is then bounded (`cOp_bounded`), its inner product makes the space a Hilbert space (`cOp_hilbert`), and K2 is equivalent to the existence of this bounded operator (`oml_iff_cOp`). `Unbounded.lean` (not in the paper): the bound can fail. In `ℓ² ⊕ ℓ²` the graph `L` of the diagonal map with entries `1 − 1/(n + 1)` is closed and positive, `L′` is negative, `L ⊓ L′ = 0` and `L ⊔ L′` is dense, but `L + L′` is not the whole space and the orthomodular law below `L` fails (`exists_positive_not_oml`). So (K1) does not imply (K2), not even for a positive element. |
| `Main/` | The forward direction, isomorphisms of relative lattices, the main theorem, its version with a Hilbert space and `J`, and an example that the models exist. `Reduction.lean` (not in the paper): in a Krein lattice, for `n ≤ n′` the interval `[n, n′]` is ordinary (no overlap, orthomodular law) iff `n` is a maximal isotropic element (`reduction_theorem`); this combines the main theorem with `reduction_rc` and `reduction_ℍ`. |
| `Splitting/` | Splitting elements. |
| `Points/` | Not in the paper, except that Section 8 states the result of `Split.lean` for lattices, without proof. Points with a symmetric orthogonality relation, where a point may be orthogonal to itself. `Exchange.lean`: the exchange rule for closed sets (the covering law of the lattice of closed sets) follows from two conditions on three points: every line `{w, y}⊥⊥` contains a point orthogonal to any given point, and the exchange rule holds for lines (`exchange_of_line`). If points are closed the converse holds too (`exchange_iff`). This is not new: the first condition is axiom (O3) of an orthogeometry in Faure and Frölicher, *Modern Projective Geometry* (2000), Def. 14.1.1, and the proof is that of their Prop. 14.2.5; there a projective geometry is given, here the lines are defined by the orthogonality. `Counterexample.lean`: the second condition cannot be left out (`exists_not_lineExchange`); the example is an infinite set of freely added points. `Finite.lean`: with finitely many closed points the second condition follows from the first (`lineExchange_of_finite`), so the first alone is equivalent to the exchange rule (`exchange_iff_of_finite`). `Split.lean`: the same holds for any number of points if there is a closed set `P` with (K1) and (K2), that is, `P` and `P⊥` have no point in common and the orthomodular law holds below both (`lineExchange_of_split`, `exchange_of_split`); the case `P = X` is `exchange_of_orthomodular`. `Lattice.lean`: the atoms of an atomistic relative lattice, with `a ⊥ b` iff `a ≤ b′`, form such a set of points, and the closed sets are the sets of atoms below an element; so an atomistic relative lattice with `LineMeet` and an element with (K1) and (K2) satisfies the covering law, without (I) (`covering_of_lineMeet`, `ac_iff_lineMeet'`). |
| `Symmetry/` | Finite height: symmetry below p instead of (K3). |

## Building

Requires [elan](https://github.com/leanprover/elan). The Lean and Mathlib versions are pinned
in `lean-toolchain` and `lake-manifest.json`.

```
lake exe cache get    # download prebuilt Mathlib
lake build
```

## Reading the definitions

The verification guarantees that the formal statements follow from the formal definitions.
Whether the definitions match the paper is a matter of reading them. The relevant ones:

* `RelLattice`, `AC` ([`Lattice/Basic.lean`](KreinLattice/Lattice/Basic.lean)) and
  `ThirdAtom` ([`Lattice/ProjGeom.lean`](KreinLattice/Lattice/ProjGeom.lean)): the
  involution, (A) and (I);
* `KreinLattice` ([`Lattice/KreinLattice.lean`](KreinLattice/Lattice/KreinLattice.lean)) and
  `SolerSeq`, `KreinLatticeK3` ([`Lattice/SolerSeq.lean`](KreinLattice/Lattice/SolerSeq.lean)):
  (K1)–(K3);
* `HForm`, `HForm.relLattice` ([`Form/HForm.lean`](KreinLattice/Form/HForm.lean)): hermitian
  forms and their lattice of closed subspaces;
* `KreinModelRC`, `KreinModelℍ` ([`Main/Theorem.lean`](KreinLattice/Main/Theorem.lean)):
  what "Krein space" means in the main theorem.

## Where to go from here

Anyone is welcome to build on this work, on the mathematics or on the code; the licenses
allow it and there is no need to ask. Some starting points:

* **Open questions from the paper** (Section 8).
  1. Is there a weaker lattice condition than (K3) that still identifies the division ring?
  2. The lattice of a Krein space with isotropic vectors is not orthomodular, so Gleason's
     theorem does not apply. Which functions on it play the role of measures?
* **Not yet formalized.**
  1. A standalone theorem that all maximal orthogonal families of atoms below a splitting
     element have the same cardinality (now contained in `Splitting/Dimension.lean`).
  2. That separability of the space implies the countability hypothesis of
     `HForm.separable_rc` and `HForm.separable_ℍ`.
  3. `HForm.hilbert_example` over ℍ. (The coordinatization lemma under its weaker hypothesis,
     four orthogonal non-isotropic atoms instead of K1–K3, is
     `coordinatization_of_fourOrth` in `Symmetry/Coordinates.lean`: Lemma 5.3 of the paper as
     stated.)

## License and citation

The code is licensed under the Apache License 2.0 (see [`LICENSE`](LICENSE)).
To cite it, see [`CITATION.cff`](CITATION.cff); the code has the DOI
[10.5281/zenodo.25564380](https://doi.org/10.5281/zenodo.25564380), the paper the DOI
[10.5281/zenodo.25495677](https://doi.org/10.5281/zenodo.25495677).
