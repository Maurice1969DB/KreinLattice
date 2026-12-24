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

**(K3) as a symmetry condition** (`soler_iff_symSeq`, `krein_theorem_sym`; Remark 3.5 of the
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

## Axioms

`#print axioms` for each theorem above gives only

    [propext, Classical.choice, Quot.sound]

the standard axioms of Lean and Mathlib. There is no `sorry` and no custom `axiom`. The
checks are in [`KreinLattice/Axioms.lean`](KreinLattice/Axioms.lean).

## Layout

| Folder | Contents |
|---|---|
| `Lattice/` | Relative lattices, ordinary elements (Lemma 2.3), Krein lattices, the projective geometry of atoms, Desargues, harmonic conjugates, the scalars of a line, the affine space and its vectors. Does not use Mathlib. |
| `Coord/` | The scalars as a Mathlib `DivisionRing`, the vectors as a `Module`, homogeneous coordinates: every element of the lattice becomes a subspace. |
| `Form/` | Forms and their closed subspaces; Lemmas 5.4 and 5.5 and the Krein structure, for sesquilinear forms over ℝ and ℂ and for hermitian forms over a division ring with involution (`HForm`, which covers ℍ); coordinatizations L ≅ L(E). |
| `Holland/` | The Birkhoff–von Neumann theorem on polarities, following Holland's Theorem 3.6. |
| `Soler/` | Solèr's theorem: Prestel's argument when the symmetric scalars are central, and Solèr's Lemmas 4–6, which show that this is always the case. |
| `Amemiya/` | The Amemiya–Araki theorem. |
| `Converse/` | An infinite-dimensional Krein space gives a Krein lattice. |
| `Main/` | The forward direction, isomorphisms of relative lattices, and the main theorem. |
| `Splitting/` | Splitting elements. |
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
  3. Describe the automorphisms of a Krein lattice; one expects them to be unitary or
     antiunitary up to a sign of the form.
* **Not yet formalized.**
  1. Over ℍ, the equivalence of `HForm.KreinWithJ` with the definition of a Krein space used
     over ℝ and ℂ (`Form.KreinSpaceStd`).
  2. A standalone theorem that all maximal orthogonal families of atoms below a splitting
     element have the same cardinality (now contained in `Splitting/Dimension.lean`).
  3. That separability of the space implies the countability hypothesis of
     `HForm.separable_rc` and `HForm.separable_ℍ`.
  4. `HForm.hilbert_example` over ℍ. (The coordinatization lemma under its weaker hypothesis,
     four orthogonal non-isotropic atoms instead of K1–K3, is now `coordinates_unit` together
     with `FourOrth.dimThree` in `Symmetry/`.)

## License and citation

The code is licensed under the Apache License 2.0 (see [`LICENSE`](LICENSE)).
To cite it, see [`CITATION.cff`](CITATION.cff); the code has the DOI
[10.5281/zenodo.25564380](https://doi.org/10.5281/zenodo.25564380), the paper the DOI
[10.5281/zenodo.25495677](https://doi.org/10.5281/zenodo.25495677).
