/-!
# Frozen manuscript specification

This project formalizes the manuscript identified below.  The hash is part of
the trusted release metadata and prevents a later TeX edit from silently
changing the theorem being claimed as formalized.
-/

namespace CrouzeixFormalization

/-- SHA-256 of the frozen 651-line TeX manuscript. -/
def manuscriptSHA256 : String :=
  "9ea8adcda6fd3c57161457c69edea68794ac1560a85cfd8e1e2280c9e015b7d9"

/-- Public title of the frozen manuscript. -/
def manuscriptTitle : String :=
  "The Sharp Numerical-Range Spectral-Set Inequality"

/-- Formal author of the frozen manuscript. -/
def manuscriptAuthor : String := "Qinyu Luo"

end CrouzeixFormalization
