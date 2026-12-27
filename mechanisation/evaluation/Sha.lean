/-
author: Walter Linhares
created: 2026-12-27
modified: 2026-12-27

the four sha-256 test vectors of minidregg.
-/

import Depths
import Compiler.Sha256Vectors

open Minidregg.Compiler.Sha256

set_option Elab.async false
set_option maxRecDepth 100000

#print axioms abc_vector
#certify_translation empty_vector 64
#certify_translation abc_vector 64
#certify_translation two_block_vector 64
#certify_translation boundary_vectors 64
#depths empty_vector 54 55
#depths abc_vector 51 52
#depths two_block_vector 62 63
#depths boundary_vectors 62 63
